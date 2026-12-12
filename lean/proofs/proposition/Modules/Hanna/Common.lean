/-
Adapted from the following Trureturing modules, under Apache-2.0. Copyright 2026 The Omega Institute.
https://github.com/the-omega-institute/trureturing/blob/0af74ea226fea981c85ace7f359bb25456b68058/D5/S1/Recurrence/Invariants/CompositionalIterateCongruence.lean
https://github.com/the-omega-institute/trureturing/blob/0af74ea226fea981c85ace7f359bb25456b68058/D5/S1/Recurrence/Invariants/CubicFifteenSubstitutionParity.lean
https://github.com/the-omega-institute/trureturing/blob/0af74ea226fea981c85ace7f359bb25456b68058/D5/S1/Recurrence/Invariants/PowerSeriesNormalizedContraction.lean
https://github.com/the-omega-institute/trureturing/blob/0af74ea226fea981c85ace7f359bb25456b68058/D5/S1/Recurrence/Invariants/HannaPrimeSubstitutionIntegrality.lean
The upstream license is at https://github.com/the-omega-institute/trureturing/blob/0af74ea226fea981c85ace7f359bb25456b68058/LICENSE.
This adaptation keeps the lemmas needed for the registered Hanna target.
-/


import Target

open PowerSeries

namespace Hanna

variable {R : Type*} [CommRing R]

def Agree (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k < n, coeff k f = coeff k g

theorem agree_iff (n : ℕ) (f g : PowerSeries R) :
    Agree n f g ↔ (X : PowerSeries R) ^ n ∣ f - g := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem agree_pow {n : ℕ} {f g : PowerSeries R}
    (h : Agree n f g) (k : ℕ) : Agree n (f ^ k) (g ^ k) :=
  (agree_iff _ _ _).mpr ((agree_iff _ _ _).mp h |>.trans
    (sub_dvd_pow_sub_pow f g k))

private theorem pow_low {u : PowerSeries R} {d e k : ℕ}
    (hu : (X : PowerSeries R) ^ d ∣ u) (hk : k < d * e) : coeff k (u ^ e) = 0 := by
  apply X_pow_dvd_iff.mp _ k hk
  simpa only [← pow_mul] using pow_dvd_pow_of_dvd hu e

theorem agree_subst_order {n m d : ℕ} {f g u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hud : (X : PowerSeries R) ^ d ∣ u) (hvd : (X : PowerSeries R) ^ d ∣ v)
    (hm : m ≤ d * n) (hfg : Agree n f g) (huv : Agree m u v) :
    Agree m (f.subst u) (g.subst v) := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro e
  by_cases he : e < n
  · rw [hfg e he, agree_pow huv e k hk]
  · have he' : n ≤ e := by omega
    have hke : k < d * e := lt_of_lt_of_le (lt_of_lt_of_le hk hm) (Nat.mul_le_mul_left d he')
    rw [pow_low hud hke, pow_low hvd hke, smul_zero, smul_zero]

theorem prime_power_subst (p : ℕ) [Fact p.Prime]
    (f : PowerSeries (ZMod p)) : f ^ p = f.subst (X ^ p) := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p)
    p (NeZero.ne p) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm.trans (PowerSeries.expand_apply p (NeZero.ne p) f)

theorem map_subst_pow {S : Type*} [CommRing S] (hom : R →+* S)
    (f : PowerSeries R) (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.map hom (f.subst ((X : PowerSeries R) ^ k)) =
      (PowerSeries.map hom f).subst ((X : PowerSeries S) ^ k) := by
  have h := PowerSeries.map_subst (h := hom) (PowerSeries.HasSubst.X_pow hk) f
  change PowerSeries.map hom (f.subst ((X : PowerSeries R) ^ k)) =
    (PowerSeries.map hom f).subst (PowerSeries.map hom ((X : PowerSeries R) ^ k)) at h
  simpa only [map_pow, PowerSeries.map_X] using h

private theorem power_factor {n p : ℕ} (hp : 0 < p) {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree n f g) :
    ∃ u v w : PowerSeries R, f = X * u ∧ g = X * v ∧
      f - g = X ^ n * w ∧
      f ^ p - g ^ p = X ^ (n + p - 1) *
        (w * ∑ i ∈ Finset.range p, u ^ i * v ^ (p - 1 - i)) := by
  classical
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hf
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hg
  obtain ⟨w, hw⟩ := (agree_iff _ _ _).mp h
  refine ⟨u, v, w, hu, hv, hw, ?_⟩
  have hs : (∑ i ∈ Finset.range p, f ^ i * g ^ (p - 1 - i)) =
      X ^ (p - 1) * ∑ i ∈ Finset.range p, u ^ i * v ^ (p - 1 - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ p - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
    rw [hu, hv, mul_pow, mul_pow]
    calc
      _ = (X ^ i * X ^ (p - 1 - i)) * (u ^ i * v ^ (p - 1 - i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']
  rw [← geom_sum₂_mul, hs, hw]
  have hn : n + p - 1 = n + (p - 1) := Nat.add_sub_assoc hp n
  rw [hn, pow_add]
  ring

theorem agree_power_order {n p : ℕ} (hp : 0 < p) {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : Agree n f g) : Agree (n + p - 1) (f ^ p) (g ^ p) := by
  obtain ⟨u, v, w, _, _, _, he⟩ := power_factor hp hf hg h
  exact (agree_iff _ _ _).mpr ⟨_, he⟩

theorem power_top {n p : ℕ} (hp : 0 < p) {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : Agree n f g) :
    coeff (n + p - 1) (f ^ p) - coeff (n + p - 1) (g ^ p) =
      (p : R) * (coeff n f - coeff n g) := by
  classical
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := power_factor hp hf hg h
  have hu0 : constantCoeff u = 1 := by simpa [hu] using hf1
  have hv0 : constantCoeff v = 1 := by simpa [hv] using hg1
  have hc := congrArg (coeff (n + p - 1)) he
  have hd := congrArg (coeff n) hw
  simp only [map_sub, coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_mul, map_sum, map_pow, hu0, hv0,
    one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc hd
  rw [hd]
  simpa [mul_comm] using hc

theorem normal_of_agree {f : PowerSeries R} (h : Agree 2 f X) :
    constantCoeff f = 0 ∧ coeff 1 f = 1 := by
  constructor
  · simpa using h 0 (by decide)
  · simpa using h 1 (by decide)

namespace Lifting
variable {R : Type*} [CommRing R]
variable (F : PowerSeries R → PowerSeries R) (base : PowerSeries R) (n0 s : ℕ) (a : R) (q : R → R)

private noncomputable def extend (n : ℕ) (f : PowerSeries R) : PowerSeries R :=
  f + C (q (coeff (n + s) (F f))) * X ^ n

private theorem extend_agree (n : ℕ) (f : PowerSeries R) : Agree n (extend F s q n f) f := by
  intro k hk
  simp only [extend, map_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ n by omega), add_zero]

private noncomputable def approximation : ℕ → PowerSeries R
  | 0 => base
  | j + 1 => extend F s q (j + n0) (approximation j)

variable
  (hag : ∀ n, n0 ≤ n → ∀ f g, Agree n0 f base → Agree n0 g base →
    Agree n f g → Agree (n + s) (F f) (F g))
  (htop : ∀ n, n0 ≤ n → ∀ f g, Agree n0 f base → Agree n0 g base →
    Agree n f g → coeff (n + s) (F f) - coeff (n + s) (F g) =
      a * (coeff n f - coeff n g))
  (hdiv : ∀ f, Agree n0 f base → ∀ n, a * q (coeff n (F f)) = -coeff n (F f))
  (hbase : Agree (n0 + s) (F base) 0)

include hag htop hdiv in
private theorem extend_spec {n : ℕ} (hn : n0 ≤ n) {f : PowerSeries R}
    (hf : Agree n0 f base) (he : Agree (n + s) (F f) 0) :
    Agree n0 (extend F s q n f) base ∧ Agree (n + 1 + s) (F (extend F s q n f)) 0 := by
  have hz : Agree n0 (extend F s q n f) base :=
    fun k hk => (extend_agree F s q n f k (by omega)).trans (hf k hk)
  refine ⟨hz, ?_⟩
  have ht := htop n hn _ _ hz hf (extend_agree F s q n f)
  have hc : a * q (coeff (n + s) (F f)) = -coeff (n + s) (F f) := hdiv f hf (n + s)
  have hd : coeff n (extend F s q n f) - coeff n f = q (coeff (n + s) (F f)) := by
    simp only [extend, map_add, coeff_C_mul_X_pow, ↓reduceIte]
    ring
  rw [hd, hc] at ht
  intro k hk
  by_cases hkn : k < n + s
  · exact (hag n hn _ _ hz hf (extend_agree F s q n f) k hkn).trans (he k hkn)
  · have hk' : k = n + s :=
      Nat.eq_of_le_of_lt_succ (Nat.le_of_not_gt hkn)
        (by simpa only [Nat.add_right_comm n 1 s] using hk)
    subst k
    simp only [map_zero]
    linear_combination ht

include hag htop hdiv hbase in
private theorem approximation_spec (j : ℕ) :
    Agree n0 (approximation F base n0 s q j) base ∧
    Agree (j + n0 + s) (F (approximation F base n0 s q j)) 0 := by
  induction j with
  | zero =>
    constructor
    · intro k hk; rfl
    · simpa [approximation] using hbase
  | succ j ih =>
    simpa only [approximation, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      extend_spec F base n0 s a q hag htop hdiv (by omega : n0 ≤ j + n0) ih.1 ih.2

private theorem approximation_stable {j k : ℕ} (hjk : j ≤ k) :
    Agree (j + n0) (approximation F base n0 s q k) (approximation F base n0 s q j) := by
  induction k, hjk using Nat.le_induction with
  | base => intro i hi; rfl
  | succ k hk ih =>
    intro i hi
    exact (extend_agree F s q (k + n0) _ i (by omega)).trans (ih i hi)

private noncomputable def limitSeries : PowerSeries R :=
  mk fun n => coeff n (approximation F base n0 s q (n + 1))

private theorem limit_agree (j : ℕ) :
    Agree (j + n0) (limitSeries F base n0 s q) (approximation F base n0 s q j) := by
  intro n hn
  simp only [limitSeries, coeff_mk]
  by_cases hnj : n + 1 ≤ j
  · exact (approximation_stable F base n0 s q hnj n (by omega)).symm
  · exact approximation_stable F base n0 s q (by omega : j ≤ n + 1) n hn

include hag htop hdiv hbase in
theorem exists_lifted : ∃ f, Agree n0 f base ∧ F f = 0 := by
  have hz : Agree n0 (limitSeries F base n0 s q) base := by
    simpa [approximation] using limit_agree F base n0 s q 0
  refine ⟨limitSeries F base n0 s q, hz, ?_⟩
  ext n
  exact (hag (n + 1 + n0) (by omega) _ _ hz
      (approximation_spec F base n0 s a q hag htop hdiv hbase (n + 1)).1
      (limit_agree F base n0 s q (n + 1)) n (by omega)).trans
    ((approximation_spec F base n0 s a q hag htop hdiv hbase (n + 1)).2 n (by omega))

end Lifting

end Hanna
