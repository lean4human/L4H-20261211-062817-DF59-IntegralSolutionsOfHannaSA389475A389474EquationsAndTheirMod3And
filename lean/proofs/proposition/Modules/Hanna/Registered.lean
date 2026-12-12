import Hanna.A
import Hanna.B

open PowerSeries

namespace Hanna

theorem pcomp_eq_subst {R : Type} [CommRing R] (f g : PowerSeries R)
    (hg : constantCoeff g = 0) : pcomp f g = f.subst g := by
  classical
  ext n
  rw [pcomp, coeff_mk, coeff_subst' (.of_constantCoeff_zero hg)]
  simp only [smul_eq_mul]
  symm
  apply finsum_eq_sum_of_support_subset
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra! hnk
  have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) k) n
    (show n < k by omega)
  exact hk (by simp [hz])

private theorem eqA_iff {f : PowerSeries ℚ} (hf : Normalized f) : EqA f ↔ A.IsGF f := by
  have h0 : constantCoeff f = 0 := by simpa only [coeff_zero_eq_constantCoeff] using hf.1
  rw [EqA, pcomp_eq_subst _ _ (by simp)]
  simp only [A.IsGF, h0, hf.2, true_and, map_ofNat]

private theorem eqB_iff {f : PowerSeries ℚ} (hf : Normalized f) : EqB f ↔ B.IsGF f := by
  have h0 : constantCoeff f = 0 := by simpa only [coeff_zero_eq_constantCoeff] using hf.1
  rw [EqB, pcomp_eq_subst _ _ (by simp [h0])]
  simp only [B.IsGF, h0, hf.2, true_and, map_ofNat]

private theorem normalized_map {f : PowerSeries ℤ} (hf : Normalized f) :
    Normalized (PowerSeries.map (Int.castRingHom ℚ) f) := by
  exact ⟨by simp [coeff_map, hf.1], by simp [coeff_map, hf.2]⟩

theorem congruence_powers (f : PowerSeries ℤ) (k : ℕ) :
    CongMod 3 (f ^ (3 * k)) ((pcomp f (X ^ 3)) ^ k) := by
  rw [pcomp_eq_subst _ _ (by simp)]
  intro n
  exact A.integral_frobenius f n k

theorem registeredA : ∃ A : PowerSeries ℤ, Normalized A ∧
    EqA (PowerSeries.map (Int.castRingHom ℚ) A) ∧
    (∀ f : PowerSeries ℚ, Normalized f → EqA f →
      f = PowerSeries.map (Int.castRingHom ℚ) A) ∧
    CongMod 3 (A ^ 3) (pcomp A (X ^ 3)) ∧
    CongMod 3 (A ^ 2) (X ^ 2 + C 2 * pcomp A (X ^ 3)) := by
  refine ⟨A.integralSeries, A.normalized, (eqA_iff (normalized_map A.normalized)).mpr
    A.rational_spec, fun f hf hEq => A.rational_identification ((eqA_iff hf).mp hEq), ?_, ?_⟩
  · simpa only [mul_one, pow_one] using congruence_powers A.integralSeries 1
  · rw [pcomp_eq_subst _ _ (by simp), map_ofNat]
    exact A.integral_mod_three

theorem registeredB : ∃ B : PowerSeries ℤ, Normalized B ∧
    EqB (PowerSeries.map (Int.castRingHom ℚ) B) ∧
    (∀ f : PowerSeries ℚ, Normalized f → EqB f →
      f = PowerSeries.map (Int.castRingHom ℚ) B) ∧
    CongMod 9 (B ^ 2) (X ^ 2 + C 2 * X ^ 3) := by
  refine ⟨B.integralSeries, B.normalized, (eqB_iff (normalized_map B.normalized)).mpr
    B.rational_spec, fun f hf hEq => B.rational_identification ((eqB_iff hf).mp hEq), ?_⟩
  obtain ⟨Q, hQ⟩ := B.integral_mod_nine
  intro n
  rw [map_ofNat, hQ, coeff_ofNat_mul]
  exact dvd_mul_right _ _

end Hanna
