/-
Adapted from the following Trureturing modules, under Apache-2.0.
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

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
