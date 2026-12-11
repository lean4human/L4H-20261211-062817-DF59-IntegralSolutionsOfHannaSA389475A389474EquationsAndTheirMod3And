import Mathlib

open PowerSeries

/-- Formal substitution `f(g)` of power series, defined coefficientwise:
`[x^n] f(g) = ∑_{k ≤ n} [x^k]f · [x^n] g^k`. This is the usual composition
whenever `g` has zero coefficient in degree 0 (the source: all substitutions
are formal, with inner series vanishing at degree zero), which holds at every
use below. -/
noncomputable def pcomp {R : Type} [CommRing R] (f g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (g ^ k)

/-- `f ∈ x + x^2 R[[x]]`. -/
def Normalized {R : Type} [CommRing R] (f : PowerSeries R) : Prop :=
  coeff 0 f = 0 ∧ coeff 1 f = 1

/-- Equation (eq:A): `A(3x^2) = 2x^2 + A(x)^2 - 2A(x)^3`. -/
def EqA {R : Type} [CommRing R] (A : PowerSeries R) : Prop :=
  pcomp A (C (3 : R) * X ^ 2) = C (2 : R) * X ^ 2 + A ^ 2 - C (2 : R) * A ^ 3

/-- Equation (eq:B): `B(x^2 + 2x^3 + 2B(x)^2) = 3B(x)^2`. -/
def EqB {R : Type} [CommRing R] (B : PowerSeries R) : Prop :=
  pcomp B (X ^ 2 + C (2 : R) * X ^ 3 + C (2 : R) * B ^ 2) = C (3 : R) * B ^ 2

/-- Coefficientwise congruence modulo `m` in `ℤ[[x]]`. -/
def CongMod (m : ℤ) (f g : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, m ∣ coeff n (f - g)

def wishpool_target_prop : Prop :=
  -- (eq:A): unique normalized rational solution, integral, with (4.a), (4.b)
  (∃ A : PowerSeries ℤ, Normalized A ∧
      EqA (PowerSeries.map (Int.castRingHom ℚ) A) ∧
      (∀ f : PowerSeries ℚ, Normalized f → EqA f →
          f = PowerSeries.map (Int.castRingHom ℚ) A) ∧
      CongMod 3 (A ^ 3) (pcomp A (X ^ 3)) ∧
      CongMod 3 (A ^ 2) (X ^ 2 + C 2 * pcomp A (X ^ 3))) ∧
  -- (eq:B): unique normalized rational solution, integral, with (eq:mod9)
  (∃ B : PowerSeries ℤ, Normalized B ∧
      EqB (PowerSeries.map (Int.castRingHom ℚ) B) ∧
      (∀ f : PowerSeries ℚ, Normalized f → EqB f →
          f = PowerSeries.map (Int.castRingHom ℚ) B) ∧
      CongMod 9 (B ^ 2) (X ^ 2 + C 2 * X ^ 3)) ∧
  -- (eq:allpowers)
  (∀ f : PowerSeries ℤ, ∀ k : ℕ, CongMod 3 (f ^ (3 * k)) ((pcomp f (X ^ 3)) ^ k))
