/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Choose.IntIndex
import TauCeti.Algebra.MvPolynomial.Division
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Bivariate

/-!
# Checks for bivariate hypergeometric terms

Negative control for the density hypothesis of `HasShiftQuotients.compat`, over `ℚ`: the function
`F = 0` has the shift quotients `u = k` and `v = 1` (with `P₁ = k`, `Q₁ = P₂ = Q₂ = 1`), but
`u(n, k + 1) v(n, k) = k + 1 ≠ k = v(n + 1, k) u(n, k)`.
-/

public section

open MvPolynomial

namespace TauCeti.BivariateChecks

/-- `F = 0` has the shift quotients `u = k` and `v = 1`. -/
example :
    HasShiftQuotients (fun _ _ ↦ (0 : ℚ)) (algebraMap _ (RatFunc₂ ℚ) (X 1 : MvPolynomial (Fin 2) ℚ))
      1 :=
  hasShiftQuotients_iff.2 ⟨X 1, 1, 1, 1, one_ne_zero, one_ne_zero, isRelPrime_one_right,
    isRelPrime_one_right, by simp, by simp, fun _ _ ↦ by simp⟩

/-- For `u = k` and `v = 1` the compatibility identity fails. -/
example : RatFunc₂.shift 0 1 (algebraMap _ (RatFunc₂ ℚ) (X 1 : MvPolynomial (Fin 2) ℚ)) * 1 ≠
    RatFunc₂.shift 1 0 1 * algebraMap _ (RatFunc₂ ℚ) (X 1 : MvPolynomial (Fin 2) ℚ) := by
  rw [mul_one, map_one, one_mul, RatFunc₂.shift_algebraMap, RatFunc₂.polyShift_X_one, Ne,
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ)).eq_iff]
  simp

private theorem X_zero_sub_X_one_add_one_ne_zero : (X 0 - X 1 + 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
  ne_zero_of_map (f := eval (0 : Fin 2 → ℚ)) (by simp)

private theorem X_one_add_one_ne_zero : (X 1 + 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
  ne_zero_of_map (f := eval (0 : Fin 2 → ℚ)) (by simp)

/-- The denominators in the binomial shift and certificate identities are nonzero as rational
functions, including the shifted denominator `n - k`. -/
theorem binom_denominators_ne_zero :
    let u : MvPolynomial (Fin 2) ℚ → RatFunc₂ ℚ := algebraMap _ _
    u (X 0 - X 1 + 1) ≠ 0 ∧ u (X 0 - X 1) ≠ 0 ∧ u (X 1 + 1) ≠ 0 := by
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    ne_zero_of_map (f := eval ![(1 : ℚ), 0]) (by simp)
  exact ⟨IsFractionRing.to_map_eq_zero_iff.not.2 X_zero_sub_X_one_add_one_ne_zero,
    IsFractionRing.to_map_eq_zero_iff.not.2 h,
    IsFractionRing.to_map_eq_zero_iff.not.2 X_one_add_one_ne_zero⟩

/-- The shift quotients `u = (n + 1) / (n - k + 1)` and `v = (n - k) / (k + 1)` of the binomial
coefficients `C(n, k)` satisfy the compatibility identity. -/
example :
    let u : MvPolynomial (Fin 2) ℚ → RatFunc₂ ℚ := algebraMap _ _
    RatFunc₂.shift 0 1 (u (X 0 + 1) / u (X 0 - X 1 + 1)) * (u (X 0 - X 1) / u (X 1 + 1)) =
      RatFunc₂.shift 1 0 (u (X 0 - X 1) / u (X 1 + 1)) * (u (X 0 + 1) / u (X 0 - X 1 + 1)) := by
  intro u
  obtain ⟨h₁, h₂, h₃⟩ := binom_denominators_ne_zero
  have h₄ : u (X 0 + 1 - X 1) ≠ 0 := by simpa [u, sub_add_eq_add_sub] using h₁
  simp only [u, map_div₀, map_add, map_sub, map_one, RatFunc₂.shift_algebraMap,
    RatFunc₂.polyShift_X_zero, RatFunc₂.polyShift_X_one, Int.cast_zero, Int.cast_one, map_zero,
    add_zero] at h₁ h₂ h₃ h₄ ⊢
  rw [show ∀ a b : RatFunc₂ ℚ, a - (b + 1) + 1 = a - b from fun _ _ ↦ by ring]
  field_simp
  ring

/-- The shift quotient `(n + 1) / (n - k + 1)` of `C(n, k)` in `n`. -/
noncomputable abbrev nQuotient : RatFunc₂ ℚ :=
  algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 0 + 1) /
    algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 0 - X 1 + 1)

/-- The shift quotient `(n - k) / (k + 1)` of `C(n, k)` in `k`. -/
noncomputable abbrev kQuotient : RatFunc₂ ℚ :=
  algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 0 - X 1) /
    algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 1 + 1)

/-- `C(n, k)` has the shift quotients `(n + 1) / (n - k + 1)` and `(n - k) / (k + 1)`. -/
theorem hasShiftQuotients_binom :
    HasShiftQuotients (fun n k ↦ (n.binom k : ℚ)) nQuotient kQuotient := by
  have isRelPrime_X_one {P : MvPolynomial (Fin 2) ℚ} (hP : constantCoeff P ≠ 0) :
      IsRelPrime (X 1) P :=
    (prime_X (R := ℚ) (i := (1 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.2
      (not_X_dvd_of_constantCoeff_ne_zero hP 1)
  refine hasShiftQuotients_iff.2 ⟨_, _, _, _, ?_, ?_, ?_, ?_, rfl, rfl, fun n k ↦ ⟨?_, ?_⟩⟩
  · exact X_zero_sub_X_one_add_one_ne_zero
  · exact X_one_add_one_ne_zero
  · -- A common divisor divides `k` and `n + 1`.
    intro d h₁ h₂
    refine isRelPrime_X_one (P := X 0 + 1) (by simp) ?_ h₁
    simpa using dvd_sub h₁ h₂
  · -- After the shift `k ↦ k - 1`, a common divisor divides `k` and `n - k + 1`.
    apply IsRelPrime.of_map (taylorEquiv ![(0 : ℚ), -1])
    simpa using (isRelPrime_X_one (P := X 0 - (X 1 + -1)) (by simp)).symm
  · simpa using Nat.sub_add_one_mul_binom (R := ℚ) n k
  · simpa using Nat.add_one_mul_binom (R := ℚ) n k

end TauCeti.BivariateChecks
