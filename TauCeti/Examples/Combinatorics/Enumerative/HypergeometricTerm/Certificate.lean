/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.Enumerative.HypergeometricTerm.Bivariate
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Certificate

/-!
# Checks for telescoping certificates at the values

Over `ℚ`, the binomial coefficients `C(n, k)`, extended by `0` to `k < 0`, have the shift quotients
`u = (n + 1) / (n - k + 1)` and `v = (n - k) / (k + 1)`. The certificate `R = k / (n - k + 1)`
satisfies `2 - u = R(n, k + 1) v - R`, so `HasShiftQuotients.exists_telescoping` applies with
`J = 1` and `a = (2, -1)`. With `G(n, k) = C(n, k - 1)` the relation
`2 C(n, k) - C(n + 1, k) = G(n, k + 1) - G(n, k)` holds at every `(n, k) : ℕ × ℤ`. With
`G(n, k) = k / (n - k + 1) * C(n, k)` and `x / 0 = 0` it fails at `k = n` and at `k = n + 1`: the
points where denominators vanish have to be excluded.
-/

public section

open MvPolynomial Finset

namespace TauCeti.CertificateChecks

open BivariateChecks

/-- The certificate `R = k / (n - k + 1)`. -/
noncomputable abbrev certificate : RatFunc₂ ℚ :=
  algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 1) /
    algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 0 - X 1 + 1)

/-- The telescoping identity `2 - u = R(n, k + 1) v - R` as rational functions. -/
theorem telescoping_binom :
    ∑ j : Fin 2, RatFunc₂.polyN (![2, -1] j) * ∏ i ∈ range j, RatFunc₂.shift i 0 nQuotient =
      RatFunc₂.shift 0 1 certificate * kQuotient - certificate := by
  have hne (P : MvPolynomial (Fin 2) ℚ) (n : ℕ) (hP : evalNK n 0 P ≠ 0) :
      algebraMap _ (RatFunc₂ ℚ) P ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.2 fun h ↦ hP (by simp [h])
  have h₁ := hne (X 0 - X 1 + 1) 0 (by simp)
  have h₂ := hne (X 0 - X 1) 1 (by simp)
  have h₃ := hne (X 1 + 1) 0 (by simp)
  have hS : RatFunc₂.polyShift 0 1 (X 0 - X 1 + 1 : MvPolynomial (Fin 2) ℚ) = X 0 - X 1 := by
    simp only [map_add, map_sub, map_one, RatFunc₂.polyShift_X_zero, RatFunc₂.polyShift_X_one,
      Int.cast_zero, Int.cast_one, map_zero]
    ring
  rw [map_div₀, RatFunc₂.shift_algebraMap, RatFunc₂.shift_algebraMap, hS]
  simp only [map_add, map_sub, map_one] at h₁ h₂ h₃
  simp only [nQuotient, kQuotient, certificate, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    range_zero, range_one, prod_empty, prod_singleton, Nat.cast_zero, RatFunc₂.shift_zero_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, map_ofNat, map_add, map_sub,
    RatFunc₂.polyShift_X_one, Int.cast_one]
  field_simp
  ring

/-- The relation between the values off the zero set of a polynomial `D ≠ 0`. -/
example : ∃ D : MvPolynomial (Fin 2) ℚ, D ≠ 0 ∧ ∀ (n : ℕ) (k : ℤ), evalNK n k D ≠ 0 →
    2 * binom n k - binom (n + 1) k =
      (k + 1) / (n - (k + 1) + 1) * binom n (k + 1) - k / (n - k + 1) * binom n k := by
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using
    hasShiftQuotients_binom.exists_telescoping _ telescoping_binom

/-- With `G(n, k) = C(n, k - 1)` the relation holds at every `(n, k)`. -/
theorem telescoping_binom_corrected (n : ℕ) (k : ℤ) :
    2 * binom n k - binom (n + 1) k = binom n (k + 1 - 1) - binom n (k - 1) := by
  rw [binom_succ, add_sub_cancel_right]
  ring

/-- With `G(n, k) = k / (n - k + 1) * C(n, k)` and `x / 0 = 0` the relation fails at `k = n`, for
every `n`. -/
example (n : ℕ) :
    2 * binom n n - binom (n + 1) n ≠
      (n + 1) / (n - (n + 1) + 1) * binom n (n + 1) - n / (n - n + 1) * binom n n := by
  have h₁ : binom n (n + 1) = 0 := by simpa using binom_natCast n (n + 1)
  intro h
  simp only [h₁, binom_natCast, Nat.choose_self, Nat.choose_succ_self_right] at h
  push_cast at h
  norm_num at h
  linarith

/-- With `G(n, k) = k / (n - k + 1) * C(n, k)` and `x / 0 = 0` the relation fails at `k = n + 1`,
for every `n`. -/
example (n : ℕ) :
    2 * binom n (n + 1) - binom (n + 1) (n + 1) ≠
      (n + 1 + 1) / (n - (n + 1 + 1) + 1) * binom n (n + 1 + 1) -
        (n + 1) / (n - (n + 1) + 1) * binom n (n + 1) := by
  have h₁ : binom n (n + 1) = 0 := by simpa using binom_natCast n (n + 1)
  have h₂ : binom n (n + 1 + 1) = 0 := by
    simpa [Nat.choose_eq_zero_of_lt (show n < n + 1 + 1 by omega)] using
      binom_natCast n (n + 1 + 1)
  have h₃ : binom (n + 1) (n + 1) = 1 := by simpa using binom_natCast (n + 1) (n + 1)
  simp [h₁, h₂, h₃]

end TauCeti.CertificateChecks
