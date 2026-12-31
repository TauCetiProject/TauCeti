/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The unitary normalization of Hecke eigenvalues

For a modular form of weight `k`, the eigenvalue `a(n)` of the classical operator `T_n` is
normalized as `a(n) / n ^ ((k - 1) / 2)`. This is the normalization in which Deligne's bound reads
`|a(p)| ≤ 2`, and in which `a(p)` is the eigenvalue of `p ^ (-1/2) R_p` on the adelic lift of the
form. The same normalization applies to the Satake parameters at `p`.

## Main definitions

* `TauCeti.unitaryEigenvalue k n a`: the number `a / n ^ ((k - 1) / 2)`.

## Main results

* `TauCeti.unitaryEigenvalue_mul`: the normalization is multiplicative in `n` and `a`.
* `TauCeti.norm_unitaryEigenvalue_sq`: its square absolute value is `|a| ^ 2 / n ^ (k - 1)`.
-/

public noncomputable section

namespace TauCeti

/-- The **unitary normalization** `a / n^{(k-1)/2}` of the eigenvalue `a` of the classical operator
`T_n` in weight `k`. -/
def unitaryEigenvalue (k : ℤ) (n : ℕ) (a : ℂ) : ℂ :=
  a / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- The defining equation of `unitaryEigenvalue`. -/
theorem unitaryEigenvalue_def (k : ℤ) (n : ℕ) (a : ℂ) :
    unitaryEigenvalue k n a = a / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) :=
  (rfl)

/-- The normalization does not change the eigenvalue of `T_1`. -/
@[simp]
theorem unitaryEigenvalue_one (k : ℤ) (a : ℂ) : unitaryEigenvalue k 1 a = a := by
  simp [unitaryEigenvalue_def]

/-- The unitary normalization is multiplicative. -/
theorem unitaryEigenvalue_mul (k : ℤ) (m n : ℕ) (a b : ℂ) :
    unitaryEigenvalue k (m * n) (a * b) = unitaryEigenvalue k m a * unitaryEigenvalue k n b := by
  simp only [unitaryEigenvalue_def]
  rw [Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg, Complex.ofReal_mul,
    mul_div_mul_comm]

/-- The square absolute value of a normalized eigenvalue is `|a|² / n^{k-1}`. -/
theorem norm_unitaryEigenvalue_sq (k : ℤ) (n : ℕ) (a : ℂ) :
    ‖unitaryEigenvalue k n a‖ ^ 2 = ‖a‖ ^ 2 / (n : ℝ) ^ ((k : ℝ) - 1) := by
  rw [unitaryEigenvalue_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_pow, Real.rpow_div_two_sq n.cast_nonneg]

end TauCeti
