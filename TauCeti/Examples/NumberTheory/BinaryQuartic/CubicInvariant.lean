/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.CubicInvariant.Orbit
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Checks for the cubic invariant of a binary quartic

* The norm of the irrational covariant of `x⁴ - y⁴` at `(1, 2)` is `g₆(1, 2)² = 1088²`.
* `x³y - xy³` is the form `linearFactorForm 3 0`, and its cubic invariant is trivial.
* Over `𝔽₅` the form `x⁴ + y⁴` has nonzero discriminant and no admissible point, so the hypothesis
  on the number of elements in `exists_isUnit_irrationalCovariant` cannot be dropped.
-/

public section

open TauCeti TauCeti.BinaryQuartic

namespace TauCeti.Examples.NumberTheory.BinaryQuartic

/-- For `x⁴ - y⁴`, with `I = -12` and `J = 0`, the sextic covariant is `-32xy(x⁴ + y⁴)`. -/
example : Algebra.norm ℚ (irrationalCovariant (-12) 0 (![1, 0, 0, 0, -1] : BinaryQuartic ℚ) 1 2) =
    1088 ^ 2 := by
  rw [norm_irrationalCovariant (by norm_num [invI_def]) (by norm_num [invJ_def]), eval_g₆]
  norm_num

/-- `x³y - xy³` is the normal form of the quartics with a linear factor and `I = 3`, `J = 0`. -/
example : linearFactorForm 3 0 = (![0, 1, 0, -1, 0] : BinaryQuartic ℚ) := by
  norm_num [linearFactorForm_def]

/-- The cubic invariant of `x³y - xy³` is trivial at every admissible point. -/
example (x y : ℚ)
    (hu : IsUnit (irrationalCovariant 3 0 (![0, 1, 0, -1, 0] : BinaryQuartic ℚ) x y)) :
    cubicInvariantAt 3 0 (![0, 1, 0, -1, 0] : BinaryQuartic ℚ) x y hu = 1 :=
  (cubicInvariantAt_eq_one_iff_exists_eval_eq_zero (by norm_num) (by norm_num [invI_def])
    (by norm_num [invJ_def]) hu).mpr ⟨1, 0, .inl one_ne_zero, by simp [eval_def]⟩

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Over `𝔽₅` the form `x⁴ + y⁴` has `I = 2`, `J = 0` and `4I³ - J² = 2 ≠ 0`, but its irrational
covariant is not a unit at any point. -/
example : (4 * 2 ^ 3 - 0 ^ 2 : ZMod 5) ≠ 0 ∧ invI (![1, 0, 0, 0, 1] : BinaryQuartic (ZMod 5)) = 2 ∧
    invJ (![1, 0, 0, 0, 1] : BinaryQuartic (ZMod 5)) = 0 ∧ ∀ x y : ZMod 5,
      ¬ IsUnit (irrationalCovariant 2 0 (![1, 0, 0, 0, 1] : BinaryQuartic (ZMod 5)) x y) := by
  have : NeZero (3 : ZMod 5) := ⟨by decide⟩
  have hI : invI (![1, 0, 0, 0, 1] : BinaryQuartic (ZMod 5)) = 2 := by
    rw [invI_def]
    decide
  have hJ : invJ (![1, 0, 0, 0, 1] : BinaryQuartic (ZMod 5)) = 0 := by
    rw [invJ_def]
    decide
  refine ⟨by decide, hI, hJ, fun x y ↦ ?_⟩
  rw [isUnit_irrationalCovariant_iff hI hJ, not_not, eval_g₆]
  revert x y
  decide

end TauCeti.Examples.NumberTheory.BinaryQuartic
