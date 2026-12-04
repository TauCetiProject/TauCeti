/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic

/-!
# Hermitian lines over `ℚ(i)`: `⟨2⟩ ≅ ⟨1⟩`

Over `E = ℚ(i)`, modelled as `QuadraticAlgebra ℚ (-1) 0` with its conjugation, let `⟨a⟩` be the
hermitian line `E` with the form `star x * a * y` (`TauCeti.SignedHermitianSpace.line`). Since
`2 = N(1 + i) = (1 - i)(1 + i)`:

* `x ↦ (1 + i) x` is an isometry from `⟨2⟩` onto `⟨1⟩`, and its inverse `x ↦ (1 + i)⁻¹ x` is an
  isometry from `⟨1⟩` onto `⟨2⟩`;
* hence `⟨1⟩ ⊥ ⟨2⟩ ≅ ⟨1⟩ ⊥ ⟨1⟩`, and Witt cancellation recovers `⟨2⟩ ≅ ⟨1⟩` from it;
* the trace forms `a N(x + iy) = a x² + a y²` of `⟨1⟩` and `⟨2⟩`, namely `x² + y²` and
  `2x² + 2y²`, are equivalent over `ℚ`, by the same multiplication by `1 + i`:
  `(x + iy)(1 + i) = (x - y) + i(x + y)` and `(x - y)² + (x + y)² = 2x² + 2y²`.

The last two items are the positive half of the `ℚ(i)/ℚ` Check of Jacobson's theorem: isometric
hermitian lines have equivalent trace forms.
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.GaussianHermitianLineExamples

/-- The Gaussian rationals `ℚ(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ (-1) 0

/-- `ℚ(i)` is a field: `-1` is not a rational square. -/
local instance instFactGaussian : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

/-- The hermitian line `⟨a⟩` over `ℚ(i)`, for a nonzero rational `a`. -/
noncomputable abbrev lineQ (a : ℚ) (ha : a ≠ 0) : SignedHermitianSpace E E (starRingEnd E) 1 :=
  line (a : E) (by simp) (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast ha))

/-- The element `1 + i` of `ℚ(i)`. -/
abbrev onePlusI : E := ⟨1, 1⟩

/-- `N(1 + i) = (1 - i)(1 + i) = 2`. -/
theorem star_onePlusI_mul : star onePlusI * onePlusI = ((2 : ℚ) : E) := by
  ext <;> norm_num

/-- `1 + i ≠ 0`. -/
theorem onePlusI_ne_zero : onePlusI ≠ 0 := fun h ↦ by
  simpa using congrArg QuadraticAlgebra.re h

/-- Multiplication by `1 + i` is an isometry from `⟨2⟩` onto `⟨1⟩`. -/
noncomputable def isometryEquivTwoOne :
    IsometryEquiv (lineQ 2 two_ne_zero) (lineQ 1 one_ne_zero) where
  toLinearEquiv := LinearEquiv.smulOfNeZero E E onePlusI onePlusI_ne_zero
  map_app' x y := by
    simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul, line_form_apply, star_mul]
    push_cast
    linear_combination (star x * y) * star_onePlusI_mul

/-- `isometryEquivTwoOne` is multiplication by `1 + i`. -/
@[simp]
theorem isometryEquivTwoOne_apply (x : E) : isometryEquivTwoOne x = onePlusI * x := by
  simp [isometryEquivTwoOne, ← IsometryEquiv.coe_toLinearEquiv]

/-- The inverse isometry from `⟨1⟩` onto `⟨2⟩` is multiplication by `(1 + i)⁻¹`. -/
@[simp]
theorem isometryEquivTwoOne_symm_apply (x : E) :
    isometryEquivTwoOne.symm x = onePlusI⁻¹ * x := by
  rw [IsometryEquiv.symm_apply_eq, isometryEquivTwoOne_apply, ← mul_assoc,
    mul_inv_cancel₀ onePlusI_ne_zero, one_mul]

/-- `⟨2⟩ ≅ ⟨1⟩` over `ℚ(i)`. -/
theorem equivalent_two_one : Equivalent (lineQ 2 two_ne_zero) (lineQ 1 one_ne_zero) :=
  isometryEquivTwoOne.equivalent

/-- `⟨1⟩ ⊥ ⟨2⟩ ≅ ⟨1⟩ ⊥ ⟨1⟩` over `ℚ(i)`. -/
theorem equivalent_prod_two_prod_one :
    Equivalent ((lineQ 1 one_ne_zero).prod (lineQ 2 two_ne_zero))
      ((lineQ 1 one_ne_zero).prod (lineQ 1 one_ne_zero)) :=
  (Equivalent.refl _).prod equivalent_two_one

/-- Witt cancellation recovers `⟨2⟩ ≅ ⟨1⟩` from `⟨1⟩ ⊥ ⟨2⟩ ≅ ⟨1⟩ ⊥ ⟨1⟩`. -/
example : Equivalent (lineQ 2 two_ne_zero) (lineQ 1 one_ne_zero) :=
  equivalent_of_equivalent_prod ⟨QuadraticAlgebra.omega, fun h ↦ by
    have := congrArg QuadraticAlgebra.im h
    rw [starRingEnd_apply, QuadraticAlgebra.im_star, QuadraticAlgebra.im_omega] at this
    norm_num at this⟩
    equivalent_prod_two_prod_one

/-- Multiplication by `1 + i` in the coordinates `x + iy ↦ (x, y)`: the map
`(x, y) ↦ (x - y, x + y)`, an isometry from `2x² + 2y²` to `x² + y²`. -/
def isometryEquivWeightedSumSquaresTwoOne :
    (QuadraticMap.weightedSumSquares ℚ ![(2 : ℚ), 2]).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), 1]) where
  toFun v := ![v 0 - v 1, v 0 + v 1]
  invFun w := ![(w 0 + w 1) / 2, (w 1 - w 0) / 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp <;> ring
  map_app' v := by
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    ring

/-- **The trace forms of `⟨1⟩` and `⟨2⟩` over `ℚ(i)` are equivalent**: `x² + y²` and
`2x² + 2y²` are equivalent quadratic forms over `ℚ`. -/
theorem equivalent_weightedSumSquares_one_two :
    (QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), 1]).Equivalent
      (QuadraticMap.weightedSumSquares ℚ ![(2 : ℚ), 2]) :=
  ⟨isometryEquivWeightedSumSquaresTwoOne.symm⟩

end TauCeti.GaussianHermitianLineExamples
