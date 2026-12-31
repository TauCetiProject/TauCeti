/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Basic.ENNReal.Action

/-!
# The actions of the nonnegative real numbers on the extended real numbers

The elements of `ℝ≥0∞` act on `EReal` by multiplication, `c • x = c * x`, and the elements of `ℝ≥0`
act by restriction. The action of `ℝ≥0` is a module structure: a finite nonnegative factor
distributes over every sum of extended real numbers, including `⊤ + ⊥ = ⊥`. These actions give a
meaning to `ConvexOn` and `ConcaveOn`, with weights in `ℝ≥0` or in `ℝ≥0∞`, for functions with values
in `[-∞, ∞]`.

The action of `ℝ≥0∞` is not a module structure, since `∞ * (1 + (-1)) = 0` and
`∞ * 1 + ∞ * (-1) = ⊥`. Every factor, also `∞`, distributes over the sums of nonnegative numbers
(`EReal.ennreal_smul_add_of_nonneg`), and a finite one over all sums (`EReal.ennreal_smul_add`).
There is no module structure over `ℝ` either, since `(-1) * (⊤ + ⊥) = ⊤` and
`(-1) * ⊤ + (-1) * ⊥ = ⊥`.

## Implementation notes

Mathlib restricts every action of `ℝ≥0∞` to an action of `ℝ≥0`. The module structure over `ℝ≥0` is
built on this restriction, so that `EReal` has only one action of `ℝ≥0` and `ENNReal.smul_def`
applies to it.

## Provenance

The actions are those of Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré:
file `Statlib/ForMathlib/EReal.lean` by Gaëtan Serré, declarations `instance : SMul ℝ≥0 EReal`,
`instance : SMul ℝ≥0∞ EReal`, `EReal.smul_nnreal_eq_mul` and `EReal.smul_ennreal_eq_mul`. The last
section of that file, on subtraction, `toENNReal` and continuity, is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) of Rémy Degenne and
Lorenzo Luccioli; the actions are not in that section. The laws of the actions and their
compatibility with the order are new.
-/

public section

open scoped ENNReal NNReal

namespace EReal

/-! ### The action of `ℝ≥0∞` -/

/-- Extended nonnegative real numbers act on the extended real numbers by multiplication, and this
action preserves `0`. It is the restriction of the multiplication of `EReal` along the coercion from
`ℝ≥0∞`. It is not a module structure, since `∞ • (1 + (-1)) = 0` and `∞ • 1 + ∞ • (-1) = ⊥`. -/
noncomputable instance instMulActionWithZeroENNReal : MulActionWithZero ℝ≥0∞ EReal :=
  MulActionWithZero.compHom EReal
    ({ toFun := (↑)
       map_zero' := coe_ennreal_zero
       map_one' := coe_ennreal_one
       map_mul' := coe_ennreal_mul } : ℝ≥0∞ →*₀ EReal)

/-- The action of an element of `ℝ≥0∞` on `EReal` is the multiplication by this element. -/
theorem ennreal_smul_def (c : ℝ≥0∞) (x : EReal) : c • x = (c : EReal) * x := (rfl)

/-- The action of `ℝ≥0∞` on `EReal` extends its action on itself. -/
@[norm_cast]
theorem coe_ennreal_smul (c x : ℝ≥0∞) : ((c • x : ℝ≥0∞) : EReal) = c • (x : EReal) := by
  rw [ennreal_smul_def, smul_eq_mul, coe_ennreal_mul]

/-- The action of `ℝ≥0∞` on `EReal` is additive in the scalar, also for infinite scalars. -/
theorem ennreal_add_smul (a b : ℝ≥0∞) (x : EReal) : (a + b) • x = a • x + b • x := by
  simpa only [ennreal_smul_def, coe_ennreal_add] using
    right_distrib_of_nonneg (coe_ennreal_nonneg a) (coe_ennreal_nonneg b)

/-- A finite element of `ℝ≥0∞` distributes over every sum in `EReal`. -/
theorem ennreal_smul_add {c : ℝ≥0∞} (hc : c ≠ ∞) (x y : EReal) :
    c • (x + y) = c • x + c • y := by
  simpa only [ennreal_smul_def] using
    left_distrib_of_nonneg_of_ne_top (coe_ennreal_nonneg c) (mt coe_ennreal_eq_top_iff.1 hc) x y

/-- Every element of `ℝ≥0∞`, also `∞`, distributes over the sums of nonnegative elements of
`EReal`. -/
theorem ennreal_smul_add_of_nonneg (c : ℝ≥0∞) {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c • (x + y) = c • x + c • y := by
  simpa only [ennreal_smul_def] using left_distrib_of_nonneg hx hy

/-- The action of `ℝ≥0∞` on `EReal` is monotone in the extended real number, and monotone in the
scalar for a nonnegative extended real number. -/
instance instIsOrderedModuleENNReal : IsOrderedModule ℝ≥0∞ EReal where
  smul_le_smul_of_nonneg_left c _ _ _ h := by
    simpa only [ennreal_smul_def] using mul_le_mul_of_nonneg_left h (coe_ennreal_nonneg c)
  smul_le_smul_of_nonneg_right x hx _ _ h := by
    simpa only [ennreal_smul_def] using
      mul_le_mul_of_nonneg_right (coe_ennreal_le_coe_ennreal_iff.2 h) hx

/-! ### The module structure over `ℝ≥0` -/

/-- The extended real numbers are a module over the nonnegative real numbers. The action is the
restriction of the action of `ℝ≥0∞`. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 EReal where
  toMulAction := inferInstance
  smul_zero c := smul_zero (c : ℝ≥0∞)
  smul_add c := ennreal_smul_add ENNReal.coe_ne_top
  add_smul a b x := by simp only [ENNReal.smul_def, ENNReal.coe_add, ennreal_add_smul]
  zero_smul x := by rw [ENNReal.smul_def, ENNReal.coe_zero, zero_smul]

/-- The action of a nonnegative real number on `EReal` is the multiplication by this number. -/
theorem nnreal_smul_def (c : ℝ≥0) (x : EReal) : c • x = ((c : ℝ) : EReal) * x := by
  rw [ENNReal.smul_def, ennreal_smul_def, coe_nnreal_eq_coe_real]

/-- The action of `ℝ≥0` on `EReal` extends its action on `ℝ`. -/
@[simp, norm_cast]
theorem coe_nnreal_smul (c : ℝ≥0) (x : ℝ) : ((c • x : ℝ) : EReal) = c • (x : EReal) := by
  rw [nnreal_smul_def, NNReal.smul_def, smul_eq_mul, coe_mul]

/-- The action of `ℝ≥0` on `EReal` extends its action on `ℝ≥0∞`. -/
@[simp, norm_cast]
theorem coe_ennreal_nnreal_smul (c : ℝ≥0) (x : ℝ≥0∞) :
    ((c • x : ℝ≥0∞) : EReal) = c • (x : EReal) := by
  rw [nnreal_smul_def, ENNReal.smul_def, smul_eq_mul, coe_ennreal_mul, coe_nnreal_eq_coe_real]

/-- The action of `ℝ≥0` on `EReal` is monotone in the extended real number, and monotone in the
scalar for a nonnegative extended real number. -/
instance instIsOrderedModuleNNReal : IsOrderedModule ℝ≥0 EReal where
  smul_le_smul_of_nonneg_left c hc _ _ h := by
    simp only [nnreal_smul_def]
    exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc)
  smul_le_smul_of_nonneg_right x hx _ _ h := by
    simp only [nnreal_smul_def]
    exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.2 h) hx

end EReal
