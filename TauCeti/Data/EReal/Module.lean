/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Data.EReal.Inv
public import Mathlib.Basic.ENNReal.Action

/-!
# The extended real numbers as a module over the nonnegative real numbers

Nonnegative real numbers act on `EReal` by multiplication, `c • x = c * x`. This is a module
structure: a finite nonnegative factor distributes over every sum of extended real numbers,
including `⊤ + ⊥ = ⊥`. It gives a meaning to `ConvexOn ℝ≥0` and `ConcaveOn ℝ≥0` for functions with
values in `[-∞, ∞]`.

There is no such module structure over `ℝ`, since `(-1) * (⊤ + ⊥) = ⊤` and
`(-1) * ⊤ + (-1) * ⊥ = ⊥`, nor over `ℝ≥0∞`, since `∞ * (1 + (-1)) = 0` and
`∞ * 1 + ∞ * (-1) = ⊥`.

## Provenance

The action is the one of Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré:
file `Statlib/ForMathlib/EReal.lean` by Gaëtan Serré, declarations `instance : SMul ℝ≥0 EReal` and
`EReal.smul_nnreal_eq_mul`. The module structure and its compatibility with the order are new.
-/

public section

open scoped ENNReal NNReal

namespace EReal

/-- Nonnegative real numbers act on the extended real numbers by multiplication. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 EReal where
  smul c x := ((c : ℝ) : EReal) * x

/-- The action of a nonnegative real number on `EReal` is the multiplication by this number. -/
theorem nnreal_smul_def (c : ℝ≥0) (x : EReal) : c • x = ((c : ℝ) : EReal) * x := (rfl)

/-- The extended real numbers are a module over the nonnegative real numbers. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 EReal where
  one_smul x := by simp [nnreal_smul_def]
  mul_smul a b x := by simp only [nnreal_smul_def, NNReal.coe_mul, coe_mul, mul_assoc]
  smul_zero c := by simp [nnreal_smul_def]
  smul_add c x y := by
    simpa only [nnreal_smul_def] using
      left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 c.coe_nonneg) (coe_ne_top _) x y
  add_smul a b x := by
    simpa only [nnreal_smul_def, NNReal.coe_add, coe_add] using
      right_distrib_of_nonneg (EReal.coe_nonneg.2 a.coe_nonneg) (EReal.coe_nonneg.2 b.coe_nonneg)
  zero_smul x := by simp [nnreal_smul_def]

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
