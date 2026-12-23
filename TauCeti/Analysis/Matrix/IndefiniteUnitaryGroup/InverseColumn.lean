/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import Mathlib.Topology.Algebra.Group.Units

/-!
# Columns of the inverse of an isometry

For an isometry `y` of a form `A` over `𝕜 = ℝ` or `ℂ` and a map `e : α → n` of indices, the
vectors `y⁻¹ v_{e a}` are the columns of `y⁻¹` at the indices `e a`, viewed in Euclidean space.
When `e` is injective they are linearly independent, and each depends continuously on `y`. The
Bessel frames of the split and graded forms are the instances at their frame indices.

## Main definitions

* `Matrix.unitaryGroupOf.invColumn`: the column of `y⁻¹` at `e a`, in Euclidean space.

## Main statements

* `Matrix.unitaryGroupOf.linearIndependent_invColumn`,
  `Matrix.unitaryGroupOf.continuous_invColumn`.
-/

public section

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
  {α : Type*}

/-- The column of `y⁻¹` at the index `e a`, viewed in Euclidean space. -/
def invColumn (e : α → n) (y : unitaryGroupOf A) (a : α) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 fun i ↦ ((y⁻¹ : GL n 𝕜) : Matrix n n 𝕜) i (e a)

/-- The coordinates of `invColumn e y a` are the entries of `y⁻¹` in the column `e a`. -/
@[simp]
theorem invColumn_apply (e : α → n) (y : unitaryGroupOf A) (a : α) (i : n) :
    invColumn e y a i = ((y⁻¹ : GL n 𝕜) : Matrix n n 𝕜) i (e a) :=
  (rfl)

/-- `invColumn e y a` is the column of `y⁻¹` at `e a` in Euclidean space. -/
theorem invColumn_eq_toLp_col (e : α → n) (y : unitaryGroupOf A) (a : α) :
    invColumn e y a = WithLp.toLp 2 (((y⁻¹ : GL n 𝕜) : Matrix n n 𝕜).col (e a)) :=
  (rfl)

/-- Columns of `y⁻¹` at distinct indices are linearly independent. -/
theorem linearIndependent_invColumn {e : α → n} (he : Function.Injective e)
    (y : unitaryGroupOf A) : LinearIndependent 𝕜 (invColumn e y) := by
  have hA : LinearIndependent 𝕜 ((y⁻¹ : GL n 𝕜) : Matrix n n 𝕜).col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr (y⁻¹ : GL n 𝕜).isUnit
  let f := (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm
  exact (hA.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)).comp _ he

/-- Each column of `y⁻¹` depends continuously on the isometry `y`. -/
theorem continuous_invColumn (e : α → n) (a : α) :
    Continuous fun y : unitaryGroupOf A ↦ invColumn e y a := by
  have hc := (unitaryGroupOf.continuous_val (A := A)).comp
    (continuous_inv : Continuous fun y : unitaryGroupOf A ↦ y⁻¹)
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (continuous_apply _).comp ((continuous_apply i).comp hc)

end Matrix.unitaryGroupOf
