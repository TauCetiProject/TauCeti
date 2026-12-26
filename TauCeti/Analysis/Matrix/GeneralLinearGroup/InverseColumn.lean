/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix

/-!
# Columns of the inverse of an invertible matrix

For `g : GL n 𝕜` over a semiring `𝕜` and a map `e : α → n` of indices, `invCol e g a` is the
column of `g⁻¹` at the index `e a`, viewed in Euclidean space. Each column depends continuously on
`g`, and over a commutative ring the columns are linearly independent when `e` is injective. The
Bessel frames of the split and graded forms are the instances at their frame indices, for `g` an
isometry.

## Main definitions

* `Matrix.GeneralLinearGroup.invCol`: the column of `g⁻¹` at `e a`, in Euclidean space.

## Main statements

* `Matrix.GeneralLinearGroup.linearIndependent_invCol`,
  `Matrix.GeneralLinearGroup.continuous_invCol`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*}

section Semiring

variable {𝕜 : Type*} [Semiring 𝕜]

/-- The column of `g⁻¹` at the index `e a`, viewed in Euclidean space. -/
def invCol (e : α → n) (g : GL n 𝕜) (a : α) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 (((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜).col (e a))

/-- `invCol e g a` is the column of `g⁻¹` at `e a` in Euclidean space. -/
theorem invCol_eq_toLp_col (e : α → n) (g : GL n 𝕜) (a : α) :
    invCol e g a = WithLp.toLp 2 (((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜).col (e a)) :=
  (rfl)

/-- The coordinates of `invCol e g a` are the entries of `g⁻¹` in the column `e a`. -/
@[simp]
theorem invCol_apply (e : α → n) (g : GL n 𝕜) (a : α) (i : n) :
    invCol e g a i = ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜) i (e a) := by
  rw [invCol_eq_toLp_col, PiLp.toLp_apply, Matrix.col_apply]

/-- Each column of `g⁻¹` depends continuously on `g`. -/
theorem continuous_invCol [TopologicalSpace 𝕜] (e : α → n) (a : α) :
    Continuous fun g : GL n 𝕜 ↦ invCol e g a := by
  have hc : Continuous fun g : GL n 𝕜 ↦ ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := Units.continuous_coe_inv
  simp_rw [invCol_eq_toLp_col, Matrix.col_apply']
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ hc.matrix_elem i (e a)

end Semiring

section CommRing

variable {𝕜 : Type*} [CommRing 𝕜]

/-- Columns of `g⁻¹` at distinct indices are linearly independent. -/
theorem linearIndependent_invCol {e : α → n} (he : Function.Injective e) (g : GL n 𝕜) :
    LinearIndependent 𝕜 (invCol e g) := by
  have hA : LinearIndependent 𝕜 ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜).col :=
    Matrix.linearIndependent_cols_of_isUnit (g⁻¹ : GL n 𝕜).isUnit
  let f := (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm
  exact (hA.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)).comp _ he

end CommRing

end Matrix.GeneralLinearGroup
