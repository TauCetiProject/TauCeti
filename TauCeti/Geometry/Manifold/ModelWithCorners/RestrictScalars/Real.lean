/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

import Mathlib.Tactic.TypeStar

/-!
# Real models with corners

`ModelWithCorners.toRealModel` uses the caller's real normed-space structure to view a model
with corners over `ℝ`, keeping its coordinate partial equivalence. For a boundaryless model,
`ModelWithCorners.toRealModel_eq_restrictScalars` identifies this construction with restriction
of scalars to `ℝ`.
-/

public section

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H)

/-- Regard a model with corners as a real model on the caller's real normed space, preserving
the coordinate partial equivalence. -/
def toRealModel : ModelWithCorners ℝ E H :=
  ofConvexRange I.toPartialEquiv I.source_eq
    (I.target_eq.symm ▸ I.convex_range) I.continuous I.continuous_symm
    (I.target_eq.symm ▸ I.nonempty_interior)

/-- The real model has the original coordinate partial equivalence. -/
@[simp]
theorem toRealModel_toPartialEquiv : I.toRealModel.toPartialEquiv = I.toPartialEquiv :=
  (rfl)

/-- The real model has the original forward coordinate map. -/
@[simp, mfld_simps]
theorem coe_toRealModel : ⇑I.toRealModel = I :=
  (rfl)

/-- The real model has the original inverse coordinate map. -/
@[simp, mfld_simps]
theorem coe_toRealModel_symm : ⇑I.toRealModel.symm = I.symm :=
  (rfl)

/-- For a boundaryless model, the real model agrees with restriction of scalars to `ℝ`. -/
theorem toRealModel_eq_restrictScalars [I.Boundaryless] :
    I.toRealModel = I.restrictScalars ℝ := by
  apply ModelWithCorners.ext <;> rw [toRealModel_toPartialEquiv, restrictScalars_toPartialEquiv]

end ModelWithCorners
