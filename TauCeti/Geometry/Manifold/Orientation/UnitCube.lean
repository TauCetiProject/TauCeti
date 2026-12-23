/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.UnitCube
public import TauCeti.Geometry.Manifold.Orientation.Basic

/-!
# The standard orientation of the unit cube

The closed unit cube `[0, 1]ⁿ`, modelled on itself by `TauCeti.modelWithCornersUnitCube`, carries
the constant orientation `TauCeti.Manifold.Orientation.unitCube` of its model, given by the
standard basis of `Fin n → ℝ` (`TauCeti.Manifold.Orientation.unitCube_eq_model`).
-/

public section

open Set

namespace TauCeti

/-- The standard orientation of the unit cube `[0, 1]ⁿ`: the constant orientation of its model,
given by the standard basis of `Fin n → ℝ`. -/
noncomputable def Manifold.Orientation.unitCube (n : ℕ) :
    Manifold.Orientation (modelWithCornersUnitCube n) (Icc (0 : Fin n → ℝ) 1) (Fin n) :=
  Manifold.Orientation.model (Pi.basisFun ℝ (Fin n)).orientation
    ((Fintype.card_fin n).trans (Module.finrank_fin_fun ℝ).symm)

/-- The standard orientation of the unit cube is the constant model orientation of the standard
basis. -/
theorem Manifold.Orientation.unitCube_eq_model (n : ℕ) :
    Manifold.Orientation.unitCube n =
      Manifold.Orientation.model (Pi.basisFun ℝ (Fin n)).orientation
        ((Fintype.card_fin n).trans (Module.finrank_fin_fun ℝ).symm) :=
  (rfl)

/-- At every point, the tangent orientation of the standard orientation of the unit cube is the
orientation of the standard basis. -/
@[simp]
theorem Manifold.Orientation.orientationAt_unitCube (n : ℕ) (x : Icc (0 : Fin n → ℝ) 1) :
    (Manifold.Orientation.unitCube n).orientationAt x = (Pi.basisFun ℝ (Fin n)).orientation :=
  Manifold.Orientation.orientationAt_model _ _ x

end TauCeti
