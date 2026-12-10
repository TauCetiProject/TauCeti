/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Euclidean
public import TauCeti.Geometry.Manifold.Orientation.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic

/-!
# The orientation of the flat torus

The standard orientation of `ℝⁿ`, in which the standard basis is positive, descends to the flat
torus `ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus.orientation n`), since the integer lattice acts by
translations (`Submodule.orbitRelQuotientOrientation`). Its tangent spaces are `ℝⁿ`, on which it
is the orientation of the standard basis at every point
(`TauCeti.FlatTorus.orientationAt_orientation`), and the projection `π : ℝⁿ → ℝⁿ / ℤⁿ` preserves
orientation (`TauCeti.FlatTorus.isOrientationPreservingAt_mk`). With the flat metric this makes
the flat torus a compact oriented Riemannian manifold, on which Hodge theory applies.

## Main definitions

* `TauCeti.FlatTorus.orientation n`: the standard orientation of the flat torus.

## Main results

* `TauCeti.FlatTorus.orientationAt_orientation`: the standard basis is positive at every point.
* `TauCeti.FlatTorus.isOrientationPreservingAt_mk`: the projection preserves orientation.
-/

public section

noncomputable section

open TauCeti.Manifold.Orientation
open scoped Manifold

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

variable {n : ℕ}

/-- The standard orientation of the flat torus `ℝⁿ / ℤⁿ`, descended from the orientation of `ℝⁿ`
in which the standard basis is positive. -/
def orientation (n : ℕ) : Manifold.Orientation 𝓘(ℝ, ℝ^n) (FlatTorus n) (Fin n) :=
  (lattice n).orbitRelQuotientOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
    (by simp)

/-- At every point of the flat torus, whose tangent spaces are `ℝⁿ`, the standard orientation is
the orientation of the standard basis. -/
@[simp]
theorem orientationAt_orientation (x : FlatTorus n) :
    (orientation n).orientationAt x = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation :=
  (lattice n).orientationAt_orbitRelQuotientOrientation _ _ x

/-- The projection `π : ℝⁿ → ℝⁿ / ℤⁿ` preserves orientation, from the standard orientation of
`ℝⁿ` to that of the flat torus. -/
theorem isOrientationPreservingAt_mk (x : ℝ^n) :
    IsOrientationPreservingAt (euclideanSpace n) (orientation n) mk x := by
  rw [euclideanSpace_eq_model, show (mk : (ℝ^n) → FlatTorus n) = _ from funext mk_def]
  exact (lattice n).isOrientationPreservingAt_orbitRelQuotient_mk _ _ x

end FlatTorus

end TauCeti
