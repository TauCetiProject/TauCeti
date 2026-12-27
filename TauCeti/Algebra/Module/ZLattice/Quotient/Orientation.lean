/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient.LinearAction
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Orientation of the integral linear action on a complex torus

For any full discrete lattice in a finite-dimensional complex normed space, the orientation
sign of the real linear action on its quotient is the determinant of the integral matrix.

## Main declarations

* `Module.Basis.orientationSign_torusLinearDiffeomorphHom` computes the local sign for the
  canonical complex orientation.
* `Module.Basis.isOrientationPreservingAt_torusLinearDiffeomorphHom_iff` characterizes
  preservation of the canonical complex orientation.
* `Module.Basis.isOrientationReversingAt_torusLinearDiffeomorphHom_iff` characterizes
  reversal of the canonical complex orientation.
-/

public section

open Matrix TauCeti TauCeti.Manifold.Orientation
open scoped Manifold

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L)

/-- For the canonical complex orientation of the quotient, the local orientation sign of the
realized matrix at every point is its integer determinant. -/
@[simp]
theorem orientationSign_torusLinearDiffeomorphHom (A : GL ι ℤ)
    (x : AddAction.orbitRel.Quotient L E) :
    orientationSign
        (complexManifoldOrientation E (AddAction.orbitRel.Quotient L E))
        (complexManifoldOrientation E (AddAction.orbitRel.Quotient L E))
        (b.torusLinearDiffeomorphHom A).val x = A.val.det := by
  have hd : ContinuousLinearMap.det (M := E)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (b.torusLinearDiffeomorphHom A).val x) = (A.val.det : ℝ) := by
    calc
      -- The tangent spaces at `x` and its image are definitionally the real model space `E`.
      _ = ((b.torusLinearLift A).toContinuousLinearEquiv : E →L[ℝ] E).det :=
        congrArg (fun D : E →L[ℝ] E ↦ D.det) (b.mfderiv_torusLinearDiffeomorphHom A x)
      _ = _ := by
        rw [ContinuousLinearEquiv.det_coe, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv,
          b.det_torusLinearLift]
  rcases Int.isUnit_iff.mp (Matrix.isUnits_det_units A) with h | h
  · rw [h, orientationSign_eq_one_iff,
      isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos, hd, h]
    norm_num
  · rw [h, orientationSign_eq_neg_one_iff,
      isOrientationReversingAt_complexManifoldOrientation_iff_det_neg, hd, h]
    norm_num

/-- The action preserves the complex orientation at a point exactly when its matrix has
determinant one. -/
theorem isOrientationPreservingAt_torusLinearDiffeomorphHom_iff (A : GL ι ℤ)
    (x : AddAction.orbitRel.Quotient L E) :
    IsOrientationPreservingAt
        (complexManifoldOrientation E (AddAction.orbitRel.Quotient L E))
        (complexManifoldOrientation E (AddAction.orbitRel.Quotient L E))
        (b.torusLinearDiffeomorphHom A).val x ↔ A.val.det = 1 := by
  rw [← orientationSign_eq_one_iff, orientationSign_torusLinearDiffeomorphHom]

/-- The action reverses the complex orientation at a point exactly when its matrix has
determinant minus one. -/
theorem isOrientationReversingAt_torusLinearDiffeomorphHom_iff (A : GL ι ℤ)
    (x : AddAction.orbitRel.Quotient L E) :
    IsOrientationReversingAt
        (complexManifoldOrientation E (AddAction.orbitRel.Quotient L E))
        (complexManifoldOrientation E (AddAction.orbitRel.Quotient L E))
        (b.torusLinearDiffeomorphHom A).val x ↔ A.val.det = -1 := by
  rw [← orientationSign_eq_neg_one_iff, orientationSign_torusLinearDiffeomorphHom]

end Module.Basis
