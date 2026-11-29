/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
public import TauCeti.Geometry.Manifold.Orientation.ClosedBall
public import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward

/-!
# The outward orientation of a ball boundary

The manifold boundary of the closed unit ball has the outward-normal orientation of its unit
sphere under the native sphere-to-boundary diffeomorphism.
-/

public noncomputable section

open Metric Module
open scoped Manifold ContDiff

namespace TauCeti

open Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

local notation "B" => closedBall (0 : E) 1
local notation "S" => sphere (0 : E) 1
local notation "Bd" => ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) B

local instance : IsManifold (𝓡 n) ω Bd := isManifold_boundary (n := n) B
local instance : IsManifold (𝓡 n) 1 Bd := isManifold_boundary (n := n) B

/-- The diffeomorphism from the sphere onto the intrinsic boundary of the closed ball preserves
their outward orientations. -/
theorem isOrientationPreservingAt_sphereDiffeomorphBoundaryClosedBall
    (o : _root_.Orientation ℝ E (Fin (n + 1))) (u : S) :
    IsOrientationPreservingAt o.sphereOrientation (boundaryOrientation (closedBall o))
      sphereDiffeomorphBoundaryClosedBall u := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos ((Fact.out : finrank ℝ E = n + 1) ▸ Nat.succ_pos n)
  let d := sphereDiffeomorphBoundaryClosedBall (n := n) (E := E)
  let x : Bd := d u
  let A := d.mfderivToContinuousLinearEquiv (by simp) u
  let b := finBasisOfFinrankEq ℝ (TangentSpace (𝓡 n) u) (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let b' := b.map A.toLinearEquiv
  have hA : (A : _ →L[ℝ] _) = mfderiv (𝓡 n) (𝓡 n) d u :=
    d.mfderivToContinuousLinearEquiv_coe (by simp)
  have hbb' (i : Fin n) : mfderiv (𝓡 n) (𝓡 n) d u (b i) = b' i := by
    rw [← hA, Module.Basis.map_apply]
    rfl
  let ι : B → E := Subtype.val
  let j : Bd → E := fun p ↦ ι p.val
  have ht (i : Fin n) :
      mfderiv (𝓡 n) 𝓘(ℝ, E) j x (b' i) =
        mvfderiv (𝓡 n) (Subtype.val : S → E) u (b i) := by
    rw [← hbb' i, mvfderiv_apply_eq_mfderiv_apply]
    exact (mfderiv_coe_sphere_apply_eq_boundary u (b i)).symm
  let v : TangentSpace (𝓡∂ (n + 1)) (x : B) :=
    (subtypeValClosedBallTangentEquiv (n := n + 1) x.val).symm (x.val : E)
  have hv : IsOutwardPointing (x : B) v := isOutwardPointing_closedBall_radial x.val x.property
  have hrad : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) ι x.val v = (u : E) := by
    exact (mfderiv_subtypeVal_closedBall_symm_apply (n := n + 1) x.val (x.val : E)).trans
      (sphereDiffeomorphBoundaryClosedBall_apply_coe u)
  let B' := basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.finCons_mvfderiv_coe_sphere u b.linearIndependent)
    (by simp only [Fintype.card_fin]; exact (Fact.out : finrank ℝ E = n + 1).symm)
  have hB' : ⇑B' = Fin.cons (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) ι x.val v)
      (fun i ↦ mfderiv (𝓡 n) 𝓘(ℝ, E) j x (b' i)) := by
    simp only [B', coe_basisOfLinearIndependentOfCardEqFinrank, hrad, ht]
  rw [isOrientationPreservingAt_iff_of_basis b b' hbb',
    boundaryOrientation_spec_of_isOrientationPreservingAt x
      (o.isOrientationPreservingAt_subtypeVal_closedBall x.val) hv b' B' hB',
    orientationAt_model, o.orientation_eq_orientationAt_sphereOrientation_iff]
  have hvol := _root_.Orientation.volumeForm_apply_pos_iff (o := o) (b := B')
  rw [show ⇑B' = Fin.cons (u : E) (fun i ↦
      mvfderiv (𝓡 n) (Subtype.val : S → E) u (b i)) from
    coe_basisOfLinearIndependentOfCardEqFinrank _ _] at hvol
  change _ ↔ B'.orientation = o
  exact hvol

end TauCeti
