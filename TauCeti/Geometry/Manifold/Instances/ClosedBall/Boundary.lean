/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import Mathlib.Geometry.Manifold.Instances.Sphere

import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The sphere as the actual smooth boundary of the closed ball

The standard sphere manifold and the intrinsic boundary manifold of the closed ball are
canonically analytically diffeomorphic. Both directions are the same ambient point; their
smoothness follows from the actual inclusion maps and the boundary smoothness criterion.
In particular the unit circle `Circle` is homeomorphic to the boundary of the closed unit disc
of `ℂ` (`TauCeti.circleHomeomorphBoundaryClosedBall`).
-/

public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

local instance : IsManifold (𝓡 n) ω
    ((𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :=
  isManifold_boundary (n := n) (closedBall (0 : E) 1)

/-- The standard unit sphere is analytically diffeomorphic to the actual intrinsic boundary
of the closed unit ball. The map preserves the underlying ambient point. -/
def sphereDiffeomorphBoundaryClosedBall :
    sphere (0 : E) 1 ≃ₘ^ω⟮𝓡 n, 𝓡 n⟯
      (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) where
  toEquiv :=
    { toFun := fun x ↦ ⟨⟨x.val, sphere_subset_closedBall x.property⟩, by
        rw [boundary_closedBall]
        exact x.property⟩
      invFun := fun x ↦ ⟨x.val.val, by
        simpa only [boundary_closedBall, mem_preimage] using x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  contMDiff_toFun := by
    apply (contMDiff_iff_comp_subtypeVal_boundary (n := n)).mpr
    apply (contMDiff_iff_comp_subtypeVal_closedBall (n := n + 1)).mpr
    exact contMDiff_coe_sphere
  contMDiff_invFun := by
    apply ContMDiff.codRestrict_sphere
    exact contMDiff_subtypeVal_closedBall.comp
      (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ω) (closedBall (0 : E) 1)).contMDiff

/-- The identification of the sphere with the intrinsic boundary preserves its ambient point. -/
@[simp]
theorem sphereDiffeomorphBoundaryClosedBall_apply_coe (x : sphere (0 : E) 1) :
    ((sphereDiffeomorphBoundaryClosedBall (n := n) x).val : E) = x.val := (rfl)

/-- The sphere inclusion derivative agrees with the derivative of the boundary inclusion after
transporting the tangent vector by the canonical diffeomorphism. -/
theorem mfderiv_coe_sphere_apply_eq_boundary (x : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, E) Subtype.val x v =
      mfderiv (𝓡 n) 𝓘(ℝ, E) (fun y ↦ (y.val : E))
        (sphereDiffeomorphBoundaryClosedBall (n := n) x)
        (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeomorphBoundaryClosedBall (n := n)) x v) := by
  let e := sphereDiffeomorphBoundaryClosedBall (n := n) (E := E)
  have hg := (contMDiff_subtypeVal_closedBall (n := n + 1) (k := 1)).comp
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1) (closedBall (0 : E) 1)).contMDiff
  have hcomp : (fun y ↦ ((e y).val : E)) = Subtype.val :=
    funext sphereDiffeomorphBoundaryClosedBall_apply_coe
  rw [← hcomp]
  exact mfderiv_comp_apply x (hg.mdifferentiableAt one_ne_zero)
    ((e.contMDiff x).mdifferentiableAt (by simp)) v

/-- The inverse identification preserves the ambient point of the boundary. -/
@[simp]
theorem sphereDiffeomorphBoundaryClosedBall_symm_apply_coe
    (x : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    ((sphereDiffeomorphBoundaryClosedBall (n := n)).symm x).val = x.val.val := (rfl)

/-- The intrinsic boundary of the closed unit ball is nonempty. -/
instance instNonemptyBoundaryClosedBall :
    Nonempty ((𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :=
  haveI : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = n + 1)
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.map sphereDiffeomorphBoundaryClosedBall

/-- The unit circle `Circle` is homeomorphic to the actual intrinsic boundary of the closed unit
disc of `ℂ`. The map preserves the underlying complex number. -/
def circleHomeomorphBoundaryClosedBall :
    Circle ≃ₜ (𝓡∂ 2).boundary (closedBall (0 : ℂ) 1) :=
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  Circle.homeomorphSphere.trans (sphereDiffeomorphBoundaryClosedBall (n := 1)).toHomeomorph

/-- The identification of the circle with the boundary of the disc preserves the complex
number. -/
@[simp]
theorem circleHomeomorphBoundaryClosedBall_apply_coe (z : Circle) :
    ((circleHomeomorphBoundaryClosedBall z).val : ℂ) = z := by
  simp [circleHomeomorphBoundaryClosedBall]

/-- The inverse identification preserves the complex number of the boundary point. -/
@[simp]
theorem circleHomeomorphBoundaryClosedBall_symm_apply_coe
    (x : (𝓡∂ 2).boundary (closedBall (0 : ℂ) 1)) :
    ((circleHomeomorphBoundaryClosedBall.symm x : Circle) : ℂ) = x.val.val := by
  simp [circleHomeomorphBoundaryClosedBall]

end TauCeti
