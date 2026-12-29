/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten.Sphere

/-!
# Great spheres are totally geodesic

A linear isometry `L : E → F` of Euclidean spaces restricts to a map of unit spheres,
`LinearIsometry.unitSphereMap`, whose image is a great sphere of the unit sphere of `F`, of any
codimension. For the round metrics it is an isometric immersion with zero second fundamental form,
hence a minimal immersion.

## Main results

* `LinearIsometry.mvfderiv_coe_comp_unitSphereMap`: its differential, read in `F`, is `L`.
* `LinearIsometry.inner_mfderiv_unitSphereMap`: a great sphere is isometrically immersed.
* `LinearIsometry.immersionSecondFundamentalFormAt_unitSphereMap`: great spheres are totally
  geodesic.
* `LinearIsometry.isMinimalImmersion_unitSphereMap`: great spheres are minimal.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

open Bundle CovariantDerivative Metric Module TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace LinearIsometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n N : ℕ}
  [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ F = N + 1)]

/-- The differential of the great sphere of a linear isometry `L`, read in the ambient space, is
`L`. -/
theorem mvfderiv_coe_comp_unitSphereMap (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (((↑) : sphere (0 : F) 1 → F) ∘ L.unitSphereMap) x v =
      L (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v) := by
  have h : ((↑) : sphere (0 : F) 1 → F) ∘ L.unitSphereMap =
      L.toContinuousLinearMap ∘ ((↑) : sphere (0 : E) 1 → E) :=
    funext fun y ↦ by simp
  rw [h, mvfderiv_comp x
    ((L.toContinuousLinearMap.contMDiff (n := 1)).mdifferentiable one_ne_zero _)
    ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero x),
    ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv_apply, ContinuousLinearMap.fderiv,
    LinearIsometry.coe_toContinuousLinearMap, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]

/-- A great sphere is an isometric immersion. -/
theorem inner_mfderiv_unitSphereMap (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) x) :
    ⟪mfderiv (𝓡 n) (𝓡 N) L.unitSphereMap x v, mfderiv (𝓡 n) (𝓡 N) L.unitSphereMap x w⟫_ℝ =
      ⟪v, w⟫_ℝ := by
  rw [inner_mfderiv_sphere (L.isImmersion_unitSphereMap.contMDiff.mdifferentiable one_ne_zero x),
    mvfderiv_coe_comp_unitSphereMap, mvfderiv_coe_comp_unitSphereMap, L.inner_map_map,
    inner_tangentSpace_sphere]

variable [FiniteDimensional ℝ E]

/-- **Great spheres are totally geodesic**: their second fundamental form in the unit sphere is
zero. -/
theorem immersionSecondFundamentalFormAt_unitSphereMap (L : E →ₗᵢ[ℝ] F) (x : sphere (0 : E) 1) :
    immersionSecondFundamentalFormAt (I := 𝓡 n) (leviCivitaConnection (𝓡 N) (sphere (0 : F) 1))
      L.unitSphereMap x = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  set B := immersionSecondFundamentalFormAt (I := 𝓡 n)
    (leviCivitaConnection (𝓡 N) (sphere (0 : F) 1)) L.unitSphereMap x v w with hB
  set b : F := mvfderiv (𝓡 N) ((↑) : sphere (0 : F) 1 → F) (L.unitSphereMap x) B with hb
  have hd : MDifferentiableAt (𝓡 n) (𝓡 N) L.unitSphereMap x :=
    L.isImmersion_unitSphereMap.contMDiff.mdifferentiable one_ne_zero x
  -- `B` read in `F` is orthogonal to the image of `L`: to `L x`, since `B` is tangent to the
  -- sphere, and to `L (x^⊥)`, since `B` is normal to the great sphere.
  have hL (e : E) : ⟪b, L e⟫_ℝ = 0 := by
    have hx : ⟪b, L x⟫_ℝ = 0 := by
      rw [← L.coe_unitSphereMap_apply, real_inner_comm, hb]
      exact inner_coe_mvfderiv_subtypeVal_sphere _ _
    set e' : E := e - ⟪(x : E), e⟫_ℝ • (x : E) with he'
    have h1 : ⟪(x : E), e'⟫_ℝ = 0 := by
      rw [he', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere]
      ring
    have h2 : ⟪b, L e'⟫_ℝ = 0 := by
      rw [← mvfderiv_subtypeVal_sphereTangentProj_of_inner_eq_zero (n := n) h1,
        ← mvfderiv_coe_comp_unitSphereMap, mvfderiv_comp x
          ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero _) hd,
        ContinuousLinearMap.comp_apply, hb, ← inner_tangentSpace_sphere, real_inner_comm]
      exact mem_orthogonalNormalSpace_iff.1 (immersionSecondFundamentalFormAt_mem v w) _
    have h3 : L e = L e' + ⟪(x : E), e⟫_ℝ • L x := by
      rw [← map_smul, ← map_add, he', sub_add_cancel]
    rw [h3, inner_add_right, h2, real_inner_smul_right, hx, mul_zero, add_zero]
  -- It is orthogonal to the constant normal fields, by the Weingarten equation.
  have hN {u : F} (hu : ∀ e, ⟪L e, u⟫_ℝ = 0) : ⟪b, u⟫_ℝ = 0 := by
    have h := inner_mvfderiv_immersionSecondFundamentalFormAt_sphere
      (L.isImmersion_unitSphereMap (m := n) (n := N)).contMDiff.contMDiffAt
      (N := fun _ : sphere (0 : E) 1 ↦ u)
      mdifferentiableAt_const (.of_forall fun y ↦ by rw [L.coe_unitSphereMap_apply, hu])
      (.of_forall fun y a ↦ by rw [mvfderiv_coe_comp_unitSphereMap, hu]) v w
    rw [← hB, ← hb] at h
    have h0 : mvfderiv (𝓡 n) (fun _ : sphere (0 : E) 1 ↦ u) x v = 0 := by
      rw [mvfderiv_const]
      exact zero_apply v
    rwa [h0, inner_zero_left, neg_zero] at h
  -- The two families span `F`.
  have hb0 : b = 0 := by
    obtain ⟨p, ⟨e, rfl⟩, q, hq, hpq⟩ :=
      (LinearMap.range L.toLinearMap).exists_add_mem_mem_orthogonal b
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [hpq]
    rw [inner_add_right, LinearIsometry.coe_toLinearMap, hL,
      hN fun e ↦ (Submodule.mem_orthogonal _ _).1 hq _ (LinearMap.mem_range_self _ e), add_zero]
  have hB0 : B = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_tangentSpace_sphere, ← hb, hb0, inner_zero_left]
  simpa only [zero_apply] using hB0

/-- **Great spheres are minimal** in the unit sphere. -/
theorem isMinimalImmersion_unitSphereMap (L : E →ₗᵢ[ℝ] F) :
    IsMinimalImmersion (𝓡 n) (leviCivitaConnection (𝓡 N) (sphere (0 : F) 1)) L.unitSphereMap :=
  isMinimalImmersion_of_secondFundamentalFormAt_eq_zero
    (isLeviCivitaConnection_leviCivitaConnection (𝓡 N)) L.isImmersion_unitSphereMap.contMDiff
    (inner_mfderiv_unitSphereMap L) (immersionSecondFundamentalFormAt_unitSphereMap L)

end LinearIsometry
