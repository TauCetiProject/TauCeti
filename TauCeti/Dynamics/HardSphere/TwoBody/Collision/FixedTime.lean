/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Map
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# The two-body map at a fixed time has unit Jacobian

For a fixed time `s`, the two-body map `B_s(a, u)` of two hard spheres of diameter `ε` is, on the
open set `{⟪a, u⟫ < 0, D > 0, τ < s}` of states colliding strictly before time `s`
(`TauCeti.HardSphere.isOpen_collidesBefore`), the free transport `S_s(a, u) = (a + s u, u)` after
the collision map `C` (`TauCeti.HardSphere.twoBodyMap_eventuallyEq`). Here `S_s` is the shear
`ContinuousLinearMap.shearEquiv` along `s • id`. Its derivative is
`S_s ∘ DC` (`TauCeti.HardSphere.hasFDerivAt_twoBodyMap`), and since the shear `S_s` and `DC` both
have determinant `1`, so does the derivative of `B_s`
(`TauCeti.HardSphere.det_fderiv_twoBodyMap`). The time `s` is held fixed: the map
`(a, u) ↦ B_{τ(a, u) + c}(a, u)` is a different map, whose Jacobian may vanish.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 28 (the unit Jacobian of the two-body map).
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The states colliding strictly before time `s`: approaching, with positive reduced
discriminant and collision time less than `s`. -/
def collidesBefore (ε s : ℝ) : Set (E × E) :=
  {p | ⟪p.1, p.2⟫_ℝ < 0 ∧ 0 < collisionDiscriminant ε p.1 p.2 ∧ collisionTime ε p.1 p.2 < s}

@[simp]
theorem mem_collidesBefore {ε s : ℝ} {p : E × E} :
    p ∈ collidesBefore ε s ↔
      ⟪p.1, p.2⟫_ℝ < 0 ∧ 0 < collisionDiscriminant ε p.1 p.2 ∧ collisionTime ε p.1 p.2 < s :=
  .rfl

/-- A state colliding strictly before time `s` has a collision by time `s`. -/
theorem hasCollisionBy_of_mem_collidesBefore {ε s : ℝ} {p : E × E}
    (hp : p ∈ collidesBefore ε s) : HasCollisionBy ε s p.1 p.2 :=
  (hasCollisionBy_iff _ _ _ _).2 ⟨hp.1, hp.2.1, hp.2.2.le⟩

/-- The states colliding strictly before time `s` form an open set. -/
theorem isOpen_collidesBefore (ε s : ℝ) : IsOpen (collidesBefore ε s : Set (E × E)) := by
  have hτ := ((contDiffOn_collisionTime (n := 0) (E := E) ε).continuousOn).isOpen_inter_preimage
    (isOpen_collisionDiscriminant_pos ε) (isOpen_Iio (a := s))
  have hin : IsOpen {p : E × E | ⟪p.1, p.2⟫_ℝ < 0} :=
    isOpen_lt (continuous_fst.inner continuous_snd) continuous_const
  convert hin.inter hτ using 1
  ext p
  simp

/-- Near a state colliding strictly before time `s`, the two-body map at time `s` is the free
transport `S_s` after the collision map: `B_s = S_s ∘ C`. -/
theorem twoBodyMap_eventuallyEq {ε s : ℝ} {p : E × E} (hp : p ∈ collidesBefore ε s) :
    (fun z : E × E ↦ twoBodyMap ε s z.1 z.2) =ᶠ[𝓝 p]
      fun z ↦ (s • ContinuousLinearMap.id ℝ E).shearEquiv (collisionMap ε z) := by
  filter_upwards [(isOpen_collidesBefore ε s).mem_nhds hp] with z hz
  rw [twoBodyMap_eq_collisionMap (hasCollisionBy_of_mem_collidesBefore hz), shearEquiv_apply,
    smul_apply, id_apply]

/-- **The derivative of the two-body map at a fixed time** `s`, at a state colliding strictly
before `s`, is `S_s ∘ DC`. -/
theorem hasFDerivAt_twoBodyMap {ε s : ℝ} {p : E × E} (hp : p ∈ collidesBefore ε s) :
    HasFDerivAt (fun z : E × E ↦ twoBodyMap ε s z.1 z.2)
      (((s • ContinuousLinearMap.id ℝ E).shearEquiv : (E × E) →L[ℝ] (E × E)).comp
        (fderiv ℝ (collisionMap ε) p)) p := by
  have hC : DifferentiableAt ℝ (collisionMap ε) p :=
    ((contDiffOn_collisionMap (n := 1) ε).contDiffAt
      (eventually_collisionDiscriminant_pos hp.2.1)).differentiableAt (by simp)
  exact ((s • ContinuousLinearMap.id ℝ E).shearEquiv.hasFDerivAt.comp p
    hC.hasFDerivAt).congr_of_eventuallyEq (twoBodyMap_eventuallyEq hp)

/-- **The two-body map at a fixed time has unit Jacobian**: at a state colliding strictly before
time `s`, the derivative of `(a, u) ↦ B_s(a, u)`, with `s` held fixed, has determinant `1`. -/
theorem det_fderiv_twoBodyMap {ε s : ℝ} {p : E × E} (hp : p ∈ collidesBefore ε s) :
    LinearMap.det
      (fderiv ℝ (fun z : E × E ↦ twoBodyMap ε s z.1 z.2) p : (E × E) →ₗ[ℝ] (E × E)) = 1 := by
  -- The shear `S_s`, read as a linear map, is `LinearMap.shear` of `s • id`.
  have hS : (((s • ContinuousLinearMap.id ℝ E).shearEquiv : (E × E) →L[ℝ] (E × E)) :
      (E × E) →ₗ[ℝ] (E × E)) =
      (((s • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).shear : (E × E) →ₗ[ℝ] (E × E)) :=
    LinearMap.ext fun _ ↦ by simp
  rw [(hasFDerivAt_twoBodyMap hp).fderiv, toLinearMap_comp, LinearMap.det_comp, hS,
    LinearMap.det_coe_shear, one_mul, det_fderiv_collisionMap hp.2.1]

end TauCeti.HardSphere
