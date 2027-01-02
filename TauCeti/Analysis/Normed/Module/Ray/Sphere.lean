/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Topology.Algebra.Module.Ray
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Ray

/-!
# The unit sphere and the sphere of rays

In a real normed space `V` each ray contains exactly one unit vector, its normalization. So the unit
sphere is homeomorphic to the space of rays `Module.Ray ℝ V` with its quotient topology. Applied to
`ℝⁿ`, this shows that the space of rays of every finite-dimensional real topological vector space is
compact, whether or not its topology comes from a norm.

## Main definitions

* `Module.Ray.sphereHomeomorph`: the unit sphere of a real normed space is homeomorphic to the
  space of rays.

## Main results

* `Module.Ray.instCompactSpace`: the space of rays of a finite-dimensional real topological vector
  space is compact.
-/

public section

open Topology

namespace Module.Ray

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Nonzero vectors on the same ray have the same normalization. -/
private theorem factorsThrough_normalizeToSphere :
    Function.FactorsThrough
      (TauCeti.normalizeToSphere (Subtype.val : {v : V // v ≠ 0} → V) continuous_subtypeVal
        Subtype.property)
      fun v : {v : V // v ≠ 0} ↦ rayOfNeZero ℝ (v : V) v.property := fun v w h ↦
  Subtype.ext <| by
    simpa only [TauCeti.coe_normalizeToSphere_apply] using
      (NormedSpace.sameRay_iff_normalize_eq_of_ne v.property w.property).1
        ((ray_eq_iff v.property w.property).1 h)

/-- The unit vector on a ray, as a continuous map: normalization descends to the rays. -/
private noncomputable def unitVector : C(Module.Ray ℝ V, Metric.sphere (0 : V) 1) :=
  IsQuotientMap.lift (f := ⟨_, isQuotientMap_rayOfNeZero.continuous⟩) isQuotientMap_rayOfNeZero _
    factorsThrough_normalizeToSphere

private theorem coe_unitVector_rayOfNeZero {v : V} (hv : v ≠ 0) :
    (unitVector (rayOfNeZero ℝ v hv) : V) = NormedSpace.normalize v := by
  have h := DFunLike.congr_fun
    (IsQuotientMap.lift_comp (f := ⟨_, isQuotientMap_rayOfNeZero.continuous⟩)
      isQuotientMap_rayOfNeZero _ factorsThrough_normalizeToSphere) (⟨v, hv⟩ : {v : V // v ≠ 0})
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h
  rw [unitVector, h, TauCeti.coe_normalizeToSphere_apply]

/-- **The sphere of rays is a sphere**: the unit sphere of a real normed space is homeomorphic to
the space of rays, by sending a unit vector to its ray. -/
noncomputable def sphereHomeomorph : Metric.sphere (0 : V) 1 ≃ₜ Module.Ray ℝ V where
  toFun v := rayOfNeZero ℝ (v : V) (ne_zero_of_mem_unit_sphere v)
  invFun := unitVector
  left_inv v := Subtype.ext <| by
    rw [coe_unitVector_rayOfNeZero,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere v)]
  right_inv x := by
    induction x using Module.Ray.ind with | h v hv =>
    rw [ray_eq_iff, coe_unitVector_rayOfNeZero, NormedSpace.sameRay_normalize_left_iff]
  continuous_toFun := continuous_rayOfNeZero continuous_subtypeVal _
  continuous_invFun := unitVector.continuous

/-- The homeomorphism from the unit sphere sends a unit vector to its ray. -/
@[simp]
theorem sphereHomeomorph_apply (v : Metric.sphere (0 : V) 1) :
    sphereHomeomorph v = rayOfNeZero ℝ (v : V) (ne_zero_of_mem_unit_sphere v) :=
  (rfl)

/-- The unit vector on the ray of `v` is the normalization of `v`. -/
@[simp]
theorem coe_sphereHomeomorph_symm_rayOfNeZero {v : V} (hv : v ≠ 0) :
    (sphereHomeomorph.symm (rayOfNeZero ℝ v hv) : V) = NormedSpace.normalize v :=
  coe_unitVector_rayOfNeZero hv

/-- The space of rays of a finite-dimensional real topological vector space is compact. -/
instance instCompactSpace {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V] :
    CompactSpace (Module.Ray ℝ V) := by
  -- A basis gives a continuous linear equivalence from `ℝⁿ`, whose unit sphere is compact.
  let e := (Module.finBasis ℝ V).equivFun.symm
  have : CompactSpace (Module.Ray ℝ (Fin (Module.finrank ℝ V) → ℝ)) :=
    sphereHomeomorph.compactSpace
  exact (map e).surjective.compactSpace (continuous_map (LinearMap.continuous_on_pi e.toLinearMap))

end Module.Ray
