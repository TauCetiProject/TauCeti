/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Connected.LocallyPathConnected

/-!
# Spheres in normed spaces are locally path-connected

A sphere of positive radius in a real normed space is a quotient of the complement of its centre,
by radial projection. The complement is open in a locally convex space, so it is locally
path-connected, and so is the sphere (`locallyPathConnectedSpace_sphere`). A sphere of radius `0` is
a point and one of negative radius is empty. No dimension or inner product is assumed;
for Euclidean spheres this also follows from their manifold structure.

## Main results

* `locallyPathConnectedSpace_sphere`: spheres are locally path-connected.
-/

public section

open Metric Topology

/-- **Spheres in a real normed space are locally path-connected.** -/
theorem locallyPathConnectedSpace_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r : ℝ) : LocallyPathConnectedSpace (sphere c r) := by
  rcases le_or_gt r 0 with hr | hr
  · have : Subsingleton (sphere c r) := (subsingleton_sphere c hr).coe_sort
    infer_instance
  -- The sphere is a quotient of the open complement of its centre by radial projection.
  have : LocallyPathConnectedSpace ({c}ᶜ : Set E) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  have hne (x : ({c}ᶜ : Set E)) : ‖(x : E) - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 x.property)
  let ρ (x : ({c}ᶜ : Set E)) : sphere c r := ⟨c + (r / ‖(x : E) - c‖) • ((x : E) - c), by
    simp [norm_smul, abs_of_pos hr, div_mul_cancel₀ _ (hne x)]⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ (by fun_prop))) _
    exact continuous_const.div (by fun_prop) hne
  let ι (y : sphere c r) : ({c}ᶜ : Set E) := ⟨y, ne_of_mem_sphere y.property hr.ne'⟩
  have hι : Continuous ι := by fun_prop
  have hρι : Function.LeftInverse ρ ι := fun y ↦ Subtype.ext <| by
    have hy : ‖(y : E) - c‖ = r := mem_sphere_iff_norm.1 y.property
    simp [ρ, ι, hy, div_self hr.ne']
  exact hρι.locallyPathConnectedSpace hρ hι
