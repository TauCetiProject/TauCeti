/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Topology.Circle.Normalize

/-!
# Smoothness of the circle direction

The normalization of a nonzero complex number to the unit circle is smooth.
-/

public section

open Complex Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold

attribute [local instance] finrank_real_complex_fact'

/-- The unit circle direction of a nonzero complex number is smooth at that point. -/
theorem contMDiffAt_circleDirection {z : ℂ} (hz : z ≠ 0) {k : ℕ∞ω} :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) k circleDirection z := by
  let z₀ : puncturedSpace ℂ := ⟨z, mem_puncturedSpace.mpr hz⟩
  apply (contMDiffAt_subtype_iff (x := z₀)).1
  refine (normalizeSphereMap (m := k) (n := 1)).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall fun w ↦ Subtype.ext ?_
  rw [coe_circleDirection_eq_normalize (mem_puncturedSpace.mp w.property),
    coe_normalizeSphereMap_apply]

end TauCeti.Manifold
