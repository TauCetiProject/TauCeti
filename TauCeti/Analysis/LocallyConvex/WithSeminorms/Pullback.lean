/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Pulling back seminorms across a linear equivalence

* `WithSeminorms.comp_linearEquiv`: if both directions of a linear equivalence are bounded for
  two seminorm families, the pullback of the target family generates the source topology.
-/

public section

/-- The pullback of the target seminorm family generates the topology of the source when a linear
equivalence and its inverse are bounded for the respective seminorm families. -/
theorem WithSeminorms.comp_linearEquiv {𝕜 E F ι ι' : Type*} [NormedField 𝕜]
    [AddCommGroup E] [AddCommGroup F] [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E]
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F ι'} (hp : WithSeminorms p)
    (e : E ≃ₗ[𝕜] F) (hforward : Seminorm.IsBounded p q e.toLinearMap)
    (hback : Seminorm.IsBounded q p e.symm.toLinearMap) : WithSeminorms (q.comp e.toLinearMap) := by
  refine hp.congr ?_ ?_
  · intro j
    obtain ⟨s, C, hC⟩ := hforward j
    refine ⟨s, C, fun x ↦ ?_⟩
    simpa only [SeminormFamily.comp_apply, Seminorm.comp_apply, LinearMap.id_apply] using hC x
  · intro j
    obtain ⟨s, C, hC⟩ := hback j
    refine ⟨s, C, fun x ↦ ?_⟩
    rw [← SeminormFamily.finset_sup_comp]
    simpa only [Seminorm.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, _root_.smul_apply] using hC (e x)
