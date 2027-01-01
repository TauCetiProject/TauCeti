/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Pulling back seminorms across a linear equivalence

A known locally convex topology can be described by seminorms computed in another model of the
space: it is enough to bound the two families against each other in both directions along a linear
equivalence, and no topology on the other model is needed. This extends `WithSeminorms.congr`, which
compares two families on one space, to families on two spaces. The equivalence may be semilinear.

## Main results

* `WithSeminorms.comp_linearEquiv`: let `p` generate the topology of `E`. If a semilinear
  equivalence `e : E ≃ F` and its inverse are bounded for `p` and `q`, then the pullback of `q`
  along `e` also generates the topology of `E`.
-/

public section

/-- Let the seminorm family `p` generate the topology of `E`. If a semilinear equivalence
`e : E ≃ F` and its inverse are bounded for `p` and `q`, then the pullback of `q` along `e` also
generates the topology of `E`. -/
theorem WithSeminorms.comp_linearEquiv {𝕜 𝕜₂ E F ι ι' : Type*} [NormedField 𝕜] [NormedField 𝕜₂]
    [AddCommGroup E] [AddCommGroup F] [Module 𝕜 E] [Module 𝕜₂ F] [TopologicalSpace E]
    {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₁]
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜₂ F ι'} (hp : WithSeminorms p)
    (e : E ≃ₛₗ[σ₁₂] F) (hforward : Seminorm.IsBounded p q e.toLinearMap)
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
