/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Tangent cones of regular level sets

A map between Banach spaces with surjective strict derivative and complemented kernel has a
regular level set whose tangent cone at the base point is exactly that kernel. In particular,
the cone is already a linear subspace, so its span gives the same tangent space. Moreover,
every vector of the kernel is the velocity of a curve through the base point inside the level set.

This needs only strict differentiability at the base point, over any nontrivially normed field.
It supplies the regular-level tangent-space calculation used in transverse intersections.
Mathlib's `HasStrictFDerivAt.to_implicitFunctionOfComplemented` provides the local parametrization
of the level set, with derivative equal to the kernel inclusion.

## Main results

* `HasStrictFDerivAt.exists_hasDerivAt_eventually_mem_preimage_singleton`: every vector of the
  kernel is the velocity at `0` of a curve through the base point which stays in the fiber near
  `0`.
* `HasStrictFDerivAt.exists_hasDerivAt_eventually_mem_preimage_singleton_of_ne_zero`: the same for a
  scalar function with nonzero derivative, on a normed space which need not be complete.
* `HasStrictFDerivAt.tangentConeAt_preimage_singleton`: the tangent cone of a regular fiber is
  the derivative's kernel.
* `HasStrictFDerivAt.span_tangentConeAt_preimage_singleton`: the corresponding tangent-space
  calculation in terms of the span of the tangent cone.
* `HasStrictFDerivAt.tangentConeAt_preimage_singleton_of_gradient_ne_zero`: on a Hilbert space, the
  tangent cone of a level set of a scalar function at a point with `∇g ≠ 0` is the hyperplane
  orthogonal to `∇g`.
-/

public section

open Filter Set Topology
open scoped Gradient

namespace HasStrictFDerivAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {g : E → F} {g' : E →L[𝕜] F} {y : E}

/-- Every vector `v` of the kernel of a surjective strict derivative with complemented kernel is
the velocity at `0` of a curve through the base point which stays in the level set near `0`. -/
theorem exists_hasDerivAt_eventually_mem_preimage_singleton (hg : HasStrictFDerivAt g g' y)
    (hg' : g'.range = ⊤) (hker : g'.ker.ClosedComplemented) {v : E} (hv : v ∈ g'.ker) :
    ∃ c : 𝕜 → E, c 0 = y ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ g ⁻¹' {g y} := by
  -- The curve `t ↦ φ (t • v)` for the implicit function `φ` parametrizing the fiber.
  let φ := hg.implicitFunctionOfComplemented g g' hg' hker (g y)
  refine ⟨fun t ↦ φ (t • ⟨v, hv⟩), ?_, ?_, ?_⟩
  · simp only [φ, zero_smul, implicitFunctionOfComplemented_apply_image]
  · have := HasFDerivAt.comp_hasDerivAt_of_eq 0
      (hg.to_implicitFunctionOfComplemented hg' hker).hasFDerivAt
      ((hasDerivAt_id (0 : 𝕜)).smul_const (⟨v, hv⟩ : g'.ker)) (zero_smul 𝕜 _).symm
    exact this.congr_deriv (by simp)
  · have ht : Tendsto (fun t : 𝕜 ↦ (g y, t • (⟨v, hv⟩ : g'.ker))) (𝓝 0) (𝓝 (g y, 0)) :=
      tendsto_const_nhds.prodMk_nhds
        ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul 𝕜 _))
    exact ht.eventually (hg.map_implicitFunctionOfComplemented_eq hg' hker)

omit [CompleteSpace E] in
/-- Every vector `v` of the kernel of a nonzero strict derivative of a scalar function `f` is the
velocity at `0` of a curve through the base point which stays in the level set near `0`. The space
need not be complete: the curve lies in the plane spanned by `v` and a transverse vector. -/
theorem exists_hasDerivAt_eventually_mem_preimage_singleton_of_ne_zero [CompleteSpace 𝕜]
    {f : E → 𝕜} {f' : E →L[𝕜] 𝕜} (hf : HasStrictFDerivAt f f' y) (h₀ : f' ≠ 0) {v : E}
    (hv : f' v = 0) :
    ∃ c : 𝕜 → E, c 0 = y ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ f ⁻¹' {f y} := by
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero h₀
  -- Restrict `f` to the plane through `y` spanned by `v` and a transverse vector `u`.
  let p : 𝕜 × 𝕜 →L[𝕜] E :=
    (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).smulRight v + (ContinuousLinearMap.snd 𝕜 𝕜 𝕜).smulRight u
  have hp (q : 𝕜 × 𝕜) : p q = q.1 • v + q.2 • u := rfl
  have hp0 : y + p 0 = y := by rw [map_zero, add_zero]
  have hfp : HasStrictFDerivAt (fun q ↦ f (y + p q)) (f'.comp p) 0 := by
    rw [← hp0] at hf
    exact hf.comp (0 : 𝕜 × 𝕜) (p.hasStrictFDerivAt.const_add y)
  have hne : f'.comp p ≠ 0 := fun h ↦ hu (by simpa [hp] using DFunLike.congr_fun h (0, 1))
  obtain ⟨δ, hδ0, hδ, hmem⟩ := hfp.exists_hasDerivAt_eventually_mem_preimage_singleton
    (v := (1, 0)) (Module.Dual.range_eq_top_of_ne_zero (ContinuousLinearMap.coe_injective.ne hne))
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _)
    (LinearMap.mem_ker.2 (by simp [hp, hv]))
  have hpδ : HasDerivAt (fun t ↦ p (δ t)) v 0 :=
    (p.hasFDerivAt.comp_hasDerivAt (0 : 𝕜) hδ).congr_deriv (by simp [hp])
  refine ⟨fun t ↦ y + p (δ t), by simp only [hδ0, hp0], hpδ.const_add y, ?_⟩
  simpa only [mem_preimage, hp0] using hmem

/-- The tangent cone of a regular level set is the kernel of its surjective strict derivative,
provided that the kernel is complemented. -/
theorem tangentConeAt_preimage_singleton (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤)
    (hker : g'.ker.ClosedComplemented) :
    tangentConeAt 𝕜 (g ⁻¹' {g y}) y = (g'.ker : Set E) := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have hv' := tangentConeAt_mono (image_preimage_subset g {g y})
      (hg.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv)
    exact tangentConeAt_subset_zero (by rw [accPt_iff_frequently]; simp) hv'
  · obtain ⟨c, hc0, hc, hcm⟩ := hg.exists_hasDerivAt_eventually_mem_preimage_singleton hg' hker hv
    simpa [hc0] using hc.mem_tangentConeAt hcm

/-- The tangent space of a regular level set, expressed as the span of its tangent cone, is the
kernel of its surjective strict derivative, provided that the kernel is complemented. -/
theorem span_tangentConeAt_preimage_singleton (hg : HasStrictFDerivAt g g' y)
    (hg' : g'.range = ⊤) (hker : g'.ker.ClosedComplemented) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (g ⁻¹' {g y}) y) = g'.ker := by
  rw [hg.tangentConeAt_preimage_singleton hg' hker, Submodule.span_eq]

/-- The tangent cone of a level set of a scalar function `g` on a Hilbert space, at a point `z`
where `g` is strictly differentiable with `∇g(z) ≠ 0`, is the hyperplane orthogonal to `∇g(z)`. -/
theorem tangentConeAt_preimage_singleton_of_gradient_ne_zero {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {g : H → 𝕜}
    {g' : H →L[𝕜] 𝕜} {z : H} (hg : HasStrictFDerivAt g g' z) (h0 : ∇ g z ≠ 0) :
    tangentConeAt 𝕜 (g ⁻¹' {g z}) z = ((𝕜 ∙ ∇ g z)ᗮ : Submodule 𝕜 H) := by
  have hne : g' ≠ 0 := by
    rintro rfl
    exact h0 (by rw [gradient, hg.hasFDerivAt.fderiv, map_zero])
  rw [hg.tangentConeAt_preimage_singleton
    (Module.Dual.range_eq_top_of_ne_zero (ContinuousLinearMap.coe_injective.ne hne))
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _)]
  ext v
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right, hg.hasFDerivAt.fderiv]

end HasStrictFDerivAt
