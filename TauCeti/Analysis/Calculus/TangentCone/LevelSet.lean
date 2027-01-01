/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Topology.MetricSpace.LyusternikGraves

/-!
# Tangent cones of regular level sets

By Lyusternik's theorem, a map between Banach spaces with surjective strict derivative at a base
point has a regular level set whose tangent cone at that point is the kernel of the derivative. In
particular, the cone is already a linear subspace, so its span gives the same tangent space.
Moreover, every vector of the kernel is the velocity of a curve through the base point inside the
level set.

This needs only strict differentiability at the base point, over any nontrivially normed field,
with no complementation hypothesis on the kernel. Metric regularity from the Lyusternik–Graves
theorem (`TauCeti.metricallyRegularAt_of_hasStrictFDerivAt`) projects linear displacements along
kernel directions back onto the level set with error `o(t)`.

## Main results

* `HasStrictFDerivAt.exists_hasDerivAt_eventually_mem_preimage_singleton`: every vector of the
  kernel is the velocity at `0` of a curve through the base point which stays in the fiber near
  `0`.
* `HasStrictFDerivAt.exists_hasDerivAt_eventually_mem_preimage_singleton_of_ne_zero`: the same for a
  scalar function with nonzero derivative over a complete field, on a normed space which need not
  be complete.
* `HasStrictFDerivAt.tangentConeAt_preimage_singleton`: the tangent cone of a regular fiber is
  the derivative's kernel.
* `HasStrictFDerivAt.span_tangentConeAt_preimage_singleton`: the corresponding tangent-space
  calculation in terms of the span of the tangent cone.
* `HasStrictFDerivAt.tangentConeAt_preimage_singleton_of_gradient_ne_zero`: on a Hilbert space, the
  tangent cone of a level set of a scalar function at a point where it is strictly differentiable
  with `∇g ≠ 0` is the hyperplane orthogonal to `∇g`.

## References

* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, Theorem 5D.2, p. 276.
* A. D. Ioffe and V. M. Tihomirov, *Theory of Extremal Problems*, North-Holland, 1979.
-/

public section

open Filter Set Topology
open scoped Gradient NNReal

namespace HasStrictFDerivAt

section Banach

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {g : E → F} {g' : E →L[𝕜] F} {y : E}

/-- Every vector `v` in the kernel of a surjective strict derivative between Banach spaces is the
velocity at `0` of a curve through the base point which stays in the level set near `0`. -/
theorem exists_hasDerivAt_eventually_mem_preimage_singleton (hg : HasStrictFDerivAt g g' y)
    (hg' : g'.range = ⊤) {v : E} (hv : v ∈ g'.ker) :
    ∃ c : 𝕜 → E, c 0 = y ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ g ⁻¹' {g y} := by
  let g'inv := g'.nonlinearRightInverseOfSurjective hg'
  let κ : ℝ≥0 := g'inv.nnNorm + 1
  have hreg := TauCeti.metricallyRegularAt_of_hasStrictFDerivAt hg g'inv (lt_add_one g'inv.nnNorm)
  -- Metric regularity of `g` at `y` gives a linear distance bound to the fiber near `y`.
  obtain ⟨b, hb, hdist⟩ := hreg.exists_dist_lt (k := (κ : ℝ) + 1) (lt_add_one _)
  have hproj : ∀ u ∈ Metric.ball y b,
      ∃ u', g u' = g y ∧ ‖u' - u‖ ≤ 2 * ((κ : ℝ) + 1) * ‖g u - g y‖ := by
    intro u hu
    by_cases hgu : g u = g y
    · exact ⟨u, hgu, by simp [hgu]⟩
    · have hpos : 0 < ‖g u - g y‖ := norm_pos_iff.2 (sub_ne_zero.2 hgu)
      obtain ⟨u', hu', hlt⟩ := hdist u hu (g y) (Metric.mem_ball_self hb) (2 * ‖g u - g y‖)
        (by positivity) ⟨g u, Set.mem_singleton _, by rw [dist_eq_norm, norm_sub_rev]; linarith⟩
      exact ⟨u', (Set.mem_singleton_iff.1 hu').symm, by
        rw [dist_eq_norm, norm_sub_rev] at hlt; linarith⟩
  choose! φ hφ using hproj
  have ht : Tendsto (fun t : 𝕜 ↦ y + t • v) (𝓝 0) (𝓝 y) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y (by simp)
  have hball : ∀ᶠ t : 𝕜 in 𝓝 0, y + t • v ∈ Metric.ball y b :=
    ht.eventually (Metric.ball_mem_nhds y hb)
  have hφy : φ y = y := by
    have h0 := (hφ y (Metric.mem_ball_self hb)).2
    simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  refine ⟨fun t ↦ φ (y + t • v), by simp [hφy], ?_,
    hball.mono fun t ht ↦ Set.mem_preimage.2 (Set.mem_singleton_iff.2 (hφ _ ht).1)⟩
  -- Along `t ↦ y + t • v`, the residual `g (y + t • v) - g y` is `o(t)` since `g' v = 0`,
  -- so the correction `φ (y + t • v) - (y + t • v)` is also `o(t)`.
  have hres : (fun t : 𝕜 ↦ g (y + t • v) - g y) =o[𝓝 0] (fun t : 𝕜 ↦ t) := by
    have hgv : g' v = 0 := by simpa using LinearMap.mem_ker.1 hv
    simpa [hgv] using hasLineDerivAt_iff_isLittleO_nhds_zero.1 (hg.hasFDerivAt.hasLineDerivAt v)
  have hbound : (fun t : 𝕜 ↦ φ (y + t • v) - (y + t • v)) =O[𝓝 0]
      (fun t : 𝕜 ↦ g (y + t • v) - g y) :=
    Asymptotics.IsBigO.of_bound (2 * ((κ : ℝ) + 1)) (hball.mono fun t ht ↦ (hφ _ ht).2)
  rw [hasDerivAt_iff_isLittleO]
  simpa [hφy, sub_sub] using hbound.trans_isLittleO hres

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
    (LinearMap.mem_ker.2 (by simp [hp, hv]))
  have hpδ : HasDerivAt (fun t ↦ p (δ t)) v 0 :=
    (p.hasFDerivAt.comp_hasDerivAt (0 : 𝕜) hδ).congr_deriv (by simp [hp])
  refine ⟨fun t ↦ y + p (δ t), by simp only [hδ0, hp0], hpδ.const_add y, ?_⟩
  simpa only [mem_preimage, hp0] using hmem

/-- **Lyusternik's theorem.** The tangent cone of a regular level set of a map between Banach
spaces with surjective strict derivative is the kernel of the derivative. -/
theorem tangentConeAt_preimage_singleton (hg : HasStrictFDerivAt g g' y) (hg' : g'.range = ⊤) :
    tangentConeAt 𝕜 (g ⁻¹' {g y}) y = (g'.ker : Set E) := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have hv' := tangentConeAt_mono (image_preimage_subset g {g y})
      (hg.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv)
    simpa using tangentConeAt_subset_zero (by rw [accPt_iff_frequently]; simp) hv'
  · obtain ⟨c, hc0, hc, hcm⟩ := hg.exists_hasDerivAt_eventually_mem_preimage_singleton hg' hv
    simpa [hc0] using hc.mem_tangentConeAt hcm

/-- The tangent space of a regular level set, expressed as the span of its tangent cone, is the
kernel of its surjective strict derivative. -/
theorem span_tangentConeAt_preimage_singleton (hg : HasStrictFDerivAt g g' y)
    (hg' : g'.range = ⊤) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (g ⁻¹' {g y}) y) = g'.ker := by
  rw [hg.tangentConeAt_preimage_singleton hg', Submodule.span_eq]

end Banach

/-- The tangent cone of a level set of a scalar function `g` on a Hilbert space, at a point `z`
where `g` is strictly differentiable with `∇g(z) ≠ 0`, is the hyperplane orthogonal to `∇g(z)`. -/
theorem tangentConeAt_preimage_singleton_of_gradient_ne_zero {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {g : H → 𝕜}
    {g' : H →L[𝕜] 𝕜} {z : H} (hg : HasStrictFDerivAt g g' z) (h0 : ∇ g z ≠ 0) :
    tangentConeAt 𝕜 (g ⁻¹' {g z}) z = ((𝕜 ∙ ∇ g z)ᗮ : Submodule 𝕜 H) := by
  have hne : g' ≠ 0 := fun h ↦ h0 (by simp [gradient, hg.hasFDerivAt.fderiv, h])
  rw [hg.tangentConeAt_preimage_singleton
    (Module.Dual.range_eq_top_of_ne_zero (ContinuousLinearMap.coe_injective.ne hne))]
  ext v
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right, hg.hasFDerivAt.fderiv]

end HasStrictFDerivAt
