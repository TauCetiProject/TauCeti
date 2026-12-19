/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.Linarith
/-!
# Identity theorems for vector-valued analytic functions on the upper half plane

Functions into a complex normed space whose canonical extensions are analytic on the
open upper half plane are equal if they agree at points accumulating to any point. Agreement above
a given real height and eventual equality along `UpperHalfPlane.atImInfty`
also determines equality on the entire upper half plane.

The chart equivalences generalize Mathlib’s scalar `UpperHalfPlane.mdifferentiableAt_iff`
and `UpperHalfPlane.mdifferentiable_iff` to normed-space targets. Manifold-holomorphic
versions use complete targets to obtain analyticity; the analytic versions retain their
original assumptions without completeness.
-/
public section
namespace UpperHalfPlane
open Filter Topology
open scoped Manifold

/-- Equality at points accumulating to any upper-half-plane point determines analytic functions. -/
theorem eq_of_frequently_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : UpperHalfPlane → E) (τ : UpperHalfPlane)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : ∃ᶠ z in 𝓝[≠] τ, f z = g z) : f = g := by
  have heq : ∃ᶠ z in 𝓝[≠] (τ : ℂ),
      (f ∘ UpperHalfPlane.ofComplex) z = (g ∘ UpperHalfPlane.ofComplex) z := by
    contrapose! hc
    rw [eventually_nhdsWithin_iff, ← isOpenEmbedding_coe.map_nhds_eq, eventually_map] at hc
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hc] with z hz
    simpa using hz
  have hconn : IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
    (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected
  have hall := hf.eqOn_of_preconnected_of_frequently_eq hg hconn τ.im_pos heq
  funext z
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hall z.im_pos

/-- Local equality at any upper-half-plane point determines analytic canonical extensions. -/
theorem eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : UpperHalfPlane → E) (τ : UpperHalfPlane)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : f =ᶠ[𝓝 τ] g) : f = g :=
  eq_of_frequently_eq f g τ hf hg (hc.filter_mono nhdsWithin_le_nhds).frequently

/-- Agreement above any height determines the original upper-half-plane functions. -/
theorem eq_of_forall_im_gt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : UpperHalfPlane → E) (R : ℝ)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : ∀ τ : UpperHalfPlane, R < τ.im → f τ = g τ) : f = g := by
  let z₀ : ℂ := ⟨0, max R 0 + 1⟩
  have hz₀ : 0 < z₀.im := by dsimp [z₀]; linarith [le_max_right R 0]
  have hR : R < (⟨z₀, hz₀⟩ : UpperHalfPlane).im := by
    dsimp [z₀]; linarith [le_max_left R 0]
  apply eq_of_eventuallyEq f g ⟨z₀, hz₀⟩ hf hg
  filter_upwards [(isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hR]
    with τ hτ
  exact hc τ hτ

/-- Analytic canonical extensions and eventual equality at imaginary infinity determine
whole-domain equality of the original upper-half-plane functions. -/
theorem eq_of_eventuallyEq_atImInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : UpperHalfPlane → E)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : f =ᶠ[UpperHalfPlane.atImInfty] g) : f = g := by
  obtain ⟨R, hR⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  exact eq_of_forall_im_gt_eq f g R hf hg (fun τ hτ ↦ hR τ hτ.le)

/-- Vector-valued manifold differentiability is ordinary differentiability in the complex chart. -/
theorem mdifferentiableAt_iff_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : UpperHalfPlane → E} {τ : UpperHalfPlane} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f τ ↔
      DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ) := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · exact (ofComplex_apply τ ▸ hf).comp _ (mdifferentiableAt_ofComplex τ.im_pos)
  · simpa only [Function.comp_def, ofComplex_apply] using hf.comp τ (mdifferentiable_coe τ)

/-- Vector-valued manifold holomorphy is differentiability on the open upper half plane. -/
theorem mdifferentiable_iff_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : UpperHalfPlane → E} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f ↔ DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  ⟨fun h z hz ↦ (mdifferentiableAt_iff_vector.mp (h ⟨z, hz⟩)).differentiableWithinAt,
    fun h ⟨z, hz⟩ ↦ mdifferentiableAt_iff_vector.mpr <| (h z hz).differentiableAt
      <| isOpen_upperHalfPlaneSet.mem_nhds hz⟩

/-- Vector-valued manifold holomorphy gives an analytic canonical extension for complete targets. -/
theorem analyticOnNhd_of_mdifferentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : UpperHalfPlane → E} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) :
    AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (mdifferentiable_iff_vector.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

/-- Frequently equal manifold-holomorphic maps into a complete complex normed space are equal. -/
theorem eq_of_frequently_eq_of_mdifferentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f g : UpperHalfPlane → E) (τ : UpperHalfPlane)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) g)
    (hc : ∃ᶠ z in 𝓝[≠] τ, f z = g z) : f = g :=
  eq_of_frequently_eq f g τ (analyticOnNhd_of_mdifferentiable hf)
    (analyticOnNhd_of_mdifferentiable hg) hc

/-- Local equality determines complete-target manifold-holomorphic maps on the whole plane. -/
theorem eq_of_eventuallyEq_of_mdifferentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f g : UpperHalfPlane → E) (τ : UpperHalfPlane)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) g)
    (hc : f =ᶠ[𝓝 τ] g) : f = g :=
  eq_of_frequently_eq_of_mdifferentiable f g τ hf hg
    (hc.filter_mono nhdsWithin_le_nhds).frequently

/-- Agreement above a height determines complete-target manifold-holomorphic maps. -/
theorem eq_of_forall_im_gt_eq_of_mdifferentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f g : UpperHalfPlane → E) (R : ℝ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) g)
    (hc : ∀ τ : UpperHalfPlane, R < τ.im → f τ = g τ) : f = g :=
  eq_of_forall_im_gt_eq f g R (analyticOnNhd_of_mdifferentiable hf)
    (analyticOnNhd_of_mdifferentiable hg) hc

/-- Equality at imaginary infinity determines complete-target manifold-holomorphic maps. -/
theorem eq_of_eventuallyEq_atImInfty_of_mdifferentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f g : UpperHalfPlane → E)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) g)
    (hc : f =ᶠ[UpperHalfPlane.atImInfty] g) : f = g :=
  eq_of_eventuallyEq_atImInfty f g (analyticOnNhd_of_mdifferentiable hf)
    (analyticOnNhd_of_mdifferentiable hg) hc

end UpperHalfPlane
