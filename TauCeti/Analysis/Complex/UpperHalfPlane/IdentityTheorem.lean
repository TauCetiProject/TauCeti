/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.OpenMapping
/-!
# Identity theorems for vector-valued analytic functions on the upper half plane

Functions into a complex normed space whose canonical extensions are analytic on the
open upper half plane are equal if they agree on a set accumulating at some point τ of that
upper half plane, frequently in 𝓝[≠] τ. Agreement above
a given real height and eventual equality along `UpperHalfPlane.atImInfty`
also determines equality on the entire upper half plane.

A holomorphic function on the open upper half plane is determined by its imaginary part and the
real part of its value at `i` (`TauCeti.UpperHalfPlane.eqOn_of_im_eq_of_re_I_eq`).

The frequent-equality proof adapts Mathlib `UpperHalfPlane.eq_zero_of_frequently`
to equality of functions with values in an arbitrary complex normed space.

The `AnalyticOnNhd` statements require no completeness assumption. For
manifold-holomorphic functions into a complete complex normed space, obtain the analytic
canonical extensions pointwise using `TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex`
from the upper-half-plane manifold module, then apply these identity theorems.
-/
public section
namespace TauCeti.UpperHalfPlane
open Filter Topology

/-- Agreement on a set accumulating at some upper-half-plane point τ, frequently in
`𝓝[≠] τ`, determines analytic functions. -/
theorem eq_of_frequently_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UpperHalfPlane → E} {τ : UpperHalfPlane}
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : ∃ᶠ z in 𝓝[≠] τ, f z = g z) : f = g := by
  have heq : ∃ᶠ z in 𝓝[≠] (τ : ℂ),
      (f ∘ UpperHalfPlane.ofComplex) z = (g ∘ UpperHalfPlane.ofComplex) z := by
    contrapose! hc
    rw [eventually_nhdsWithin_iff, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq,
      eventually_map] at hc
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hc] with z hz
    simpa using hz
  have hconn : IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
    (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected
  have hall := hf.eqOn_of_preconnected_of_frequently_eq hg hconn τ.im_pos heq
  funext z
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hall z.im_pos

/-- Functions with analytic canonical extensions that agree on a neighbourhood of an
upper-half-plane point are equal. -/
theorem eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UpperHalfPlane → E} {τ : UpperHalfPlane}
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : f =ᶠ[𝓝 τ] g) : f = g :=
  eq_of_frequently_eq hf hg (hc.filter_mono nhdsWithin_le_nhds).frequently

/-- Functions with analytic canonical extensions that agree wherever `R < im τ`,
for a fixed real height `R`, are equal. -/
theorem eq_of_forall_im_gt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UpperHalfPlane → E} (R : ℝ)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : ∀ τ : UpperHalfPlane, R < τ.im → f τ = g τ) : f = g := by
  let z₀ : ℂ := ⟨0, max R 0 + 1⟩
  have hz₀ : 0 < z₀.im := by dsimp [z₀]; linarith [le_max_right R 0]
  have hR : R < (⟨z₀, hz₀⟩ : UpperHalfPlane).im := by
    dsimp [z₀]; linarith [le_max_left R 0]
  apply eq_of_eventuallyEq (τ := ⟨z₀, hz₀⟩) hf hg
  filter_upwards [(isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hR]
    with τ hτ
  exact hc τ hτ

/-- Analytic canonical extensions and eventual equality at imaginary infinity determine
whole-domain equality of the original upper-half-plane functions. -/
theorem eq_of_eventuallyEq_atImInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UpperHalfPlane → E}
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : f =ᶠ[UpperHalfPlane.atImInfty] g) : f = g := by
  obtain ⟨R, hR⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  exact eq_of_forall_im_gt_eq R hf hg (fun τ hτ ↦ hR τ hτ.le)

/-- Two holomorphic functions on the open upper half plane with the same imaginary part there and
the same real part at `i` are equal there. -/
theorem eqOn_of_im_eq_of_re_I_eq {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hG : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (F z).im = (G z).im)
    (hre : (F Complex.I).re = (G Complex.I).re) :
    Set.EqOn F G UpperHalfPlane.upperHalfPlaneSet := by
  have hU := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet]
  obtain ⟨c, hc⟩ := ((hF.sub hG).analyticOnNhd hU).eq_const_of_im_eq_const (c₀ := 0)
    (fun z hz ↦ by simp [him z hz]) hU ((convex_halfSpace_im_gt 0).isConnected ⟨_, hI⟩)
  have hc0 : c = 0 := by
    rw [← hc _ hI]
    exact Complex.ext (by simp [hre]) (by simp [him _ hI])
  exact fun z hz ↦ sub_eq_zero.1 ((hc z hz).trans hc0)

end TauCeti.UpperHalfPlane
