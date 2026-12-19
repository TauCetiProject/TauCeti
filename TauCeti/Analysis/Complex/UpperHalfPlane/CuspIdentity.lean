/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Tactic.Linarith
/-!
# Analytic functions agreeing above a height are equal on the upper half plane

Functions into a complex normed space whose canonical extensions are analytic on the
open upper half plane are equal if they agree wherever the imaginary part exceeds
a given real height. Eventual equality along `UpperHalfPlane.atImInfty`
also determines equality on the entire upper half plane.
-/
public section
namespace TauCeti
open Filter Topology

/-- If `f` and `g` agree on `{τ | R < τ.im}` and their canonical complex extensions
are analytic on the open upper half plane, then `f = g`. -/
theorem eq_of_forall_im_gt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : UpperHalfPlane → E) (R : ℝ)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : ∀ τ : UpperHalfPlane, R < τ.im → f τ = g τ) : f = g := by
  let z₀ : ℂ := ⟨0, max R 0 + 1⟩
  have hz₀ : 0 < z₀.im := by dsimp [z₀]; linarith [le_max_right R 0]
  have hopen : IsOpen {z : ℂ | max R 0 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hmem : z₀ ∈ {z : ℂ | max R 0 < z.im} := by dsimp [z₀]; linarith
  have heq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z₀] (g ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hzpos : 0 < z.im := lt_of_le_of_lt (le_max_right R 0) hz
    have hzR : R < z.im := lt_of_le_of_lt (le_max_left R 0) hz
    simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hzpos] using
      hc ⟨z, hzpos⟩ hzR
  have hconn : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
    exact (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hz₀ heq
  funext τ
  have h := hall τ.im_pos
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using h


/-- Analytic canonical extensions and eventual equality at imaginary infinity determine
whole-domain equality of the original upper-half-plane functions. -/
theorem eq_of_eventuallyEq_atImInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : UpperHalfPlane → E)
    (hf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hc : f =ᶠ[UpperHalfPlane.atImInfty] g) : f = g := by
  obtain ⟨R, hR⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  exact eq_of_forall_im_gt_eq f g R hf hg (fun τ hτ ↦ hR τ hτ.le)

end TauCeti
