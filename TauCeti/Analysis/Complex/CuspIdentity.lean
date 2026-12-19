/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Linarith
/-!
# Full cusp sums determine the same analytic functions on the upper half plane

The actual functions must have analytic complex extensions on the open upper half plane.
Only complete convergent sums on a common cusp strip are used; no finite cutoff is asserted.
Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
namespace TauCeti
open Filter Topology

/-- Extend an actual upper-half-plane function by zero outside its domain. -/
noncomputable def upperHalfPlaneExtension (f : UpperHalfPlane → ℂ) (z : ℂ) : ℂ :=
  if h : 0 < z.im then f ⟨z, h⟩ else 0

/-- Complete common cusp values determine the same analytic functions on the whole domain. -/
theorem upperHalfPlane_eq_of_cusp_eq (f g : UpperHalfPlane → ℂ) (R : ℝ)
    (hf : AnalyticOnNhd ℂ (upperHalfPlaneExtension f) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (upperHalfPlaneExtension g) UpperHalfPlane.upperHalfPlaneSet)
    (hc : ∀ τ : UpperHalfPlane, R < τ.im → f τ = g τ) : f = g := by
  let z₀ : ℂ := ⟨0, max R 0 + 1⟩
  have hz₀ : 0 < z₀.im := by dsimp [z₀]; linarith [le_max_right R 0]
  have hopen : IsOpen {z : ℂ | max R 0 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hmem : z₀ ∈ {z : ℂ | max R 0 < z.im} := by dsimp [z₀]; linarith
  have heq : upperHalfPlaneExtension f =ᶠ[𝓝 z₀] upperHalfPlaneExtension g := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hzpos : 0 < z.im := lt_of_le_of_lt (le_max_right R 0) hz
    have hzR : R < z.im := lt_of_le_of_lt (le_max_left R 0) hz
    simpa only [upperHalfPlaneExtension, dite_eq_left hzpos] using hc ⟨z, hzpos⟩ hzR
  have hconn : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
    exact ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hz₀ heq
  funext τ
  have h := hall τ.im_pos
  have ht : 0 < (τ : ℂ).im := τ.im_pos
  simpa only [upperHalfPlaneExtension, dite_eq_left ht] using h

/-- Equality of every coefficient and full common cusp sums gives whole-domain function equality. -/
theorem upperHalfPlane_eq_of_complete_cusp_sums {ι : Type*}
    (f g : UpperHalfPlane → ℂ) (a b : ι → ℂ) (wave : ι → UpperHalfPlane → ℂ) (R : ℝ)
    (hf : AnalyticOnNhd ℂ (upperHalfPlaneExtension f) UpperHalfPlane.upperHalfPlaneSet)
    (hg : AnalyticOnNhd ℂ (upperHalfPlaneExtension g) UpperHalfPlane.upperHalfPlaneSet)
    (ha : ∀ τ : UpperHalfPlane, R < τ.im → HasSum (fun i ↦ a i * wave i τ) (f τ))
    (hb : ∀ τ : UpperHalfPlane, R < τ.im → HasSum (fun i ↦ b i * wave i τ) (g τ))
    (hab : a = b) : f = g := by
  apply upperHalfPlane_eq_of_cusp_eq f g R hf hg
  intro τ hτ
  subst b
  exact (ha τ hτ).unique (hb τ hτ)

end TauCeti
