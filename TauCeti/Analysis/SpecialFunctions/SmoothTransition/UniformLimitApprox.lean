/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Smooth approximation of maps of the plane that converge at both ends

A continuous map `f` of the plane with values in a normed space that converges to `C^n` maps `x₋(t)`
and `x₊(t)` as `s → ∓∞`, uniformly in `t`, is uniformly close to a `C^n` map that is equal to
`x₋(t)` and `x₊(t)` for `|s|` large
(`TauCeti.exists_contDiff_forall_norm_sub_lt_of_tendstoUniformly`). The map is first cut off to its
limits far out (`TauCeti.cutMap`), which moves it by little (`TauCeti.dist_cutMap_lt`). The result
is `C^n` for `|s|` large, and Mathlib's `Continuous.exists_contDiff_approx_and_eqOn` smooths it
without changing it farther out.

This replaces a merely continuous family of coefficients over a strip or a cylinder by a smooth one
with the same limits, without a condition on the derivatives of the family.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth approximation relative to the ends.** A continuous map on the plane that converges to
the `C^n` maps `xm` and `xp` of `t` as `s → -∞` and `s → ∞`, uniformly in `t`, is uniformly close to
a `C^n` map that is equal to `xm t` and `xp t` for `|s|` large. -/
theorem exists_contDiff_forall_norm_sub_lt_of_tendstoUniformly {n : ℕ∞} {f : ℝ × ℝ → E}
    (hf : Continuous f) {xm xp : ℝ → E} (hxm : ContDiff ℝ n xm) (hxp : ContDiff ℝ n xp)
    (hm : TendstoUniformly (fun s t ↦ f (s, t)) xm atBot)
    (hp : TendstoUniformly (fun s t ↦ f (s, t)) xp atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : ℝ × ℝ → E, ContDiff ℝ n κ ∧ (∀ z, ‖κ z - f z‖ < δ) ∧ ∃ R, 0 ≤ R ∧
      (∀ s ≤ -R, ∀ t, κ (s, t) = xm t) ∧ ∀ s, R ≤ s → ∀ t, κ (s, t) = xp t := by
  obtain ⟨S₁, hS₁⟩ := (hm.tendstoUniformlyOn (s := univ)).exists_forall_dist_lt_atBot
    (ε := δ / 4) (by positivity)
  obtain ⟨S₂, hS₂⟩ := (hp.tendstoUniformlyOn (s := univ)).exists_forall_dist_lt_atTop
    (ε := δ / 4) (by positivity)
  set T : ℝ := max 0 (max S₁ S₂)
  have hT0 : 0 ≤ T := le_max_left _ _
  have hT₁ : S₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂ : S₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  set g : ℝ × ℝ → E := cutMap T f xm xp
  have hgf (z : ℝ × ℝ) : dist (g z) (f z) < δ / 2 + δ / 4 := by
    linarith [dist_cutMap_lt (T := T) (fun s t hs ↦ hS₁ s (by linarith) t (mem_univ t))
      (fun s t hs ↦ hS₂ s (by linarith) t (mem_univ t)) z]
  have hgc : Continuous g := (contDiff_cutMap (n := 0) (contDiff_zero.2 hf)
    (contDiff_zero.2 hxm.continuous) (contDiff_zero.2 hxp.continuous) T).continuous
  have hgneg (s : ℝ) (hs : s ≤ -(T + 1)) (t : ℝ) : g (s, t) = xm t := cutMap_of_le_neg hT0 hs t
  have hgpos (s : ℝ) (hs : T + 1 ≤ s) (t : ℝ) : g (s, t) = xp t := cutMap_of_le hT0 hs t
  have hS : IsClosed {z : ℝ × ℝ | T + 2 ≤ |z.1|} := isClosed_le (by fun_prop) (by fun_prop)
  have hU : IsOpen {z : ℝ × ℝ | T + 1 < |z.1|} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨κ, hκ, hκg, hκS, -⟩ := hgc.exists_contDiff_approx_and_eqOn n
    (continuous_const (y := δ / 4)) (fun _ ↦ by positivity) hS
    (hU.mem_nhdsSet.2 fun z (hz : T + 2 ≤ |z.1|) ↦ by simp only [mem_ofPred_eq]; linarith)
    fun z (hz : T + 1 < |z.1|) ↦ ContDiffAt.contDiffWithinAt <| by
      rcases lt_abs.1 hz with hz | hz
      · refine (hxp.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
        exact hgpos w.1 (le_of_lt hw) w.2
      · refine (hxm.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst.neg).mem_nhds hz] with w hw
        have hw : T + 1 < -w.1 := hw
        exact hgneg w.1 (by linarith) w.2
  refine ⟨κ, hκ, fun z ↦ ?_, T + 2, by linarith, fun s hs t ↦ ?_, fun s hs t ↦ ?_⟩
  · rw [← dist_eq_norm]
    linarith [dist_triangle (κ z) (g z) (f z), hκg z, hgf z]
  · rw [hκS (show T + 2 ≤ |s| from le_abs.2 (.inr (by linarith))), hgneg s (by linarith)]
  · rw [hκS (show T + 2 ≤ |s| from le_abs.2 (.inl hs)), hgpos s (by linarith)]

end TauCeti
