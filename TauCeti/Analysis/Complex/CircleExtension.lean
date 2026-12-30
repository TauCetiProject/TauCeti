/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Taylor.Basic

/-!
# Analytic extension across a circle

A function analytic on an open disc that extends analytically past every point of the bounding
circle is the restriction of a function analytic on a larger concentric disc: by compactness of the
circle the local extensions exist on discs of a common radius, and two of them agree where both are
defined, since the intersection of their discs meets the given disc. Hence the obstructions to
extending an analytic function from a disc to a larger one lie on circles: if no extension to a
disc of intermediate radius has an obstruction on its circle, then the Taylor series of the
function converges on the larger disc.

## Main results

* `TauCeti.exists_analyticOnNhd_ball_of_forall_mem_sphere`: the extension past a circle.
* `TauCeti.exists_analyticOnNhd_ball_of_forall_sphere`: the extension to a given larger disc.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If `f` extends analytically past every point of the circle of radius `R` about `c`, then the
local extensions can be taken on discs of a common radius `ε`. -/
private theorem exists_pos_forall_mem_sphere_exists_eqOn {f : ℂ → E} {c : ℂ} {R : ℝ}
    (h : ∀ ζ ∈ sphere c R, ∃ g, AnalyticAt ℂ g ζ ∧ g =ᶠ[𝓝[ball c R] ζ] f) :
    ∃ ε > 0, ∀ ζ ∈ sphere c R, ∃ g : ℂ → E, AnalyticOnNhd ℂ g (ball ζ ε) ∧
      EqOn g f (ball ζ ε ∩ ball c R) := by
  have hloc (ζ : sphere c R) : ∃ δ > 0, ∃ g, AnalyticOnNhd ℂ g (ball (ζ : ℂ) δ) ∧
      EqOn g f (ball (ζ : ℂ) δ ∩ ball c R) := by
    obtain ⟨g, hg, hgf⟩ := h ζ ζ.property
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff_ball.1
      (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hgf))
    exact ⟨δ, hδ, g, fun z hz ↦ (hδg z hz).1, fun z hz ↦ (hδg z hz.1).2 hz.2⟩
  choose δ hδ G hG hGf using hloc
  obtain ⟨ε, hε, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere c R)
    (c := fun ζ : sphere c R ↦ ball (ζ : ℂ) (δ ζ)) (fun _ ↦ isOpen_ball)
    fun ζ hζ ↦ mem_iUnion.2 ⟨⟨ζ, hζ⟩, mem_ball_self (hδ _)⟩
  refine ⟨ε, hε, fun ζ hζ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov ζ hζ
  exact ⟨G i, (hG i).mono hi, (hGf i).mono (inter_subset_inter_left _ hi)⟩

omit [CompleteSpace E] in
/-- Two analytic extensions of a function on the disc `ball c R` to discs of equal radius `ε` about
points of the closed disc agree where both are defined: their discs, if they meet, meet inside
`ball c R`. -/
private theorem eqOn_inter_ball_of_mem_closedBall {f g₁ g₂ : ℂ → E} {c ζ η : ℂ} {R ε : ℝ}
    (hR : R ≠ 0) (hζ : ζ ∈ closedBall c R) (hη : η ∈ closedBall c R)
    (hg₁ : AnalyticOnNhd ℂ g₁ (ball ζ ε)) (hgf₁ : EqOn g₁ f (ball ζ ε ∩ ball c R))
    (hg₂ : AnalyticOnNhd ℂ g₂ (ball η ε)) (hgf₂ : EqOn g₂ f (ball η ε ∩ ball c R)) :
    EqOn g₁ g₂ (ball ζ ε ∩ ball η ε) := by
  intro z hz
  have hm : midpoint ℝ ζ η ∈ ball ζ ε ∩ ball η ε := by
    have hd : dist ζ η < 2 * ε := by
      linarith [dist_triangle_left ζ η z, mem_ball.1 hz.1, mem_ball.1 hz.2]
    constructor
    · rw [mem_ball, dist_midpoint_left, Real.norm_two]
      linarith
    · rw [mem_ball, dist_midpoint_right, Real.norm_two]
      linarith
  have hmc : midpoint ℝ ζ η ∈ closure (ball c R) := by
    rw [closure_ball c hR]
    exact (convex_closedBall c R).midpoint_mem hζ hη
  obtain ⟨w, hwV, hwR⟩ := mem_closure_iff.1 hmc _ (isOpen_ball.inter isOpen_ball) hm
  refine (hg₁.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg₂.mono inter_subset_right)
    ((convex_ball ζ ε).inter (convex_ball η ε)).isPreconnected hwV ?_ hz
  filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hwV, isOpen_ball.mem_nhds hwR]
    with y hy hyR
  rw [hgf₁ ⟨hy.1, hyR⟩, hgf₂ ⟨hy.2, hyR⟩]

/-- **Extension across a circle.** Let `f` be analytic on the disc `ball c R`, and suppose that at
every point `ζ` of its circle some function analytic at `ζ` agrees with `f` on the part of the
disc near `ζ`. Then `f` extends analytically to a larger concentric disc. -/
theorem exists_analyticOnNhd_ball_of_forall_mem_sphere {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball c R))
    (h : ∀ ζ ∈ sphere c R, ∃ g, AnalyticAt ℂ g ζ ∧ g =ᶠ[𝓝[ball c R] ζ] f) :
    ∃ R' > R, ∃ F, AnalyticOnNhd ℂ F (ball c R') ∧ EqOn F f (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨R + 1, lt_add_one R, 0, analyticOnNhd_const, by simp [ball_eq_empty.2 hR]⟩
  obtain ⟨ε, hε, hex⟩ := exists_pos_forall_mem_sphere_exists_eqOn h
  choose! g hg hgf using hex
  -- a point of the larger disc outside `ball c R` is close to its radial projection
  set p : ℂ → ℂ := fun z ↦ c + (R / ‖z - c‖ : ℝ) • (z - c)
  have hp {z : ℂ} (hz : z ∈ ball c (R + ε)) (hzR : z ∉ ball c R) :
      p z ∈ sphere c R ∧ z ∈ ball (p z) ε := by
    rw [mem_ball_iff_norm] at hz hzR
    have hpos : 0 < ‖z - c‖ := hR.trans_le (not_lt.1 hzR)
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
        Real.norm_of_nonneg hR.le, div_mul_cancel₀ _ hpos.ne']
    · have : z - p z = (1 - R / ‖z - c‖ : ℝ) • (z - c) := by
        simp only [p, sub_smul, one_smul]
        ring
      rw [mem_ball_iff_norm, this, norm_smul, Real.norm_of_nonneg
        (sub_nonneg.2 ((div_le_one hpos).2 (not_lt.1 hzR))), sub_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne']
      linarith
  classical
  refine ⟨R + ε, by linarith, fun z ↦ if z ∈ ball c R then f z else g (p z) z, fun z₀ hz₀ ↦ ?_,
    fun z hz ↦ ite_eq_left hz⟩
  by_cases hz₀R : z₀ ∈ ball c R
  · refine (hf z₀ hz₀R).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz₀R] with z hz using (ite_eq_left hz).symm
  · obtain ⟨hpS, hpz⟩ := hp hz₀ hz₀R
    refine (hg _ hpS z₀ hpz).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hpz, isOpen_ball.mem_nhds hz₀] with z hz hz'
    by_cases hzR : z ∈ ball c R
    · rw [ite_eq_left hzR, hgf _ hpS ⟨hz, hzR⟩]
    · rw [ite_eq_right hzR]
      obtain ⟨hzS, hzp⟩ := hp hz' hzR
      exact eqOn_inter_ball_of_mem_closedBall hR.ne' (sphere_subset_closedBall hpS)
        (sphere_subset_closedBall hzS) (hg _ hpS) (hgf _ hpS) (hg _ hzS) (hgf _ hzS) ⟨hz, hzp⟩

/-- **Extension to a larger disc.** Let `f` be analytic on the disc `ball c r`. Suppose that
for `r ≤ s < R` every analytic extension `g` of `f` to `ball c s` extends analytically past
every point `ζ` of the circle of radius `s`. Then `f` extends analytically to `ball c R`. -/
theorem exists_analyticOnNhd_ball_of_forall_sphere {f : ℂ → E} {c : ℂ} {r R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball c r))
    (h : ∀ s, r ≤ s → s < R → ∀ g : ℂ → E, AnalyticOnNhd ℂ g (ball c s) → EqOn g f (ball c r) →
      ∀ ζ ∈ sphere c s, ∃ k, AnalyticAt ℂ k ζ ∧ k =ᶠ[𝓝[ball c s] ζ] g) :
    ∃ F, AnalyticOnNhd ℂ F (ball c R) ∧ EqOn F f (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, analyticOnNhd_const, by simp [ball_eq_empty.2 hr]⟩
  -- the Taylor series of `f` at `c`, and its sum `S`
  have htaylor {g : ℂ → E} {s : ℝ} (hs : 0 < s) (hg : AnalyticOnNhd ℂ g (ball c s)) :=
    DifferentiableOn.hasFPowerSeriesOnBall_eball (r := ENNReal.ofReal s)
      (by rw [eball_ofReal]; exact hg.differentiableOn) (ENNReal.ofReal_pos.2 hs)
  have hp := htaylor hr hf
  set p := mkPiRingSeries ℂ fun n ↦ (n.factorial : ℂ)⁻¹ • iteratedDeriv n f c
  set S : ℂ → E := fun z ↦ p.sum (z - c)
  have hS : HasFPowerSeriesOnBall S p c p.radius := by
    simpa using (p.hasFPowerSeriesOnBall (hp.r_pos.trans_le hp.r_le)).comp_sub c
  have hSf : EqOn S f (ball c r) := by
    rw [← eball_ofReal]
    exact (hS.mono hp.r_pos hp.r_le).unique hp
  have hSan {s : ℝ} (hs : ENNReal.ofReal s ≤ p.radius) : AnalyticOnNhd ℂ S (ball c s) := by
    rw [← eball_ofReal]
    exact hS.analyticOnNhd.mono (eball_subset_eball hs)
  by_cases hR : ENNReal.ofReal R ≤ p.radius
  · exact ⟨S, hSan hR, hSf⟩
  -- otherwise the series converges on a disc larger than its disc of convergence
  have htop : p.radius ≠ ⊤ := (lt_of_not_ge hR).ne_top
  have hs : ENNReal.ofReal p.radius.toReal = p.radius := ENNReal.ofReal_toReal htop
  have hrs : r ≤ p.radius.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).1 hp.r_le
  have hsR : p.radius.toReal < R := by
    rw [← hs] at hR
    exact lt_of_not_ge fun h' ↦ hR (ENNReal.ofReal_le_ofReal h')
  obtain ⟨R', hR', F, hF, hFS⟩ := exists_analyticOnNhd_ball_of_forall_mem_sphere
    (hSan hs.le) (h _ hrs hsR S (hSan hs.le) hSf)
  have hpF := htaylor ((hr.trans_le hrs).trans hR') hF
  have hFf : F =ᶠ[𝓝 c] f := by
    filter_upwards [ball_mem_nhds c hr] with z hz
    rw [hFS (ball_subset_ball hrs hz), hSf hz]
  have hle := hpF.r_le
  rw [hpF.hasFPowerSeriesAt.eq_formalMultilinearSeries (hp.hasFPowerSeriesAt.congr hFf.symm)]
    at hle
  exact absurd ((ENNReal.ofReal_le_iff_le_toReal htop).1 hle) hR'.not_ge

end TauCeti
