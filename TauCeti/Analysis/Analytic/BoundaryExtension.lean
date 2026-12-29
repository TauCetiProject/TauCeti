/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.ShrinkingLemma
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Taylor.Basic

/-!
# Analytic extension across the boundary, and singular points on the circle of convergence

Let `f` be analytic at the points of a set `U`, and suppose that near every other point `ζ` of the
closure of `U` there is a function, analytic at `ζ`, that has the same germs as `f` at the points
of `U` close to `ζ`. Then these local extensions fit together: one function is analytic at every
point of the closure of `U` and has the germs of `f` at the points of `U`.

For a power series with sum `f` on a disc of finite radius `R`, it follows that if `f` extends
analytically across every point of the circle of radius `R`, then the radius of convergence exceeds
`R`. In other words, a power series with a finite and positive radius of convergence has a singular
point on its circle of convergence.

## Main results

* `AnalyticOnNhd.exists_analyticOnNhd_closure`: the common extension to the closure.
* `HasFPowerSeriesOnBall.lt_radius_of_forall_sphere`: the statement about power series.

## References

* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford University Press, 1939.
-/

public section

open Filter Metric Set

open scoped Topology ENNReal NNReal

/-- **Local analytic extensions to the closure fit together.** Let `f` be analytic at the points of
`U`. If for every other point `ζ` of the closure of `U` some function analytic at `ζ` agrees with
`f` near every point of `U` close to `ζ`, then there is a function analytic at all points of the
closure of `U` that agrees with `f` near every point of `U`. -/
theorem AnalyticOnNhd.exists_analyticOnNhd_closure {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {U : Set E} (hf : AnalyticOnNhd 𝕜 f U)
    (h : ∀ ζ ∈ closure U \ U, ∃ g, AnalyticAt 𝕜 g ζ ∧ ∀ᶠ z in 𝓝[U] ζ, g =ᶠ[𝓝 z] f) :
    ∃ g : E → F, AnalyticOnNhd 𝕜 g (closure U) ∧ ∀ z ∈ U, g =ᶠ[𝓝 z] f := by
  classical
  -- an analytic function is analytic near the point once its values lie in a complete space
  let L : F →L[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hloc (ζ : closure U) : ∃ (g : E → F) (V : Set E), IsOpen V ∧ (ζ : E) ∈ V ∧
      AnalyticAt 𝕜 g ζ ∧ AnalyticOnNhd 𝕜 (L ∘ g) V ∧ ∀ z ∈ V ∩ U, g =ᶠ[𝓝 z] f := by
    obtain ⟨g, hg, hgf⟩ : ∃ g : E → F, AnalyticAt 𝕜 g ζ ∧ ∀ᶠ z in 𝓝[U] (ζ : E), g =ᶠ[𝓝 z] f := by
      by_cases hζ : (ζ : E) ∈ U
      · exact ⟨f, hf ζ hζ, .of_forall fun _ ↦ .rfl⟩
      · exact h ζ ⟨ζ.property, hζ⟩
    obtain ⟨V, hV, hVo, hζV⟩ := _root_.eventually_nhds_iff.1
      (((L.analyticAt _).comp hg).eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hgf))
    exact ⟨g, V, hVo, hζV, hg, fun z hz ↦ (hV z hz).1, fun z hz ↦ (hV z hz.1).2 hz.2⟩
  choose g V hVo hζV hg hgL hgf using hloc
  -- the local extensions have the same germ at each point of the closure in their domains
  have hagree (ζ z : closure U) (hz : (z : E) ∈ V ζ) : g ζ =ᶠ[𝓝 (z : E)] g z := by
    have hev : ∃ᶠ w in 𝓝 (z : E), L ∘ g ζ =ᶠ[𝓝 w] L ∘ g z := by
      refine ((mem_closure_iff_frequently.1 z.property).and_eventually
        ((hVo ζ).eventually_mem hz |>.and ((hVo z).eventually_mem (hζV z)))).mono fun w hw ↦ ?_
      exact ((hgf ζ w ⟨hw.2.1, hw.1⟩).trans (hgf z w ⟨hw.2.2, hw.1⟩).symm).fun_comp L
    exact ((hgL ζ z hz).eventuallyEq_of_frequently_eventuallyEq (hgL z z (hζV z)) hev).mono
      fun w hw ↦ UniformSpace.Completion.coe_injective F hw
  -- a locally finite open cover of the closure of `U` by sets whose closures lie in the domains
  obtain ⟨v, hvo, hv, hvfin, hvV⟩ := precise_refinement_set isClosed_closure V hVo
    fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hζV _⟩
  obtain ⟨c, hc, hco, hcv⟩ := exists_subset_iUnion_closure_subset isClosed_closure hvo
    (fun z _ ↦ hvfin.point_finite z) hv
  let G : E → F := fun z ↦ if hz : ∃ ζ, z ∈ c ζ then g hz.choose z else 0
  have hG (z : closure U) : G =ᶠ[𝓝 (z : E)] g z := by
    have hfin : {ζ | (z : E) ∈ closure (c ζ)}.Finite :=
      (hvfin.point_finite z).subset fun ζ hζ ↦ hcv ζ hζ
    filter_upwards [(isOpen_iUnion hco).mem_nhds (hc z.property),
      (hvfin.subset hcv).iInter_compl_mem_nhds (fun _ ↦ isClosed_closure) (z : E),
      hfin.eventually_all.2 fun ζ hζ ↦ hagree ζ z (hvV ζ (hcv ζ hζ))] with w hw hwc hwg
    have hex : ∃ ζ, w ∈ c ζ := mem_iUnion.1 hw
    simp only [G, dite_eq_left hex]
    refine hwg _ (by_contra fun hz ↦ ?_)
    exact mem_iInter₂.1 hwc _ hz (subset_closure hex.choose_spec)
  exact ⟨G, fun z hz ↦ (hg ⟨z, hz⟩).congr (hG ⟨z, hz⟩).symm, fun z hz ↦
    (hG ⟨z, subset_closure hz⟩).trans (hgf ⟨z, subset_closure hz⟩ z ⟨hζV _, hz⟩)⟩

/-- **A singular point on the circle of convergence.** Let `f` be the sum of the power series `p` on
the disc of finite radius `R` about `c`. If `f` extends analytically across every point of the
circle of radius `R`, then the radius of convergence of `p` is larger than `R`. -/
theorem HasFPowerSeriesOnBall.lt_radius_of_forall_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} {c : ℂ} {R : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f p c R)
    (h : ∀ ζ ∈ sphere c (R : ℝ), ∃ g, AnalyticAt ℂ g ζ ∧ g =ᶠ[𝓝[ball c R] ζ] f) :
    (R : ℝ≥0∞) < p.radius := by
  have hR : (0 : ℝ) < R := by exact_mod_cast hf.r_pos
  -- pass to the completion of `E`, which changes neither the hypotheses nor the radius
  let L : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  let q := L.toContinuousLinearMap.compFormalMultilinearSeries p
  have hLf : HasFPowerSeriesOnBall (L ∘ f) q c R :=
    L.toContinuousLinearMap.comp_hasFPowerSeriesOnBall hf
  have hrad : q.radius ≤ p.radius := FormalMultilinearSeries.radius_le_of_le fun n ↦
    (L.norm_compContinuousMultilinearMap (p n)).ge
  have hfa : AnalyticOnNhd ℂ (L ∘ f) (ball c R) := by simpa using hLf.analyticOnNhd
  obtain ⟨g, hg, hgf⟩ := hfa.exists_analyticOnNhd_closure fun ζ hζ ↦ by
    rw [closure_ball c hR.ne', closedBall_sdiff_ball] at hζ
    obtain ⟨g, hg, hgf⟩ := h ζ hζ
    refine ⟨L ∘ g, (L.toContinuousLinearMap.analyticAt _).comp hg, ?_⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 hgf, self_mem_nhdsWithin] with z hz hzR
    rw [isOpen_ball.nhdsWithin_eq hzR] at hz
    exact Filter.EventuallyEq.fun_comp hz L
  rw [closure_ball c hR.ne'] at hg
  obtain ⟨δ, hδ, hδg⟩ := (isCompact_closedBall c (R : ℝ)).exists_thickening_subset_open
    (isOpen_analyticAt ℂ g) hg
  rw [thickening_closedBall hδ hR.le] at hδg
  have hball := (hLf.hasFPowerSeriesAt.congr
      (hgf c (mem_ball_self hR)).symm).hasFPowerSeriesOnBall_of_differentiableOn
    (r := ENNReal.ofReal (δ + R)) (by simpa using AnalyticOnNhd.differentiableOn hδg)
    (by positivity)
  refine lt_of_lt_of_le ?_ (hball.r_le.trans hrad)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith
