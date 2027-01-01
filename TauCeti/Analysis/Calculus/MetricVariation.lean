/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Archon Horizon (claude+codex), Axel Delaval,
  Chunlei Liu, Jinxuan Chen, Wanxu Yang, Zekun Sheng, Yuxuan Liao, Jie Xu
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.Lebesgue.Variation
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Metric variation of a continuously differentiable curve

For a continuously differentiable curve in a real normed space, its
metric total variation equals the integral of the norm of its derivative.

The metric derivative identity for absolutely continuous curves, together with identification
of the derivative at interior points, gives the equality.

The upper bound needs less. On any interval, the variation of a continuous path that is
differentiable at the interior points is at most the integral of the norm of its derivative, which
may be discontinuous or unbounded. For example, `√t` on `[0, 1]` has no finite derivative at `0`.

On a `C¹` piece `[c, d]` of a set `s`, the cumulative variation `variationOnFromTo γ s a`, from a
basepoint `a ∈ s`, of a curve of locally bounded variation on `s` is therefore its value at `c`
plus the integral of the speed. It has the speed as derivative at every point `t` with `s ∈ 𝓝 t`
at which the curve is `C¹`. On an interval
`[c, d] ⊆ s` inside which the derivative vanishes nowhere, the cumulative variation is strictly
increasing, for where it is flat the curve is constant.

## Main results

* `TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin`: metric variation
  equals the integral of the derivative norm.
* `Set.OrdConnected.eVariationOn_le_lintegral_enorm_of_hasDerivAt_interior`: on an order-connected
  set the variation of a continuous path that is differentiable at the interior points is at most
  the integral of the derivative norm.
* `LocallyBoundedVariationOn.variationOnFromTo_eq_add_integral`: on a `C¹` piece, cumulative
  variation from a basepoint `a ∈ s` grows by the integral of the speed.
* `LocallyBoundedVariationOn.hasDerivAt_variationOnFromTo`: at a point `t` with `s ∈ 𝓝 t` at
  which the curve is `C¹`, cumulative variation from a basepoint `a ∈ s` has the speed as
  derivative.
* `LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_deriv_ne_zero`: on an interval
  inside which the derivative vanishes nowhere, cumulative variation from a basepoint `a ∈ s` is
  strictly increasing.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 7, Section 2.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The metric total variation of a `C¹` curve in a real normed space equals the integral
of the norm of its derivative. Completeness of the target is not needed. -/
theorem eVariationOn_eq_lintegral_enorm_derivWithin {f : ℝ → F} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    eVariationOn f (Icc a b) = ∫⁻ t in Icc a b, ‖derivWithin f (Icc a b) t‖ₑ := by
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty hab]
    simp
  have hf' : ContDiffOn ℝ 1 f (uIcc a b) := by
    simpa only [uIcc_of_le hab] using hf
  have hAC := hf'.absolutelyContinuousOnInterval
  rw [← uIcc_of_le hab, hAC.eVariationOn_eq_lintegral_metricDerivative,
    uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc, uIcc_of_le hab]
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have hd : DifferentiableAt ℝ f t :=
    (hf t (Ioo_subset_Icc_self ht)).contDiffAt (Icc_mem_nhds ht.1 ht.2)
      |>.differentiableAt one_ne_zero
  rw [hd.hasDerivAt.metricDerivative_eq,
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- On an order-connected set `s`, that is, on any interval, the variation of a path that is
continuous on `s` and has derivative `g` at the interior points of `s` is at most the integral of
`‖g‖` over `s`, which may be infinite. Neither continuity of `g` nor completeness of the target is
needed. -/
theorem _root_.Set.OrdConnected.eVariationOn_le_lintegral_enorm_of_hasDerivAt_interior
    {f g : ℝ → F} {s : Set ℝ} (hs : s.OrdConnected) (hf : ContinuousOn f s)
    (hf' : ∀ t ∈ interior s, HasDerivAt f (g t) t) : eVariationOn f s ≤ ∫⁻ t in s, ‖g t‖ₑ := by
  -- It suffices to bound the increments of `f` on compact subintervals.
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun ⟨c, d⟩ ⟨hc, hd, _⟩ ↦ (eVariationOn.mono f inter_subset_right).trans <|
    (eVariationOn.le_lintegral_of_edist_le_lintegral fun x y hx hxy hy ↦ ?_).trans <|
      lintegral_mono_set (Ioc_subset_Icc_self.trans (hs.out hc hd))
  have hsub : Icc x y ⊆ s := (Icc_subset_Icc hx hy).trans (hs.out hc hd)
  rcases eq_or_ne (∫⁻ t in Ioc x y, ‖g t‖ₑ) ∞ with htop | hfin
  · exact htop ▸ le_top
  -- In the completion, into which `j` embeds `F`, the increment is the integral of the derivative.
  let j := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := F)
  have hder (t : ℝ) (ht : t ∈ Ioo x y) : HasDerivAt (fun r ↦ j (f r)) (j (g t)) t :=
    j.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hf' t (interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo ht))
  have hint : IntervalIntegrable (fun t ↦ j (g t)) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    refine ⟨?_, by simpa only [HasFiniteIntegral, j.eNorm_map] using hfin.lt_top⟩
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (aestronglyMeasurable_deriv (fun r ↦ j (f r)) _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hder t ht).deriv)
  calc edist (f x) (f y) = ‖j (f y) - j (f x)‖ₑ := by
        rw [← map_sub, j.eNorm_map, edist_comm, eDist_eq_eNorm_sub]
    _ = ‖∫ t in Ioc x y, j (g t)‖ₑ := by
        rw [← intervalIntegral.integral_of_le hxy,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
            (j.continuous.comp_continuousOn' (hf.mono hsub)) hder hint]
    _ ≤ ∫⁻ t in Ioc x y, ‖j (g t)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t in Ioc x y, ‖g t‖ₑ := by simp only [j.eNorm_map]

section variationOnFromTo

variable {γ : ℝ → F} {s : Set ℝ} {a c d : ℝ}

/-- On a `C¹` piece `[c, d]` of `s`, the cumulative variation from a basepoint `a ∈ s` of a curve
of locally bounded variation on `s` grows by the integral of the speed. -/
theorem _root_.LocallyBoundedVariationOn.variationOnFromTo_eq_add_integral
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) {x : ℝ} (hx : x ∈ Icc c d) :
    variationOnFromTo γ s a x =
      variationOnFromTo γ s a c + ∫ r in c..x, ‖derivWithin γ (Icc c d) r‖ := by
  rw [hγ.variationOnFromTo_eq_add_toReal_eVariationOn_Icc ha
    ((Icc_subset_Icc_right hx.2).trans hcd) hx.1]
  congr 1
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hcd' | hcd'
  · obtain rfl : x = c := le_antisymm (hcd' ▸ hx.2) hx.1
    simp
  have hint : IntegrableOn (derivWithin γ (Icc c d)) (Icc c x) :=
    ((hC.continuousOn_derivWithin (uniqueDiffOn_Icc hcd') le_rfl).mono
      (Icc_subset_Icc_right hx.2)).integrableOn_Icc
  -- Inside `[c, x]` both within-interval derivatives are the derivative.
  have hae : ∫⁻ t in Icc c x, ‖derivWithin γ (Icc c x) t‖ₑ =
      ∫⁻ t in Icc c x, ‖derivWithin γ (Icc c d) t‖ₑ := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))]
  rw [eVariationOn_eq_lintegral_enorm_derivWithin (hC.mono (Icc_subset_Icc_right hx.2)), hae,
    intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc,
    integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]

/-- Inside a `C¹` piece `[c, d]` of `s`, the cumulative variation from a basepoint `a ∈ s` of a
curve of locally bounded variation on `s` has the speed as derivative. -/
private theorem hasDerivAt_variationOnFromTo_of_Icc
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) {t : ℝ} (ht : t ∈ Ioo c d) :
    HasDerivAt (variationOnFromTo γ s a) ‖deriv γ t‖ t := by
  have hcd' : c < d := ht.1.trans ht.2
  have hcont : ContinuousOn (fun r ↦ ‖derivWithin γ (Icc c d) r‖) (Icc c d) :=
    (hC.continuousOn_derivWithin (uniqueDiffOn_Icc hcd') le_rfl).norm
  have hmem : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hint : IntervalIntegrable (fun r ↦ ‖derivWithin γ (Icc c d) r‖) volume c t :=
    (hcont.mono (uIcc_subset_Icc (left_mem_Icc.2 hcd'.le)
      (Ioo_subset_Icc_self ht))).intervalIntegrable
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint
    ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hcont.continuousAt hmem)).const_add (variationOnFromTo γ s a c)
  rw [derivWithin_of_mem_nhds hmem] at hderiv
  exact hderiv.congr_of_eventuallyEq (eventually_of_mem hmem fun x hx ↦
    hγ.variationOnFromTo_eq_add_integral ha hcd hC hx)

/-- At a point `t` with `s ∈ 𝓝 t` where the curve is `C¹`, the cumulative variation from a
basepoint `a ∈ s` of a curve of locally bounded variation on `s` has the speed `‖deriv γ t‖` as
derivative. -/
theorem _root_.LocallyBoundedVariationOn.hasDerivAt_variationOnFromTo
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) {t : ℝ} (hs : s ∈ 𝓝 t)
    (hC : ContDiffAt ℝ 1 γ t) :
    HasDerivAt (variationOnFromTo γ s a) ‖deriv γ t‖ t := by
  -- A closed interval around `t` inside `s` on which `γ` is `C¹`.
  obtain ⟨u, hu, hCu⟩ := hC.contDiffOn le_rfl (by simp)
  obtain ⟨c, d, -, hcdt, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hs hu)
  exact hasDerivAt_variationOnFromTo_of_Icc hγ ha (hsub.trans inter_subset_left)
    (hCu.mono (hsub.trans inter_subset_right))
    (by simpa only [interior_Icc] using mem_interior_iff_mem_nhds.2 hcdt)

/-- On an interval `[c, d] ⊆ s` inside which the derivative vanishes nowhere, the cumulative
variation from a basepoint `a ∈ s` of a curve of locally bounded variation on `s` is strictly
increasing. -/
theorem _root_.LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_deriv_ne_zero
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) :
    StrictMonoOn (variationOnFromTo γ s a) (Icc c d) := by
  intro x hx y hy hxy
  have hmono := variationOnFromTo.monotoneOn hγ ha
  refine lt_of_le_of_ne (hmono (hcd hx) (hcd hy) hxy.le) fun heq ↦ ?_
  -- Where the cumulative variation is flat the curve is constant, so its derivative vanishes.
  have hconst := hγ.eqOn_of_variationOnFromTo_eq ha (hcd hx) (hcd hy) heq
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  refine hne z ⟨hx.1.trans_lt hxz, hzy.trans_le hy.2⟩ ?_
  rw [(eventuallyEq_of_mem (Ioo_mem_nhds hxz hzy) fun u hu ↦
    hconst ⟨hcd ⟨hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩, hu.1.le, hu.2.le⟩).deriv_eq]
  exact deriv_const z (γ x)

end variationOnFromTo

end

end TauCeti
