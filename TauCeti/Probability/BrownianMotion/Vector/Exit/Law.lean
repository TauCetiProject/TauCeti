/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Measure.Prod.NullMeasurable
import TauCeti.Probability.BrownianMotion.Vector.Law
import TauCeti.Probability.BrownianMotion.Vector.StrongFeller
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Exit
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Version

/-!
# Exit laws of Brownian motion near a regular boundary point

Let `W` be a Brownian motion in a finite-dimensional real inner product space `E` and `D` a Borel
set. For a starting point `x` let `τ x` be the first exit time of `x + W` from `D`, that is, the
first entrance time into `Dᶜ`. A point `x₀` is regular for `D` if almost surely `x₀ + W` is outside
`D` at arbitrarily small positive times. If `x₀` is regular, then as `x` tends to `x₀`

* the probability that `x + W` stays in `D` up to a fixed time `t > 0` tends to zero,
* the exit position `x + W (τ x)` tends to `x₀` in probability, and
* the mean of `f (x + W (τ x))` tends to `f x₀` for every bounded strongly measurable `f` with
  values in a Banach space that is continuous at `x₀` along the frontier of `D`, if `x` stays in the
  closure of `D`.

If `x + W` leaves `D` almost surely for every `x`, the function `x ↦ E[f (x + W (τ x))]` is the
candidate for the solution of the Dirichlet problem in `D`, and the last statement says that it
attains the boundary value `f x₀`. The set `D` need be neither open nor bounded.

On a path that never leaves `D`, the exit position in the statements below is the position at an
arbitrary fixed time, the value that `MeasureTheory.stoppedValue` has at an infinite time. The first
statement shows that the probability of such paths tends to zero as `x` tends to `x₀`.

The proof uses that the probability of staying in `D` during `[s, t]` is a continuous function of
the starting point if `s > 0`. This holds because the mean of `g (x + W s)` is continuous in `x` for
every bounded strongly measurable `g`, the strong Feller property
(`TauCeti.Probability.IsPreBrownian.continuous_integral_comp_add`). That the event is
null-measurable for a Borel set `D` is an application of the measurable projection theorem.

## Main results

* `TauCeti.Probability.IsBrownian.continuous_measureReal_forall_mem_Icc`: continuity in `x` of the
  probability that `x + W` stays in a Borel set during `[s, t]`, for `s > 0`.
* `TauCeti.Probability.IsBrownian.tendsto_measure_forall_le_mem`: near a regular point the
  probability of staying in `D` up to time `t > 0` tends to zero.
* `TauCeti.Probability.IsBrownian.tendstoInMeasure_stoppedValue_hittingAfter_compl`: near a regular
  point the exit position tends to that point in probability.
* `TauCeti.Probability.IsBrownian.tendsto_integral_comp_stoppedValue_hittingAfter_compl`: boundary
  values are attained at a regular point.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §3.1 and §8.1.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §4.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ℝ≥0 → Ω → E} {D : Set E} {x₀ : E}

/-- Let `W` be a Brownian motion, `D` a Borel set and `s > 0`. The probability that `x + W` stays in
`D` during `[s, t]` is a continuous function of the starting point `x`. -/
theorem IsBrownian.continuous_measureReal_forall_mem_Icc (hW : IsBrownian W P)
    (hD : MeasurableSet D) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    Continuous fun x ↦ P.real {ω | ∀ u ∈ Icc s t, x + W u ω ∈ D} := by
  have := hW.isProbabilityMeasure
  rcases lt_or_ge t s with hts | hst
  · simpa [Icc_eq_empty hts.not_ge] using continuous_const
  -- `V` is a version of `W` with all paths continuous, and `Y` is its path after time `s`,
  -- recentred to start at zero.
  obtain ⟨V, hVm, hVc, hVW⟩ := exists_stronglyMeasurable_continuous_indist
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous
  have hV : IsPreBrownian V P := hW.toIsPreBrownian.congr_indist hVW.symm
  let Y : Ω → {w : ℝ≥0 → E // Continuous w} := fun ω ↦
    ⟨fun r ↦ V (s + r) ω - V s ω, ((hVc ω).comp (continuous_const_add s)).sub continuous_const⟩
  have hY : Measurable Y := (Measurable.of_eval fun r ↦
    (hVm (s + r)).measurable.sub (hVm s).measurable).subtype_mk
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  -- `B` is the set of pairs of a position and a path such that the path from this position stays in
  -- `D` up to time `t - s`.
  let B : Set (E × {w : ℝ≥0 → E // Continuous w}) := {p | ∀ r ∈ Icc 0 (t - s), p.1 + p.2.val r ∈ D}
  have hB : NullMeasurableSet B ((volume : Measure E).prod (P.map Y)) :=
    hD.nullMeasurableSet_forall_mem
      (X := fun r (p : E × {w : ℝ≥0 → E // Continuous w}) ↦ p.1 + p.2.val r)
      (fun r ↦ (measurable_fst.add ((measurable_pi_apply r).comp
        (measurable_subtypeVal.comp measurable_snd))).aestronglyMeasurable)
      (.of_forall fun p ↦ continuous_const.add p.2.property) measurableSet_Icc
  -- The path after time `s` is independent of the position at time `s`.
  have hind : IndepFun Y (V s) P := by
    have h := (hV.indepFun_shift s).comp measurable_id (measurable_pi_apply (⟨s, le_rfl⟩ : Iic s))
    -- The σ-algebra on continuous paths is induced from the product of the copies of `E`, so `Y`
    -- and the family of its values generate the same σ-algebra on `Ω`.
    rw [IndepFun_iff_Indep, show MeasurableSpace.comap Y inferInstance = _ from
      MeasurableSpace.comap_comp]
    exact (IndepFun_iff_Indep _ _ _).1 h
  -- Hence the probability is the mean of a function of the position `x + V s`, namely the
  -- probability that a path from this position stays in `D` up to time `t - s`.
  have key (x : E) : P.real {ω | ∀ u ∈ Icc s t, x + W u ω ∈ D} =
      ∫ ω, (P.map Y).real (Prod.mk (x + V s ω) ⁻¹' B) ∂P := by
    have hIcc : Icc s t = (fun r ↦ s + r) '' Icc 0 (t - s) := by
      rw [image_const_add_Icc, add_zero, add_tsub_cancel_of_le hst]
    have h1 : {ω | ∀ u ∈ Icc s t, x + W u ω ∈ D} =ᵐ[P] {ω | (x + V s ω, Y ω) ∈ B} := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hVW] with ω hω
      simp only [mem_ofPred_eq, B, Y, add_add_sub_cancel, ← hω, hIcc, forall_mem_image]
    have hx := (hVm s).measurable.const_add x
    rw [measureReal_congr h1]
    exact (hind.symm.comp (measurable_const_add x) measurable_id).measureReal_preimage_eq_integral
      hx.aemeasurable hY.aemeasurable (hB.mono_ac
        ((hV.map_const_add_absolutelyContinuous_volume hs x).prod (.refl (P.map Y))))
  simp only [key]
  exact hV.continuous_integral_comp_add hs
    hB.aemeasurable_measure_prodMk_left.ennreal_toReal.aestronglyMeasurable (C := 1)
    (.of_forall fun z ↦ (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)

/-- **Exit times near a regular point.** Let `D` be a Borel set and `x₀` a point such that almost
surely `x₀ + W` is outside `D` at arbitrarily small positive times. Then for `t > 0` the probability
that `x + W` stays in `D` up to time `t` tends to zero as `x` tends to `x₀`. -/
theorem IsBrownian.tendsto_measure_forall_le_mem (hW : IsBrownian W P) (hD : MeasurableSet D)
    (hx : ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] 0, x₀ + W t ω ∉ D) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun x ↦ P {ω | ∀ u ≤ t, x + W u ω ∈ D}) (𝓝 x₀) (𝓝 0) := by
  have := hW.isProbabilityMeasure
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨s, hsε, hs⟩ := (((hD.tendsto_measure_forall_mem_Icc (X := fun t ω ↦ x₀ + W t ω)
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable.const_add x₀)
    (hW.ae_continuous.mono fun ω h ↦ continuous_const.add h) hx ht).eventually
      (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hcont : Continuous fun x ↦ P {ω | ∀ u ∈ Icc s t, x + W u ω ∈ D} :=
    (ENNReal.continuous_ofReal.comp (hW.continuous_measureReal_forall_mem_Icc hD hs t)).congr
      fun x ↦ ofReal_measureReal
  filter_upwards [(hcont.tendsto x₀).eventually (gt_mem_nhds hsε)] with x hxε
  exact (measure_mono (ofPred_subset_ofPred.2 fun ω h u hu ↦ h u hu.2)).trans hxε.le

/-- **Exit positions near a regular point.** Let `D` be a Borel set and `x₀` a point such that
almost surely `x₀ + W` is outside `D` at arbitrarily small positive times. Then the position of
`x + W` at its first exit time from `D` tends to `x₀` in probability as `x` tends to `x₀`. On paths
that never leave `D` the position is taken at an arbitrary fixed time. -/
theorem IsBrownian.tendstoInMeasure_stoppedValue_hittingAfter_compl (hW : IsBrownian W P)
    (hD : MeasurableSet D) (hx : ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] 0, x₀ + W t ω ∉ D) :
    TendstoInMeasure P (fun x ↦ stoppedValue (fun t ω ↦ x + W t ω)
      fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) (𝓝 x₀) fun _ ↦ x₀ := by
  have := hW.isProbabilityMeasure
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  obtain ⟨t, htδ, ht⟩ := ((ENNReal.tendsto_nhds_zero.1
    ((Metric.isOpen_ball (x := (0 : E)) (ε := ε / 2)).tendsto_measure_compl_forall_mem_Icc (a := 0)
      (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous
      (hW.eval_zero_ae_eq_zero.mono fun ω h ↦ by simpa [h] using hε)) (δ / 2)
        (ENNReal.half_pos hδ.ne')).and self_mem_nhdsWithin).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hW.tendsto_measure_forall_le_mem hD hx ht) (δ / 2)
    (ENNReal.half_pos hδ.ne'), Metric.ball_mem_nhds x₀ (half_pos hε)] with x h1 h2
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 htδ).trans_eq (ENNReal.add_halves δ)))
  by_contra h
  rw [mem_union, not_or, notMem_compl_iff] at h
  obtain ⟨u, hut, hu⟩ : ∃ u ≤ t, x + W u ω ∉ D := by simpa using h.1
  have hle : Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≤ u :=
    Function.hittingAfter_le_of_mem zero_le hu
  obtain ⟨r, hr, hru⟩ := WithTop.le_coe_iff.1 hle
  refine (mem_ofPred_eq.le hω).not_gt ?_
  rw [stoppedValue_of_eq (τ := fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) hr]
  calc ‖x + W r ω - x₀‖ = ‖x - x₀ + W r ω‖ := by congr 1; abel
    _ ≤ ‖x - x₀‖ + ‖W r ω‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (mem_ball_iff_norm.1 h2) (mem_ball_zero_iff.1 (h.2 r ⟨zero_le, hru.trans hut⟩))
    _ = ε := add_halves ε

/-- **Boundary values at a regular point.** Let `D` be a Borel set and `x₀` a point such that almost
surely `x₀ + W` is outside `D` at arbitrarily small positive times. Let `f` be a bounded strongly
measurable function with values in a Banach space that is continuous at `x₀` along the frontier of
`D`. Then the mean of `f` at the position of `x + W` at its first exit time from `D` tends to `f x₀`
as `x` tends to `x₀` within the closure of `D`. On paths that never leave `D` the position is taken
at an arbitrary fixed time. -/
theorem IsBrownian.tendsto_integral_comp_stoppedValue_hittingAfter_compl [CompleteSpace F]
    (hW : IsBrownian W P) (hD : MeasurableSet D)
    (hx : ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] 0, x₀ + W t ω ∉ D) {f : E → F}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    (hfx : ContinuousWithinAt f (frontier D) x₀) :
    Tendsto (fun x ↦ ∫ ω, f (stoppedValue (fun t ω ↦ x + W t ω)
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) ω) ∂P)
      (𝓝[closure D] x₀) (𝓝 (f x₀)) := by
  have := hW.isProbabilityMeasure
  have hcont (x : E) : ∀ᵐ ω ∂P, Continuous fun t ↦ x + W t ω :=
    hW.ae_continuous.mono fun ω h ↦ continuous_const.add h
  suffices h : TendstoInMeasure P (fun x ω ↦ f (stoppedValue (fun t ω ↦ x + W t ω)
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) ω)) (𝓝[closure D] x₀)
      fun _ ↦ f x₀ by
    have hm (x : E) := hf.aestronglyMeasurable.comp_aemeasurable
      (hD.compl.aemeasurable_stoppedValue_hittingAfter
        (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable.const_add x) (hcont x) 0)
    have hsq (x : E) := integral_mono_of_nonneg (μ := P) (.of_forall fun ω ↦ sq_nonneg _)
      (integrable_const (C ^ 2)) (.of_forall fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hC
        (stoppedValue (fun t ω ↦ x + W t ω)
          (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) ω)) 2)
    simpa using tendsto_integral_of_integral_norm_sq_le
      (.of_forall fun x ↦ .of_bound (hm x) C (.of_forall fun ω ↦ hC _)) (.of_forall hsq) h
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.1 hfx ε hε
  have h1 := (tendstoInMeasure_iff_norm.1
    (hW.tendstoInMeasure_stoppedValue_hittingAfter_compl hD hx) δ hδ).add
      (hW.tendsto_measure_forall_le_mem hD hx one_pos)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h1.mono_left nhdsWithin_le_nhds) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with x hxD
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hcont x, hW.eval_zero_ae_eq_zero] with ω hω h0 hωε
  by_contra h
  rw [mem_union, not_or] at h
  obtain ⟨u, -, hu⟩ : ∃ u ≤ 1, x + W u ω ∉ D := by simpa using h.2
  have hmem := hω.stoppedValue_hittingAfter_compl_mem_frontier (X := fun t ω ↦ x + W t ω)
    (by simpa [h0] using hxD) ((Function.hittingAfter_le_of_mem zero_le hu).trans_lt
      (WithTop.coe_lt_top u)).ne
  have hlt := hδε hmem (by simpa [dist_eq_norm] using h.1)
  rw [dist_eq_norm] at hlt
  exact hlt.not_ge hωε

end TauCeti.Probability
