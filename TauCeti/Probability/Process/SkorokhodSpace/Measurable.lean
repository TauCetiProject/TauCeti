/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.Topology.Separation.PerfectlyNormal
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.IsLUB
import TauCeti.Topology.Order.SigmaCompact

/-!
# Measurable functionals of càdlàg paths

These measurability results let users evaluate a random càdlàg path at a measurable random time,
including taking its left limit at that time. For an ordered state space, the supremum result also
makes the running supremum of a random path measurable at each fixed time.

Fixed-time evaluation, joint evaluation in path and time, and the left-limit functional are Borel
measurable on half-line càdlàg paths with their J1 topology. For ordered paths, `sSup (x '' J)` is
measurable for every set of times `J`; conditionally complete orders use `sSup ∅` for an empty image
or one unbounded above (zero in the real case). Evaluation and left limits need no separability or
completeness of the state space.

## Main declarations

* `TauCeti.Cadlag.measurable_eval`: measurability of evaluation at a fixed time.
* `TauCeti.Cadlag.measurable_eval₂`: joint measurability of path and time evaluation.
* `TauCeti.Cadlag.measurable_leftLim₂`: joint measurability of the left limit in path and time.
* `TauCeti.Cadlag.measurable_leftLim`: measurability of the left-limit functional at a fixed time.
* `TauCeti.Cadlag.measurable_sSup_image`: measurability of arbitrary suprema of ordered paths.

## Implementation notes

Fixed-time evaluation is recovered from Ethier–Kurtz's right-hand time averages (7.2),
`ε⁻¹ ∫_t^{t+ε} f(x(s)) ds` for bounded continuous real test functions, applying Mathlib's
limit-of-measurable argument `measurable_of_tendsto_metrizable'`. Their limit comes from Tau
Ceti's `intervalIntegral.tendsto_sub_inv_smul_integral_nhdsGT`, with right continuity transported
through nonnegative-time truncation by `IsRightContinuous.comp_monotone`.
Joint evaluation applies `IsStoppingTime.aemeasurable_stoppedValue` to the constant filtration and
counting measure; `Measure.ae_count_iff` makes equality with its measurable representative
pointwise. Left limits use evaluations at `t - 1 / (n + 1)`. Suprema use Mathlib's
`exists_countable_subset_mem_closure_inter_Ici`, as in
`IsRightContinuousOn.separableSpace_image`, to choose a countable subset whose rightward closure
contains every time in `J`, and Tau Ceti's `csSup_eq_of_subset_of_subset_closure` to compare the two
suprema. Second countability is derived locally from the ordered pseudo-emetric space's
σ-compactness, proved in `TauCeti.Topology.Order.SigmaCompact`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, (7.2), p. 127.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, p. 134,
  and Theorem 16.6, p. 172.
-/

public section

open Filter Function Set TopologicalSpace MeasureTheory Metric
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

/-- Composition with the nonnegative-time truncation is measurable along each càdlàg path. -/
private theorem measurable_time_comp [TopologicalSpace E] (f : E →ᵇ ℝ) (x : Cadlag E) :
    Measurable fun u : ℝ ↦ f (x u.toNNReal) :=
  (x.isCadlag.isRightContinuous.continuous_comp f.continuous).measurable.comp
    continuous_real_toNNReal.measurable

/-- For bounded continuous `f`, `x ↦ ∫ u in a..b, f (x u.toNNReal)` is J1-continuous,
for any endpoints `a`, `b`. -/
private theorem continuous_intervalIntegral_comp [PseudoEMetricSpace E] (f : E →ᵇ ℝ) (a b : ℝ) :
    Continuous fun x : Cadlag E ↦ ∫ u in a..b, f (x u.toNNReal) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ ‖f‖)
  · exact Eventually.of_forall fun y ↦ (measurable_time_comp f y).aestronglyMeasurable
  · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦ f.norm_coe_le_norm _
  · exact intervalIntegrable_const
  · filter_upwards [x.ae_continuousAt_toNNReal] with u huc
    intro _hu
    exact f.continuous.continuousAt.comp (continuousAt_eval_iff.2 huc)

/-- Right-continuity makes right averages of a bounded continuous function tend to its value. -/
private theorem tendsto_rightAverage [TopologicalSpace E]
    (f : E →ᵇ ℝ) (x : Cadlag E) (t : ℝ≥0) :
    Tendsto (fun s : ℝ ↦ (s - (t : ℝ))⁻¹ • ∫ u in (t : ℝ)..s, f (x u.toNNReal))
      (𝓝[>] (t : ℝ)) (𝓝 (f (x t))) := by
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ f (x u.toNNReal))
      (𝓝[>] (t : ℝ)) volume :=
    (measurable_time_comp f x).stronglyMeasurable.stronglyMeasurableAtFilter
  have hg : ContinuousWithinAt (fun u : ℝ ↦ f (x u.toNNReal)) (Ioi (t : ℝ)) (t : ℝ) := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      ((IsRightContinuous.comp_monotone x.isCadlag.isRightContinuous Real.toNNReal_monotone
        continuous_real_toNNReal.isRightContinuous).continuous_comp f.continuous (t : ℝ))
  simpa only [Real.toNNReal_coe] using
    TauCeti.intervalIntegral.tendsto_sub_inv_smul_integral_nhdsGT hmeas hg

/-- Evaluation at a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_eval [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable fun x : Cadlag E ↦ x t := by
  apply measurable_of_isClosed
  intro C hC
  obtain ⟨g, hC, hg⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance C hC
  let f : E →ᵇ ℝ := .ofNormedAddCommGroup g g.continuous 1 fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg y).1]
    exact (hg y).2
  have hm : Measurable fun x : Cadlag E ↦ f (x t) := by
    apply measurable_of_tendsto_metrizable' (𝓝[>] (t : ℝ))
      (f := fun s : ℝ ↦ fun x : Cadlag E ↦ (s - (t : ℝ))⁻¹ •
        ∫ u in (t : ℝ)..s, f (x u.toNNReal))
    · intro s
      have hc : Continuous (fun _ : Cadlag E ↦ (s - (t : ℝ))⁻¹) := continuous_const
      exact (hc.smul (continuous_intervalIntegral_comp f (t : ℝ) s)).measurable
    · rw [tendsto_pi_nhds]
      exact fun x ↦ tendsto_rightAverage f x t
  have hfg : ⇑f = g := BoundedContinuousFunction.coe_ofNormedAddCommGroup ..
  rw [hC, ← hfg]
  exact hm (measurableSet_singleton 0)

/-- Evaluation is jointly Borel measurable in a càdlàg path and a time. -/
theorem measurable_eval₂ [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : Cadlag E × ℝ≥0 ↦ p.1 p.2 := by
  let X : ℝ≥0 → (Cadlag E × ℝ≥0) → E := fun s p ↦ p.1 s
  let τ : (Cadlag E × ℝ≥0) → WithTop ℝ≥0 := fun p ↦ p.2
  have hX (s : ℝ≥0) : Measurable (X s) := (measurable_eval s).comp measurable_fst
  have hτmeas : Measurable τ := measurable_snd.withTop_coe
  have hτ : IsStoppingTime (Filtration.const ℝ≥0 _ le_rfl) τ := fun i ↦ by
    rw [Filtration.const_apply]
    exact measurableSet_le hτmeas measurable_const
  have hrc : ∀ᵐ p ∂Measure.count, τ p ≠ ⊤ →
      ContinuousWithinAt (fun u ↦ X u p) (Ici (τ p).untopA) (τ p).untopA :=
    ae_of_all _ fun p _ ↦
      isRightContinuous_iff_continuousWithinAt_Ici.mp p.1.isCadlag.isRightContinuous (τ p).untopA
  have hstopped : AEMeasurable (stoppedValue X τ) Measure.count :=
    hτ.aemeasurable_stoppedValue hX hrc
  have heq (p : Cadlag E × ℝ≥0) : hstopped.mk (stoppedValue X τ) p = p.1 p.2 := by
    rw [← Measure.ae_count_iff.1 hstopped.ae_eq_mk p]
    -- The local stopping time is definitionally the coercion of the second component.
    exact stoppedValue_of_eq (by rfl)
  have heqfun : hstopped.mk (stoppedValue X τ) = fun p ↦ p.1 p.2 := funext heq
  rw [← heqfun]
  exact hstopped.measurable_mk

/-- Taking the left limit jointly in a càdlàg path and a time is Borel measurable for the J1
topology. -/
theorem measurable_leftLim₂ [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : Cadlag E × ℝ≥0 ↦ Function.leftLim p.1 p.2 := by
  have hε : Tendsto (fun n : ℕ ↦ (1 / (n + 1) : ℝ≥0)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply measurable_of_tendsto_metrizable
    (f := fun n (p : Cadlag E × ℝ≥0) ↦ p.1 (p.2 - 1 / (n + 1)))
  · intro n
    exact measurable_eval₂.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  · rw [tendsto_pi_nhds]
    rintro ⟨x, t⟩
    have htlim : Tendsto (fun n : ℕ ↦ t - 1 / (n + 1)) atTop (𝓝 t) := by
      simpa using hε.const_sub t
    by_cases ht : t = 0
    · subst t
      simpa [leftLim_eq_of_isBot isBot_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x 0) atTop (𝓝 (x 0)))
    · apply (x.isCadlag.tendsto_nhdsLT_leftLim t).comp
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htlim, Eventually.of_forall fun n ↦
        tsub_lt_self (pos_of_ne_zero ht) (by positivity)⟩

/-- Taking the left limit at a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_leftLim [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ≥0) : Measurable fun x : Cadlag E ↦ Function.leftLim x t :=
  measurable_leftLim₂.comp (measurable_id.prodMk measurable_const)

/-- For every set of times `J`, `x ↦ sSup (x '' J)` is Borel measurable on ordered càdlàg paths.
It is the supremum of `x` over `J` when `J` is nonempty and `x` is bounded above on `J`;
conditional completeness uses `sSup ∅` for an empty image or one unbounded above
(so `0` for `ℝ`). -/
theorem measurable_sSup_image [PseudoEMetricSpace E] [ConditionallyCompleteLinearOrder E]
    [OrderTopology E] [MeasurableSpace E] [BorelSpace E]
    (J : Set ℝ≥0) : Measurable fun x : Cadlag E ↦ sSup (x '' J) := by
  have : SigmaCompactSpace E := TauCeti.sigmaCompactSpace_of_compactIccSpace E
  have : SecondCountableTopology E := EMetric.secondCountable_of_sigmaCompact E
  obtain ⟨D, hDJ, hDc, hJD⟩ := exists_countable_subset_mem_closure_inter_Ici J
  have hclosure (x : Cadlag E) : x '' J ⊆ closure (x '' D) := by
    rintro _ ⟨s, hsJ, rfl⟩
    have hxIci : ContinuousWithinAt x (Ici s) s :=
      continuousWithinAt_Ioi_iff_Ici.mp (x.isCadlag.isRightContinuous s)
    have hm : x s ∈ closure (x '' (D ∩ Ici s)) :=
      (hxIci.mono inter_subset_right).mem_closure_image (hJD s hsJ)
    exact closure_mono (image_mono inter_subset_left) hm
  have heq (x : Cadlag E) : sSup (x '' J) = sSup (x '' D) :=
    TauCeti.csSup_eq_of_subset_of_subset_closure (image_mono hDJ) (hclosure x)
  simp_rw [heq]
  exact Measurable.sSup hDc fun s _ ↦ measurable_eval s

end TauCeti.Cadlag
