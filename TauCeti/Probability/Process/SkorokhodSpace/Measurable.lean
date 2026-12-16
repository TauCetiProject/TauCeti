/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Separation.PerfectlyNormal
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Topology.Instances.NNReal.Dyadic.Grid

/-!
# Measurable functionals of càdlàg paths

Fixed-time evaluation, joint evaluation in path and time, and the left-limit functional are Borel
measurable on half-line càdlàg paths with their J1 topology. For real paths, `sSup (x '' J)` is
measurable for every set of times `J`; Mathlib's `sSup` is zero for an empty image or one
unbounded above. These results need no separability or completeness of the state space.

## Main declarations

* `TauCeti.Cadlag.measurable_eval`: measurability of evaluation at a fixed time.
* `TauCeti.Cadlag.measurable_eval₂`: joint measurability of path and time evaluation.
* `TauCeti.Cadlag.measurable_leftLim`: measurability of the left-limit functional.
* `TauCeti.Cadlag.measurable_sSup_image`: measurability of arbitrary suprema of real paths.

## Implementation notes

Fixed-time evaluation is recovered from Ethier–Kurtz's right-hand time averages (7.2),
`ε⁻¹ ∫_t^{t+ε} f(x(s)) ds` for bounded continuous real test functions, adapting Mathlib's
limit-of-measurable argument `measurable_of_tendsto_metrizable'`. Their limit comes from Tau
Ceti's `intervalIntegral.tendsto_sub_inv_smul_integral_nhdsGT`.
Joint evaluation uses right dyadic approximations and left limits use the leftward neighborhood
filter. Suprema use Mathlib's `exists_countable_subset_mem_closure_inter_Ici`, as in
`IsRightContinuousOn.separableSpace_image`, to choose a countable subset whose rightward closure
contains every time in `J`.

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
  · have hbad : (((↑) : ℝ≥0 → ℝ) '' {u | ¬ContinuousAt x u}).Countable :=
      x.countable_setOf_not_continuousAt.image _
    filter_upwards [hbad.ae_notMem volume] with u hu
    intro _hu
    have huc : ContinuousAt x u.toNNReal := by
      by_cases hu0 : 0 ≤ u
      · by_contra hn
        apply hu
        exact ⟨u.toNNReal, hn, Real.coe_toNNReal u hu0⟩
      · rw [Real.toNNReal_of_nonpos (not_le.mp hu0).le]
        exact continuousAt_eval_iff.mp continuous_eval_zero.continuousAt
    exact f.continuous.continuousAt.comp (continuousAt_eval_iff.2 huc)

/-- Right-continuity makes right averages of a bounded continuous function tend to its value. -/
private theorem tendsto_rightAverage [TopologicalSpace E]
    (f : E →ᵇ ℝ) (x : Cadlag E) (t : ℝ≥0) :
    Tendsto (fun s : ℝ ↦ (s - (t : ℝ))⁻¹ • ∫ u in (t : ℝ)..s, f (x u.toNNReal))
      (𝓝[>] (t : ℝ)) (𝓝 (f (x t))) := by
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ ↦ f (x u.toNNReal))
      (𝓝[>] (t : ℝ)) volume :=
    (measurable_time_comp f x).stronglyMeasurable.stronglyMeasurableAtFilter
  have hg : ContinuousWithinAt (fun u : ℝ ↦ f (x u.toNNReal)) (Ioi (t : ℝ)) (t : ℝ) :=
    ContinuousWithinAt.comp_of_eq (g := fun t : ℝ≥0 ↦ f (x t))
      (continuousWithinAt_Ioi_iff_Ici.mp
        (x.isCadlag.isRightContinuous.continuous_comp f.continuous t))
      continuous_real_toNNReal.continuousWithinAt (fun _ hu ↦ Set.mem_Ici.2 (by
        simpa only [Real.toNNReal_coe] using
          Real.toNNReal_le_toNNReal (Set.mem_Ioi.1 hu).le)) Real.toNNReal_coe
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
  rw [hC]
  have hpre : (fun x : Cadlag E ↦ x t) ⁻¹' (g ⁻¹' {0}) =
      (fun x : Cadlag E ↦ f (x t)) ⁻¹' {0} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, f,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [hpre]
  exact hm (measurableSet_singleton 0)

/-- Evaluation at the upward level-`n` dyadic time is measurable in path and time. -/
private theorem measurable_eval_rightDyadic [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (n : ℕ) : Measurable fun p : Cadlag E × ℝ≥0 ↦
      p.1 (dyadicNNRat n (⌊(p.2 : ℝ) * 2 ^ n⌋₊ + 1)) := by
  apply Measurable.eval_index
    (g := fun (p : Cadlag E × ℝ≥0) (k : ℕ) ↦ p.1 (dyadicNNRat n (k + 1)))
    (f := fun p : Cadlag E × ℝ≥0 ↦ ⌊(p.2 : ℝ) * 2 ^ n⌋₊)
  · exact Measurable.of_eval fun k ↦ (measurable_eval _).comp measurable_fst
  · exact ((measurable_coe_nnreal_real.mul_const _).nat_floor).comp measurable_snd

/-- Evaluation is jointly Borel measurable in a càdlàg path and a time. -/
theorem measurable_eval₂ [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : Cadlag E × ℝ≥0 ↦ p.1 p.2 := by
  have ht (t : ℝ≥0) : Tendsto
      (fun n ↦ (dyadicNNRat n (⌊(t : ℝ) * 2 ^ n⌋₊ + 1) : ℝ≥0)) atTop (𝓝[>] t) := by
    have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0)⁻¹ ^ n) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
      lt_coe_dyadicNNRat_floor_add_one n t⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hzero)
    · exact Eventually.of_forall fun n ↦ (lt_coe_dyadicNNRat_floor_add_one n t).le
    · exact Eventually.of_forall fun n ↦ by
        simpa only [inv_pow] using tsub_le_iff_left.mp
          (coe_dyadicNNRat_floor_add_one_sub_le n t)
  apply measurable_of_tendsto_metrizable
    (f := fun n p ↦ p.1 (dyadicNNRat n (⌊(p.2 : ℝ) * 2 ^ n⌋₊ + 1)))
  · exact measurable_eval_rightDyadic
  · rw [tendsto_pi_nhds]
    rintro ⟨x, t⟩
    exact (x.isCadlag.isRightContinuous t).tendsto.comp (ht t)

/-- Taking the left limit at a fixed time is Borel measurable for the J1 topology. -/
theorem measurable_leftLim [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ≥0) : Measurable fun x : Cadlag E ↦ Function.leftLim x t := by
  by_cases ht : t = 0
  · subst t
    simpa [leftLim_eq_of_isBot isBot_zero] using (measurable_eval (E := E) 0)
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero ht⟩
  apply measurable_of_tendsto_metrizable' (𝓝[<] t) fun s ↦ measurable_eval s
  rw [tendsto_pi_nhds]
  exact fun x ↦ x.isCadlag.tendsto_nhdsLT_leftLim t

/-- For every set of times `J`, `x ↦ sSup (x '' J)` is Borel measurable on real càdlàg paths.
It is the supremum of `x` over `J` when `J` is nonempty and `x` is bounded above on `J`;
Mathlib's `sSup` is `0` for an empty image or one unbounded above. -/
theorem measurable_sSup_image (J : Set ℝ≥0) : Measurable fun x : Cadlag ℝ ↦ sSup (x '' J) := by
  obtain ⟨D, hDJ, hDc, hJD⟩ := exists_countable_subset_mem_closure_inter_Ici J
  have hclosure (x : Cadlag ℝ) : x '' J ⊆ closure (x '' D) := by
    rintro _ ⟨s, hsJ, rfl⟩
    have hxIci : ContinuousWithinAt x (Ici s) s :=
      continuousWithinAt_Ioi_iff_Ici.mp (x.isCadlag.isRightContinuous s)
    have hm : x s ∈ closure (x '' (D ∩ Ici s)) :=
      (hxIci.mono inter_subset_right).mem_closure_image (hJD s hsJ)
    exact closure_mono (image_mono inter_subset_left) hm
  have heq (x : Cadlag ℝ) : sSup (x '' J) = sSup (x '' D) := by
    have hsub : x '' D ⊆ x '' J := image_mono hDJ
    by_cases hne : (x '' D).Nonempty
    · by_cases hb : BddAbove (x '' D)
      · exact ((isLUB_iff_of_subset_of_subset_closure hsub (hclosure x)).1
          (Real.isLUB_sSup hne hb)).sSup_eq
      · rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove]
        exact fun h ↦ hb (h.mono hsub)
    · have hDe : x '' D = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hJe : x '' J = ∅ := eq_empty_iff_forall_notMem.2 fun y hy ↦ by
        have hc := hclosure x hy
        simp [hDe] at hc
      rw [hDe, hJe]
  simp_rw [heq]
  exact Measurable.sSup hDc fun s _ ↦ measurable_eval s

end TauCeti.Cadlag
