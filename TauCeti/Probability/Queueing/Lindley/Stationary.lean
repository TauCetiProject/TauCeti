/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Queueing.Lindley.Kernel
public import TauCeti.Probability.Ruin.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
import TauCeti.Probability.StrongLaw

/-!
# The stationary waiting time and the maximum of a walk

For independent, identically distributed increments of negative mean, the Lindley kernel has
a unique invariant probability measure. Its strict tail at every real capital is the probability
that the walk ever exceeds that capital.

We use the backward composition of random maps from
`TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition`. After `n` steps from `x`,
its value is the maximum of the first `n` walk positions (starting at time zero) and
`x + S n`. As the walk tends to minus infinity, this stabilizes at the all-time maximum.
The stabilization time may depend on `x`. There is no need for a single time that works for
all starting states.

The one-point law `map_backwardMap_apply` gives convergence of the kernel powers on every
measurable set, including sets whose boundary has positive limiting mass. The proof of
`invariant_lindleyKernel_of_integral_neg` adapts the limit arguments of
`invariant_map_backwardMap_backwardCoalescenceTime` and
`hasLaw_backwardMap_backwardCoalescenceTime` in
`TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence` to this dependence on the
starting state. Taking one more step proves invariance. Averaging over any invariant probability
proves uniqueness.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, §5.8.4, p. 327.
* I. Adan and J. Resing, *Queueing Systems*, §7.5, equation (7.11), p. 69.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace TauCeti.Probability

/-- The backward update stays below a barrier exactly when all earlier positions do,
and the terminal position shifted by the starting value does too. -/
private theorem backwardMap_lindley_le_iff (y : ℕ → ℝ) (n : ℕ) (x u : ℝ) :
    backwardMap (fun a b ↦ max (a + b) 0) y n x ≤ u ↔
      (∀ k < n, ∑ i ∈ range k, y i ≤ u) ∧ x + ∑ i ∈ range n, y i ≤ u := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [backwardMap_succ, ih, ← max_add_add_right, max_le_iff, zero_add, sum_range_succ]
    grind

/-- On a path escaping to minus infinity, each fixed start eventually gives exactly the
all-time maximum under backward composition. -/
private theorem eventually_backwardMap_lindley_eq_iSup {y : ℕ → ℝ}
    (hy : Tendsto (fun n ↦ ∑ i ∈ range n, y i) atTop atBot) (x : ℝ) :
    ∀ᶠ n in atTop, backwardMap (fun a b ↦ max (a + b) 0) y n x =
      ⨆ k, ∑ i ∈ range k, y i := by
  have hb := bddAbove_range_of_tendsto_atTop_atBot hy
  have h0 : 0 ≤ ⨆ k, ∑ i ∈ range k, y i := by simpa using le_ciSup hb 0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.eventually_le_atBot 0)
  filter_upwards [eventually_gt_atTop N, hy.eventually_le_atBot (-x)] with n hn hx
  have hx' : x + ∑ i ∈ range n, y i ≤ 0 := by simpa using add_le_add_right hx x
  refine le_antisymm ((backwardMap_lindley_le_iff ..).2
    ⟨fun k _ ↦ le_ciSup hb k, hx'.trans h0⟩) ?_
  have h := ((backwardMap_lindley_le_iff y n x _).1 le_rfl).1
  refine ciSup_le fun k ↦ ?_
  rcases lt_or_ge k n with hk | hk
  · exact h k hk
  · exact (hN k (hn.le.trans hk)).trans (by simpa using h 0 ((Nat.zero_le N).trans_lt hn))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- Starting from any fixed state, the integral of a bounded nonnegative measurable test
function against the Lindley transition powers converges to its integral against the law of
the all-time maximum, provided the walk tends almost surely to minus infinity. -/
theorem tendsto_lintegral_pow_lindleyKernel (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ range n, ξ i ω) atTop atBot)
    (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ z, f z ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫⁻ z, f z ∂((P.map (ξ 0)).lindleyKernel ^ n) x)
      atTop (𝓝 (∫⁻ ω, f (⨆ k, ∑ i ∈ range k, ξ i ω) ∂P)) := by
  have := hind.isProbabilityMeasure
  let step (a b : ℝ) := max (a + b) 0
  have hs : Measurable (Function.uncurry step) := by unfold step; fun_prop
  have hlaw : ∀ i, HasLaw (ξ i) (P.map (ξ 0)) P :=
    fun i ↦ ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩
  have := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hrep : ∀ z, (P.map (ξ 0)).map (step z) = (P.map (ξ 0)).lindleyKernel z :=
    fun z ↦ (Measure.lindleyKernel_apply _ z).symm
  let F (n : ℕ) (ω : Ω) := backwardMap step (fun i ↦ ξ i ω) n x
  have hF (n) : AEMeasurable (F n) P :=
    ((measurable_pi_apply x).comp (measurable_backwardMap hs n)).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable)
  have hconv : Tendsto (fun n ↦ ∫⁻ ω, f (F n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, f (⨆ k, ∑ i ∈ range k, ξ i ω) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ C)
      (fun n ↦ hf.comp_aemeasurable (hF n)) (fun n ↦ ae_of_all _ fun _ ↦ hbound _)
      (by simp [hC]) ?_
    filter_upwards [hlim] with ω hω
    exact tendsto_const_nhds.congr' ((eventually_backwardMap_lindley_eq_iSup hω x).mono
      fun _ h ↦ congrArg f h.symm)
  refine hconv.congr fun n ↦ ?_
  rw [← map_backwardMap_apply hs hind hlaw hrep n x, lintegral_map' hf.aemeasurable (hF n)]

/-- Setwise convergence of the powers of the Lindley kernel to the law of the walk maximum.
The starting value can be any real number. -/
theorem tendsto_pow_lindleyKernel_apply (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ range n, ξ i ω) atTop atBot)
    (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    Tendsto (fun n : ℕ ↦ ((P.map (ξ 0)).lindleyKernel ^ n) x s)
      atTop (𝓝 ((P.map fun ω ↦ ⨆ k, ∑ i ∈ range k, ξ i ω) s)) := by
  have hM : AEMeasurable (fun ω ↦ ⨆ k, ∑ i ∈ range k, ξ i ω) P :=
    .iSup fun k ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ (hid i).aemeasurable_fst
  have hf : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  have h := tendsto_lintegral_pow_lindleyKernel hind hid hlim x hf ENNReal.one_ne_top
    (Set.indicator_le_self s 1)
  rw [← lintegral_map' hf.aemeasurable hM] at h
  simpa only [lintegral_indicator_one hs] using h

/-- **The stationary law for negative drift.** For i.i.d. increments with negative mean the
Lindley kernel has a unique invariant probability. Its strict tail equals the ruin probability
at every real capital, including the atoms of the law. -/
theorem invariant_lindleyKernel_of_integral_neg (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hneg : ∫ ω, ξ 0 ω ∂P < 0) :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ (P.map (ξ 0)).lindleyKernel.Invariant π ∧
      (∀ u, π (Set.Ioi u) = ruinProb P ξ u) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (P.map (ξ 0)).lindleyKernel.Invariant ν →
        ν = π := by
  have := hind.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (hid 0).aemeasurable_fst).2 inferInstance
  let K := (P.map (ξ 0)).lindleyKernel
  let M (ω : Ω) := ⨆ k, ∑ i ∈ range k, ξ i ω
  have hM : AEMeasurable M P :=
    .iSup fun k ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ (hid i).aemeasurable_fst
  have hlim := ae_tendsto_sum_atBot_of_integral_neg (fun _ _ hij ↦ hind.indepFun hij) hid hneg
  have hconv (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
      Tendsto (fun n : ℕ ↦ (K ^ n) x s) atTop (𝓝 (P.map M s)) :=
    tendsto_pow_lindleyKernel_apply hind hid hlim x hs
  refine ⟨P.map M, (Measure.isProbabilityMeasure_map_iff hM).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Kernel.Invariant]
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable,
      lintegral_map' (K.measurable_coe hs).aemeasurable hM]
    have hstep := tendsto_lintegral_pow_lindleyKernel hind hid hlim 0
      (K.measurable_coe hs) ENNReal.one_ne_top (fun _ ↦ prob_le_one)
    exact tendsto_nhds_unique (hstep.congr fun n ↦ (K.pow_succ_apply_eq_lintegral n 0 hs).symm)
      ((tendsto_add_atTop_iff_nat (f := fun n ↦ (K ^ n) 0 s) 1).2 (hconv 0 hs))
  · intro u
    rw [Measure.map_apply_of_aemeasurable hM measurableSet_Ioi, ruinProb_def]
    refine measure_congr (Eventually.set_eq ?_)
    filter_upwards [hlim] with ω hω
    exact lt_ciSup_iff (bddAbove_range_of_tendsto_atTop_atBot hω)
  · intro ν hν hinv
    ext s hs
    have ht := tendsto_lintegral_of_dominated_convergence (μ := ν) (fun _ ↦ 1)
      (fun n ↦ (K ^ n).measurable_coe hs)
      (fun n ↦ ae_of_all _ fun _ ↦ prob_le_one) (by simp) (ae_of_all _ fun x ↦ hconv x hs)
    have heq (n : ℕ) : ∫⁻ x, (K ^ n) x s ∂ν = ν s := by
      rw [← Measure.bind_apply hs (K ^ n).aemeasurable, hinv.pow_comp n]
    simp only [heq, lintegral_const, measure_univ, mul_one] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht

end TauCeti.Probability
