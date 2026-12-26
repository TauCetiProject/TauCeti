/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.FiniteGrid
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Probability.Process.Stopping.Basic

/-!
# Mean variation along a finite set of times, before a random time

For a process `Y` with values in a Banach space, a finite set of times `G` and a random time `ρ`,
the *stopped mean variation* of `Y` is
`∑ s ∈ G, E[1_{s < ρ} ‖E[Y s⁺ - Y s | 𝓕 s]‖]`, where `s⁺ = G.gridNext s` is the successor of `s` in
`G`. It measures the size of the predictable drift of `Y` along `G` before `ρ`: it vanishes for a
martingale.

For `Y` bounded by `K` it controls the expectations of the elementary integrals against the stopped
process `Y^ρ` of the simple processes with values in the unit ball of the dual, up to `2 K P(Ω)`
(`integral_integral_stoppedProcess_le`). The error comes from the increment of `Y` over the interval
`(s, s⁺]` that contains `ρ`, on which `Y^ρ` stops moving. For the same reason the stopped mean
variation increases when `G` is refined, up to `2 K P(Ω)` (`stoppedMeanVariation_le_of_subset`).
Combined with a bound on the stopped mean variation that does not depend on `G`
(Beiglböck–Siorpaes, Lemma 4.1), these estimates are inputs for showing that `Y^ρ` is a
quasimartingale; they do not give it on their own.

## Main definitions

* `TauCeti.stoppedMeanVariation Y 𝓕 P G ρ`: the mean variation of `Y` along `G` before `ρ`.

## Main statements

* `TauCeti.stoppedMeanVariation_mono`, `TauCeti.stoppedMeanVariation_le_sum`: monotonicity in the
  random time, and comparison with combinations of random times.
* `TauCeti.integral_apply_sub_eq_integral_apply_condExp`,
  `TauCeti.integral_apply_sub_le_integral_indicator_norm_condExp`: the expectation of one increment
  of `Y` paired with a functional known at the start of the interval.
* `TauCeti.integral_sum_filter_apply_sub`: the expectation of the sum along `G` before `ρ` of the
  increments of `Y` paired with functionals known at the start of each interval.
* `TauCeti.integral_integral_stoppedProcess_le`: the mean variation bound for elementary integrals
  (Beiglböck–Siorpaes, Lemma 3.2).
* `TauCeti.stoppedMeanVariation_le_of_subset`: refining the set of times.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/MeanVariation.lean` by Rémy Degenne, section `Banach`. The
refinement estimate is proved there for processes with values in a Hilbert space, with the error
`4 K P(Ω)`; the proof given here is different.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

public section

noncomputable section

open MeasureTheory TauCeti.MeasureTheory
open scoped TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **stopped mean variation** of a process `Y` along the finite set of times `G`, before the
random time `ρ`: `∑ s ∈ G, E[1_{s < ρ} ‖E[Y s⁺ - Y s | 𝓕 s]‖]`, where `s⁺ = G.gridNext s`. -/
def stoppedMeanVariation (Y : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (G : Finset ι)
    (ρ : Ω → WithTop ι) : ℝ :=
  ∑ s ∈ G, ∫ ω in {ω | s < ρ ω}, ‖P[Y (G.gridNext s) - Y s | 𝓕 s] ω‖ ∂P

variable {Y : ι → Ω → E} {𝓕 : Filtration ι mΩ} {P : Measure Ω} {G G' : Finset ι}
  {ρ ρ' : Ω → WithTop ι} {K : ℝ} {T : ι}

theorem stoppedMeanVariation_def :
    stoppedMeanVariation Y 𝓕 P G ρ =
      ∑ s ∈ G, ∫ ω in {ω | s < ρ ω}, ‖P[Y (G.gridNext s) - Y s | 𝓕 s] ω‖ ∂P := (rfl)

theorem stoppedMeanVariation_nonneg : 0 ≤ stoppedMeanVariation Y 𝓕 P G ρ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _

/-- Before the time `⊥`, the mean variation vanishes. -/
@[simp]
theorem stoppedMeanVariation_bot [OrderBot ι] :
    stoppedMeanVariation Y 𝓕 P G (fun _ ↦ ⊥) = 0 := by
  simp [stoppedMeanVariation_def]

variable [CompleteSpace E]

/-- The stopped mean variation is monotone in the random time. -/
theorem stoppedMeanVariation_mono (hρ : ρ ≤ᵐ[P] ρ') :
    stoppedMeanVariation Y 𝓕 P G ρ ≤ stoppedMeanVariation Y 𝓕 P G ρ' :=
  Finset.sum_le_sum fun _ _ ↦ setIntegral_mono_set integrable_condExp.norm.integrableOn
    (ae_of_all _ fun _ ↦ norm_nonneg _) (hρ.mono fun _ h hs ↦ lt_of_lt_of_le hs h)

/-- If `1_{s < ρ} ≤ ∑ k ∈ I, μ k 1_{s < ρs k}` at the points `s` of `G`, then the mean variation
before `ρ` is at most the combination with coefficients `μ k` of the mean variations before the
`ρs k`. -/
theorem stoppedMeanVariation_le_sum {κ : Type*} {I : Finset κ} {μ : κ → ℝ}
    {ρs : κ → Ω → WithTop ι} (hρ : ∀ s ∈ G, MeasurableSet {ω | s < ρ ω})
    (hρs : ∀ k ∈ I, ∀ s ∈ G, MeasurableSet {ω | s < ρs k ω})
    (h : ∀ s ∈ G, ∀ᵐ ω ∂P, {ω | s < ρ ω}.indicator 1 ω ≤
      ∑ k ∈ I, μ k * {ω | s < ρs k ω}.indicator 1 ω) :
    stoppedMeanVariation Y 𝓕 P G ρ ≤ ∑ k ∈ I, μ k * stoppedMeanVariation Y 𝓕 P G (ρs k) := by
  simp_rw [stoppedMeanVariation_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hint (A : Set Ω) (hA : MeasurableSet A) :
      Integrable (A.indicator fun ω ↦ ‖P[Y (G.gridNext s) - Y s | 𝓕 s] ω‖) P :=
    integrable_condExp.norm.indicator hA
  rw [← integral_indicator (hρ s hs), Finset.sum_congr rfl fun k hk ↦ by
    rw [← integral_indicator (hρs k hk s hs), ← integral_const_mul],
    ← integral_finsetSum _ fun k hk ↦ (hint _ (hρs k hk s hs)).const_mul _]
  refine integral_mono_ae (hint _ (hρ s hs))
    (integrable_finsetSum _ fun k hk ↦ (hint _ (hρs k hk s hs)).const_mul _) ?_
  filter_upwards [h s hs] with ω hω
  have hmul := mul_le_mul_of_nonneg_right hω (norm_nonneg (P[Y (G.gridNext s) - Y s | 𝓕 s] ω))
  simpa [Finset.sum_mul, mul_assoc, Set.indicator_apply] using hmul

/-- The mean variation of a martingale vanishes. -/
theorem _root_.MeasureTheory.Martingale.stoppedMeanVariation_eq_zero
    [SigmaFiniteFiltration P 𝓕] (hY : Martingale Y 𝓕 P) :
    stoppedMeanVariation Y 𝓕 P G ρ = 0 := by
  refine Finset.sum_eq_zero fun s _ ↦ integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
  have hs : P[Y s | 𝓕 s] = Y s :=
    condExp_of_stronglyMeasurable (𝓕.le s) (hY.stronglyMeasurable s) (hY.integrable s)
  filter_upwards [condExp_sub (hY.integrable (G.gridNext s)) (hY.integrable s) (𝓕 s),
    hY.condExp_ae_eq (G.le_gridNext s)] with ω h1 h2
  simp [h1, h2, hs]

/-! ### One increment paired with a functional known at its start -/

section Increment

variable [SigmaFiniteFiltration P 𝓕] {W : Ω → E →L[ℝ] ℝ} {s u : ι}

/-- In the expectation of the increment `Y u - Y s` paired with a bounded functional `W` known at
time `s`, the increment can be replaced by its conditional expectation given `𝓕 s`. -/
theorem integral_apply_sub_eq_integral_apply_condExp {C : ℝ} (hYu : Integrable (Y u) P)
    (hYs : Integrable (Y s) P) (hW : StronglyMeasurable[𝓕 s] W) (hWC : ∀ᵐ ω ∂P, ‖W ω‖ ≤ C) :
    ∫ ω, W ω (Y u ω - Y s ω) ∂P = ∫ ω, W ω (P[Y u - Y s | 𝓕 s] ω) ∂P :=
  (integral_bilin_condExp (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) (𝓕.le s) hW.aestronglyMeasurable
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left C
      (hW.mono (𝓕.le s)).aestronglyMeasurable hWC (hYu.sub hYs)) (hYu.sub hYs)).symm

/-- The expectation of the increment `Y u - Y s` paired with a functional `W` known at time `s`,
with `‖W‖ ≤ 1_A`, is at most the expectation over `A` of the norm of the conditional increment. -/
theorem integral_apply_sub_le_integral_indicator_norm_condExp {A : Set Ω}
    (hYu : Integrable (Y u) P) (hYs : Integrable (Y s) P) (hA : MeasurableSet A)
    (hW : StronglyMeasurable[𝓕 s] W) (hWA : ∀ᵐ ω ∂P, ‖W ω‖ ≤ A.indicator 1 ω) :
    ∫ ω, W ω (Y u ω - Y s ω) ∂P ≤
      ∫ ω, A.indicator (fun ω ↦ ‖P[Y u - Y s | 𝓕 s] ω‖) ω ∂P := by
  have hW1 : ∀ᵐ ω ∂P, ‖W ω‖ ≤ 1 :=
    hWA.mono fun ω h ↦ h.trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  rw [integral_apply_sub_eq_integral_apply_condExp hYu hYs hW hW1]
  refine integral_mono_ae ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left 1
    (hW.mono (𝓕.le s)).aestronglyMeasurable hW1 integrable_condExp)
    (integrable_condExp.norm.indicator hA) ?_
  filter_upwards [hWA] with ω hω
  refine (Real.le_norm_self _).trans (((W ω).le_of_opNorm_le_of_le hω le_rfl).trans_eq ?_)
  by_cases h : ω ∈ A <;> simp [h]

end Increment

/-! ### Sums along the set of times before a random time -/

section Functionals

variable {W : ι → Ω → E →L[ℝ] ℝ}

omit [CompleteSpace E] in
/-- A sum over the points of `G` before `ρ` as a sum over `G` of indicators. -/
private theorem sum_filter_apply_sub_eq (W : ι → Ω → E →L[ℝ] ℝ) (Y : ι → Ω → E) (G : Finset ι)
    (ρ : Ω → WithTop ι) (ω : Ω) :
    ∑ s ∈ G with WithTop.some s < ρ ω, W s ω (Y (G.gridNext s) ω - Y s ω) =
      ∑ s ∈ G, {ω | s < ρ ω}.indicator
        (fun ω ↦ W s ω ((Y (G.gridNext s) - Y s) ω)) ω := by
  simp only [Finset.sum_filter, Set.indicator_apply, Set.mem_ofPred_eq, Pi.sub_apply]

omit [CompleteSpace E] in
private theorem integrable_apply_sub (hY : ∀ s ∈ G, Integrable (Y s) P)
    (hW : ∀ s ∈ G, AEStronglyMeasurable (W s) P) (hW1 : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖W s ω‖ ≤ 1)
    {s : ι} (hs : s ∈ G) :
    Integrable (fun ω ↦ W s ω ((Y (G.gridNext s) - Y s) ω)) P :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left 1 (hW s hs) (hW1 s hs)
    ((hY _ (Finset.gridNext_mem hs)).sub (hY s hs))

omit [CompleteSpace E] in
/-- The sum over the points `s` of `G` before `ρ` of the increments `Y s⁺ - Y s` of an integrable
process, paired with functionals of norm at most `1`, is integrable. -/
theorem integrable_sum_filter_apply_sub (hY : ∀ s ∈ G, Integrable (Y s) P)
    (hρ : ∀ s ∈ G, MeasurableSet {ω | s < ρ ω}) (hW : ∀ s ∈ G, AEStronglyMeasurable (W s) P)
    (hW1 : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖W s ω‖ ≤ 1) :
    Integrable
      (fun ω ↦ ∑ s ∈ G with WithTop.some s < ρ ω, W s ω (Y (G.gridNext s) ω - Y s ω)) P := by
  simp_rw [sum_filter_apply_sub_eq W Y G ρ]
  exact integrable_finsetSum _ fun s hs ↦
    (integrable_apply_sub hY hW hW1 hs).indicator (hρ s hs)

omit [CompleteSpace E] in
/-- The expectation of the sum over the points `s` of `G` before `ρ`, as a sum over `G` of
expectations of increments paired with the functionals `1_{s < ρ} W s`. -/
private theorem integral_sum_filter_apply_sub_eq_sum (hY : ∀ s ∈ G, Integrable (Y s) P)
    (hρ : ∀ s ∈ G, MeasurableSet {ω | s < ρ ω}) (hW : ∀ s ∈ G, AEStronglyMeasurable (W s) P)
    (hW1 : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖W s ω‖ ≤ 1) :
    ∫ ω, ∑ s ∈ G with WithTop.some s < ρ ω, W s ω (Y (G.gridNext s) ω - Y s ω) ∂P =
      ∑ s ∈ G, ∫ ω, {ω | s < ρ ω}.indicator (W s) ω (Y (G.gridNext s) ω - Y s ω) ∂P := by
  simp_rw [sum_filter_apply_sub_eq W Y G ρ]
  rw [integral_finsetSum _ fun s hs ↦ (integrable_apply_sub hY hW hW1 hs).indicator (hρ s hs)]
  refine Finset.sum_congr rfl fun s _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases h : s < ρ ω <;> simp [h]

variable [SigmaFiniteFiltration P 𝓕]

/-- In the expectation of the sum over the points `s` of `G` before a stopping time `ρ` of the
increments `Y s⁺ - Y s` paired with functionals `W s` known at time `s`, the increments can be
replaced by their conditional expectations given `𝓕 s`. -/
theorem integral_sum_filter_apply_sub (hY : ∀ s ∈ G, Integrable (Y s) P)
    (hρ : IsStoppingTime 𝓕 ρ) (hW : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (W s))
    (hW1 : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖W s ω‖ ≤ 1) :
    ∫ ω, ∑ s ∈ G with WithTop.some s < ρ ω, W s ω (Y (G.gridNext s) ω - Y s ω) ∂P =
      ∑ s ∈ G, ∫ ω in {ω | s < ρ ω}, W s ω (P[Y (G.gridNext s) - Y s | 𝓕 s] ω) ∂P := by
  have hρ' (s : ι) := 𝓕.le s _ (hρ.measurableSet_gt s)
  rw [integral_sum_filter_apply_sub_eq_sum hY (fun s _ ↦ hρ' s)
    (fun s hs ↦ ((hW s hs).mono (𝓕.le s)).aestronglyMeasurable) hW1]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_apply_sub_eq_integral_apply_condExp (hY _ (Finset.gridNext_mem hs)) (hY s hs)
    ((hW s hs).indicator (hρ.measurableSet_gt s))
    ((hW1 s hs).mono fun ω h ↦ (norm_indicator_le_norm_self _ _).trans h),
    ← integral_indicator (hρ' s)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases h : s < ρ ω <;> simp [h]

/-- The expectation of the sum over the points `s` of `G` before a stopping time `ρ` of the
increments `Y s⁺ - Y s`, paired with functionals of norm at most `1` known at time `s`, is at most
the mean variation of `Y` before `ρ`. -/
theorem integral_sum_filter_apply_sub_le (hY : ∀ s ∈ G, Integrable (Y s) P)
    (hρ : IsStoppingTime 𝓕 ρ) (hW : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (W s))
    (hW1 : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖W s ω‖ ≤ 1) :
    ∫ ω, ∑ s ∈ G with WithTop.some s < ρ ω, W s ω (Y (G.gridNext s) ω - Y s ω) ∂P ≤
      stoppedMeanVariation Y 𝓕 P G ρ := by
  have hρ' (s : ι) := 𝓕.le s _ (hρ.measurableSet_gt s)
  rw [integral_sum_filter_apply_sub_eq_sum hY (fun s _ ↦ hρ' s)
    (fun s hs ↦ ((hW s hs).mono (𝓕.le s)).aestronglyMeasurable) hW1]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rw [← integral_indicator (hρ' s)]
  refine integral_apply_sub_le_integral_indicator_norm_condExp (hY _ (Finset.gridNext_mem hs))
    (hY s hs) (hρ' s) ((hW s hs).indicator (hρ.measurableSet_gt s)) ((hW1 s hs).mono fun ω hω ↦ ?_)
  by_cases h : s < ρ ω <;> simp [h, hω]

end Functionals

/-! ### The mean variation bound -/

section Bound

variable [OrderBot ι]

omit [CompleteSpace E] in
/-- On each path, the elementary integral against `Y^ρ` differs from the sum along `G` before `ρ` by
one term at most: the one of the interval `(s, s⁺]` with `s < ρ < s⁺`. -/
private theorem integral_stoppedProcess_le_sum_add (V : SimpleProcess (E →L[ℝ] ℝ) 𝓕)
    (hG : V.endpoints ⊆ G) (hGT : ∀ s ∈ G, s ≤ T)
    (hV : ∀ t ω, ‖V t ω‖ ≤ 1) {ω : Ω} (hY : ∀ t ≤ T, ‖Y t ω‖ ≤ K) :
    (V ●L stoppedProcess Y ρ) T ω ≤
      ∑ s ∈ G with WithTop.some s < ρ ω, V (G.gridNext s) ω (Y (G.gridNext s) ω - Y s ω)
        + 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hY ⊥ bot_le)
  -- a stopped value before `T` is a value of `Y` before `T`
  have hYρ (t : ι) (ht : t ≤ T) : ‖stoppedProcess Y ρ t ω‖ ≤ K := by
    rcases le_total (t : WithTop ι) (ρ ω) with h | h
    · rw [stoppedProcess_eq_of_le h]
      exact hY t ht
    · rw [stoppedProcess_eq_of_ge h]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      rw [← hr] at h ⊢
      exact hY r ((WithTop.coe_le_coe.1 h).trans ht)
  rw [SimpleProcess.integralEval, V.integral_apply_eq_sum_gridNext hG, Finset.sum_filter,
    ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  simp only [ContinuousLinearMap.id_apply]
  have hterm (s : ι) (hs : s ∈ G) (h : ¬ (s < ρ ω ∧ ρ ω < G.gridNext s)) :
      V (G.gridNext s) ω (stoppedProcess Y ρ (min (G.gridNext s) T) ω
        - stoppedProcess Y ρ (min s T) ω)
        - (if s < ρ ω then V (G.gridNext s) ω (Y (G.gridNext s) ω - Y s ω) else 0) = 0 := by
    rw [min_eq_left (hGT s hs), min_eq_left (hGT _ (Finset.gridNext_mem hs))]
    split_ifs with hsρ
    · rw [stoppedProcess_eq_of_le hsρ.le, stoppedProcess_eq_of_le (not_lt.1 fun h' ↦ h ⟨hsρ, h'⟩),
        sub_self]
    · have hsρ := not_lt.1 hsρ
      rw [stoppedProcess_eq_of_ge hsρ,
        stoppedProcess_eq_of_ge (hsρ.trans (WithTop.coe_le_coe.2 (G.le_gridNext s)))]
      simp
  by_cases h : ∃ s ∈ G, s < ρ ω ∧ ρ ω < G.gridNext s
  swap
  · rw [Finset.sum_eq_zero fun s hs ↦ hterm s hs fun h' ↦ h ⟨s, hs, h'⟩]
    positivity
  obtain ⟨s, hs, hsρ, hρs⟩ := h
  rw [Finset.sum_eq_single_of_mem s hs fun t ht hts ↦ hterm t ht fun h' ↦ ?_]
  · rw [min_eq_left (hGT s hs), min_eq_left (hGT _ (Finset.gridNext_mem hs)), ite_eq_left hsρ,
      stoppedProcess_eq_of_le hsρ.le, ← map_sub, sub_sub_sub_cancel_right]
    have hnorm := (V (G.gridNext s) ω).le_of_opNorm_le_of_le (hV _ ω)
      (norm_sub_le_of_le (hYρ _ (hGT _ (Finset.gridNext_mem hs)))
        (hY _ (hGT _ (Finset.gridNext_mem hs))))
    linarith [Real.le_norm_self (V (G.gridNext s) ω
      (stoppedProcess Y ρ (G.gridNext s) ω - Y (G.gridNext s) ω))]
  · -- two intervals `(s, s⁺]` and `(t, t⁺]` cannot both contain `ρ`
    rcases lt_or_gt_of_ne hts with hlt | hlt
    · exact (h'.2.trans_le (WithTop.coe_le_coe.2 (Finset.gridNext_le hs hlt))).not_gt hsρ
    · exact (hρs.trans_le (WithTop.coe_le_coe.2 (Finset.gridNext_le ht hlt))).not_gt h'.1

variable [IsFiniteMeasure P]

/-- **The mean variation bound** (Beiglböck–Siorpaes, Lemma 3.2). Let `Y` be bounded by `K` on
`[⊥, T]` and let `V` be a simple process with values in the unit ball of the dual, whose intervals
have their endpoints in the finite set `G ⊆ [⊥, T]`. Then `E[(V ●L Y^ρ) T]` is at most the mean
variation of `Y` along `G` before the stopping time `ρ`, plus `2 K P(Ω)`. -/
theorem integral_integral_stoppedProcess_le (hY : ∀ s ∈ G, AEStronglyMeasurable (Y s) P)
    (hYK : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Y t ω‖ ≤ K) (hρ : IsStoppingTime 𝓕 ρ)
    (V : SimpleProcess (E →L[ℝ] ℝ) 𝓕) (hG : V.endpoints ⊆ G)
    (hGT : ∀ s ∈ G, s ≤ T) (hV : ∀ t ω, ‖V t ω‖ ≤ 1) :
    ∫ ω, (V ●L stoppedProcess Y ρ) T ω ∂P ≤
      stoppedMeanVariation Y 𝓕 P G ρ + 2 * K * P.real Set.univ := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [stoppedMeanVariation_def]
  have : NeZero P := ⟨hP⟩
  have hK : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := hYK.exists
    exact (norm_nonneg _).trans (hω ⊥ bot_le)
  by_cases hint : Integrable ((V ●L stoppedProcess Y ρ) T) P
  swap
  · rw [integral_undef hint]
    exact add_nonneg stoppedMeanVariation_nonneg (by positivity)
  have hY_int (s : ι) (hs : s ∈ G) : Integrable (Y s) P :=
    .of_bound (hY s hs) K (hYK.mono fun ω h ↦ h s (hGT s hs))
  have hW (s : ι) (_ : s ∈ G) := V.stronglyMeasurable_apply_gridNext hG s
  have hW1 (s : ι) (_ : s ∈ G) : ∀ᵐ ω ∂P, ‖V (G.gridNext s) ω‖ ≤ 1 := ae_of_all _ (hV _)
  have hsum := integrable_sum_filter_apply_sub hY_int (fun s _ ↦ 𝓕.le s _ (hρ.measurableSet_gt s))
    (fun s hs ↦ ((hW s hs).mono (𝓕.le s)).aestronglyMeasurable) hW1
  calc ∫ ω, (V ●L stoppedProcess Y ρ) T ω ∂P
      ≤ ∫ ω, (∑ s ∈ G with WithTop.some s < ρ ω,
          V (G.gridNext s) ω (Y (G.gridNext s) ω - Y s ω) + 2 * K) ∂P :=
        integral_mono_ae hint (hsum.add (integrable_const _)) (hYK.mono fun ω h ↦
          integral_stoppedProcess_le_sum_add V hG hGT hV h)
    _ ≤ stoppedMeanVariation Y 𝓕 P G ρ + 2 * K * P.real Set.univ := by
        rw [integral_add hsum (integrable_const _), integral_const, smul_eq_mul,
          mul_comm (P.real _)]
        gcongr
        exact integral_sum_filter_apply_sub_le hY_int hρ hW hW1

end Bound

/-! ### Refining the set of times -/

section Refine

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- On each path, the increment of `Y` between two points `a ≤ b` of `G` differs from the sum of the
increments along `G` before `ρ` only if `ρ` is in `(a, b)` and is followed by a point of `G` before
`b`. -/
private theorem norm_indicator_sub_sum_indicator_le {ω : Ω} (hY : ∀ s ∈ G, ‖Y s ω‖ ≤ K) {a b : ι}
    (ha : a ∈ G) (hb : b ∈ G) (hab : a ≤ b) :
    ‖({ω | a < ρ ω}.indicator (Y b - Y a) -
        ∑ s ∈ G with a ≤ s ∧ s < b, {ω | s < ρ ω}.indicator (Y (G.gridNext s) - Y s)) ω‖ ≤
      {ω | a < ρ ω ∧ ∃ u ∈ G, ρ ω ≤ u ∧ u < b}.indicator (fun _ ↦ 2 * K) ω := by
  have hK : 0 ≤ 2 * K := mul_nonneg zero_le_two ((norm_nonneg _).trans (hY a ha))
  obtain ⟨z, hzG, hzb, hz, hza, hsum⟩ :=
    Finset.exists_sum_filter_gridNext_sub_eq (fun s ↦ Y s ω) ha hb hab (ρ ω)
  simp only [Pi.sub_apply, Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq, hsum]
  by_cases haρ : a < ρ ω
  · rw [ite_eq_left haρ, sub_sub_sub_cancel_right]
    rcases eq_or_ne z b with rfl | hne
    · rw [sub_self, norm_zero]
      split_ifs <;> simp [hK]
    · rw [ite_eq_left ⟨haρ, z, hzG, hz.resolve_left hne, hzb.lt_of_ne hne⟩, two_mul]
      exact norm_sub_le_of_le (hY b hb) (hY z hzG)
  · simp [haρ, hza (not_lt.1 haρ)]

variable [IsFiniteMeasure P]

/-- The increment of `Y` between two points `a ≤ b` of `G`, compared with the increments along `G`:
an increment of `Y` is lost only on the event that `ρ` is followed by a point of `G` before `b`. -/
private theorem setIntegral_norm_condExp_sub_le (hY : ∀ s ∈ G, Integrable (Y s) P)
    (hYK : ∀ s ∈ G, ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ K) (hρ : IsStoppingTime 𝓕 ρ) {a b : ι} (ha : a ∈ G)
    (hb : b ∈ G) (hab : a ≤ b) :
    ∫ ω in {ω | a < ρ ω}, ‖P[Y b - Y a | 𝓕 a] ω‖ ∂P ≤
      ∑ s ∈ G with a ≤ s ∧ s < b,
        ∫ ω in {ω | s < ρ ω}, ‖P[Y (G.gridNext s) - Y s | 𝓕 s] ω‖ ∂P +
      2 * K * P.real {ω | a < ρ ω ∧ ∃ u ∈ G, ρ ω ≤ u ∧ u < b} := by
  have hinc (s : ι) (hs : s ∈ G) := (hY _ (Finset.gridNext_mem hs)).sub (hY s hs)
  have hρ' (s : ι) := hρ.measurableSet_gt s
  set S := {s ∈ G | a ≤ s ∧ s < b}
  have hSG {s : ι} (hs : s ∈ S) : s ∈ G := (Finset.mem_filter.1 hs).1
  set A : Set Ω := {ω | a < ρ ω ∧ ∃ u ∈ G, ρ ω ≤ u ∧ u < b}
  have hA : MeasurableSet A := hρ.measurableSet_lt_and_exists_le G a b
  -- `g s` is the increment along `G` at `s`, counted before `ρ`, and `h` is the lost increment
  set g : ι → Ω → E := fun s ↦ {ω | s < ρ ω}.indicator (Y (G.gridNext s) - Y s)
  set h : Ω → E := {ω | a < ρ ω}.indicator (Y b - Y a) - ∑ s ∈ S, g s
  have hg (s : ι) (hs : s ∈ S) : Integrable (g s) P :=
    (hinc s (hSG hs)).indicator (𝓕.le s _ (hρ' s))
  have hab_int : Integrable (Y b - Y a) P := (hY b hb).sub (hY a ha)
  have hh : Integrable h P :=
    (hab_int.indicator (𝓕.le a _ (hρ' a))).sub (integrable_finsetSum' _ hg)
  have hhA : ∀ᵐ ω ∂P, ‖h ω‖ ≤ A.indicator (fun _ ↦ 2 * K) ω :=
    ((Filter.eventually_all_finset G).2 hYK).mono fun ω hω ↦
      norm_indicator_sub_sum_indicator_le hω ha hb hab
  have hg_le (s : ι) (hs : s ∈ S) : ∫ ω, ‖P[g s | 𝓕 a] ω‖ ∂P ≤
      ∫ ω in {ω | s < ρ ω}, ‖P[Y (G.gridNext s) - Y s | 𝓕 s] ω‖ ∂P :=
    (integral_norm_condExp_mono (𝓕.mono (Finset.mem_filter.1 hs).2.1) (𝓕.le s) _).trans_eq
      (integral_norm_condExp_indicator (𝓕.le s) (hinc s (hSG hs)) (hρ' s))
  calc ∫ ω in {ω | a < ρ ω}, ‖P[Y b - Y a | 𝓕 a] ω‖ ∂P
      = ∫ ω, ‖P[∑ s ∈ S, g s + h | 𝓕 a] ω‖ ∂P := by
        rw [← integral_norm_condExp_indicator (𝓕.le a) hab_int (hρ' a), add_sub_cancel]
    _ ≤ ∫ ω, (∑ s ∈ S, ‖P[g s | 𝓕 a] ω‖ + ‖P[h | 𝓕 a] ω‖) ∂P := by
        refine integral_mono_ae integrable_condExp.norm ((integrable_finsetSum _
          fun _ _ ↦ integrable_condExp.norm).add integrable_condExp.norm) ?_
        filter_upwards [condExp_add (integrable_finsetSum' S hg) hh (𝓕 a),
          condExp_finsetSum hg (𝓕 a)] with ω h1 h2
        rw [h1, Pi.add_apply, h2, Finset.sum_apply]
        exact norm_add_le_of_le (norm_sum_le _ _) le_rfl
    _ = ∑ s ∈ S, ∫ ω, ‖P[g s | 𝓕 a] ω‖ ∂P + ∫ ω, ‖P[h | 𝓕 a] ω‖ ∂P := by
        rw [integral_add (integrable_finsetSum _ fun _ _ ↦ integrable_condExp.norm)
          integrable_condExp.norm, integral_finsetSum _ fun _ _ ↦ integrable_condExp.norm]
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum hg_le) ((integral_norm_condExp_le h).trans ?_)
        refine (integral_mono_ae hh.norm ((integrable_const _).indicator hA) hhA).trans_eq ?_
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]

/-- **Refining the set of times.** For a process `Y` bounded by `K` and finite sets of times
`G ⊆ G'`, the mean variation of `Y` along `G` before a stopping time is at most its mean variation
along `G'`, plus `2 K P(Ω)`. -/
theorem stoppedMeanVariation_le_of_subset (hY : ∀ s ∈ G', AEStronglyMeasurable (Y s) P)
    (hK : 0 ≤ K) (hYK : ∀ s ∈ G', ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ K) (hρ : IsStoppingTime 𝓕 ρ) (hG : G ⊆ G') :
    stoppedMeanVariation Y 𝓕 P G ρ ≤
      stoppedMeanVariation Y 𝓕 P G' ρ + 2 * K * P.real Set.univ := by
  have hY_int (s : ι) (hs : s ∈ G') : Integrable (Y s) P := .of_bound (hY s hs) K (hYK s hs)
  -- the points of `G'` in `[s, s⁺)`, where `s⁺` is the successor of `s` in `G`
  set S : ι → Finset ι := fun s ↦ {t ∈ G' | s ≤ t ∧ t < G.gridNext s}
  -- the event that `ρ` is in `(s, s⁺)` and is followed by a point of `G'` before `s⁺`
  set A : ι → Set Ω := fun s ↦ {ω | s < ρ ω ∧ ∃ u ∈ G', ρ ω ≤ u ∧ u < G.gridNext s}
  have hS : (G : Set ι).PairwiseDisjoint S := by
    refine fun s hs t ht hst ↦ Finset.disjoint_left.2 fun u hu hu' ↦ hst ?_
    grind
  have hA : (G : Set ι).PairwiseDisjoint A := by
    refine fun s hs t ht hst ↦ Set.disjoint_left.2 ?_
    rintro ω ⟨hs1, u, -, hu, hus⟩ ⟨ht1, v, -, hv, hvt⟩
    have h1 := WithTop.coe_lt_coe.1 (hs1.trans_le hv)
    have h2 := WithTop.coe_lt_coe.1 (ht1.trans_le hu)
    grind
  calc stoppedMeanVariation Y 𝓕 P G ρ
      ≤ ∑ s ∈ G, (∑ t ∈ S s, ∫ ω in {ω | t < ρ ω}, ‖P[Y (G'.gridNext t) - Y t | 𝓕 t] ω‖ ∂P
          + 2 * K * P.real (A s)) :=
        Finset.sum_le_sum fun s hs ↦ setIntegral_norm_condExp_sub_le hY_int hYK hρ (hG hs)
          (hG (Finset.gridNext_mem hs)) (G.le_gridNext s)
    _ = ∑ t ∈ G.biUnion S, ∫ ω in {ω | t < ρ ω}, ‖P[Y (G'.gridNext t) - Y t | 𝓕 t] ω‖ ∂P
          + 2 * K * ∑ s ∈ G, P.real (A s) := by
        rw [Finset.sum_add_distrib, Finset.sum_biUnion hS, Finset.mul_sum]
    _ ≤ stoppedMeanVariation Y 𝓕 P G' ρ + 2 * K * P.real Set.univ := by
        refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.2 fun s _ ↦ Finset.filter_subset _ _)
          fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
        gcongr
        exact sum_measureReal_le_measureReal_univ
          (fun s _ ↦ hρ.measurableSet_lt_and_exists_le G' s _) hA

end Refine

end TauCeti
