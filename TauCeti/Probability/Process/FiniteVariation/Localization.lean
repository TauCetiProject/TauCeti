/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.BorelCantelli
public import TauCeti.Probability.Process.FiniteVariation
import TauCeti.Probability.Process.LevelLocalizer
import TauCeti.Topology.EMetricSpace.BoundedVariation.LeftApproximation

/-!
# Localization of the variation of a process

Let `X` be a strongly adapted process of finite variation (`TauCeti.HasFiniteVariation`). It has
*locally integrable variation* when the total variations of the paths of the processes
`1_{τₙ > ⊥} X^{τₙ}` have finite integrals, for some localizing sequence `(τₙ)`. This file gives the
natural localizing sequence for this condition, the first times at which the variation of the path
reaches the levels `n`, and a criterion on the jumps of `X`.

Let `σ` be the first time at which the variation reaches the level `n`. Strictly before `σ` the
variation is less than `n`, so up to every time `t ≤ σ` it is at most `n` plus the size of the jump
at `σ`. So if the jumps of `X` are bounded by one random variable with finite integral, for instance
by a constant on a finite measure space, then `X` has locally integrable variation.

The constant `n` need not be integrable. It suffices that the measure is σ-finite on the initial
σ-algebra `𝓕 ⊥`: one then localizes also on events of `𝓕 ⊥` of finite measure.

The filtration is otherwise arbitrary. The time set of the statements on the first times at which
the variation reaches a level is a conditionally complete linear order with a least element and a
second-countable order topology. It can have gaps and a greatest element. At a time which has a
predecessor, the jump is the increment from the predecessor. The values are in an extended
pseudometric space. In the criterion on the jumps it is complete, which gives the left limits, and
has a distinguished point `0`.

## Main statements

* `ProbabilityTheory.IsLocalizingSequence.locally_lintegral_eVariationOn_lt_top_of_le`: a process
  has locally integrable variation if, along a localizing sequence, its variation is bounded by
  finite constants plus random variables with finite integrals.
* `TauCeti.HasFiniteVariation.isRightContinuous_eVariationOn_Iic`: the variation up to time `t` is
  right-continuous in `t`.
* `MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_eVariationOn`: the first times at
  which the variation reaches the levels `n` form a localizing sequence.
* `MeasureTheory.StronglyAdapted.locally_lintegral_eVariationOn_lt_top_of_jump_le`: jumps bounded by
  a random variable with finite integral give a locally integrable variation.

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3 and §4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.

## Provenance

That bounded jumps give a locally integrable variation is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/Semimartingale/Special.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy Degenne,
declaration `HasFiniteVariation.hasLocallyIntegrableVariation_of_jump_le`. No code was copied. The
proof here stops `X` itself at the levels of its variation, which avoids the diagonal extraction of
localizing sequences used there and the conditions on the filtration that it needs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `P` be σ-finite on the initial σ-algebra. If, along a localizing sequence, the total
variation of the stopped process is almost surely at most a finite constant plus a random variable
with finite integral, then the process has locally integrable variation. The constants need not be
integrable. -/
theorem ProbabilityTheory.IsLocalizingSequence.locally_lintegral_eVariationOn_lt_top_of_le
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {𝓕 : Filtration ι mΩ}
    [SigmaFinite (P.trim (𝓕.le ⊥))] [TopologicalSpace E] [WeakPseudoEMetricSpace E] [Zero E]
    {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence 𝓕 τ P) {X : ι → Ω → E} {r : ℕ → ℝ≥0∞}
    (hr : ∀ n, r n ≠ ∞) {C : ℕ → Ω → ℝ≥0∞} (hC : ∀ n, ∫⁻ ω, C n ω ∂P < ∞)
    (hle : ∀ n, ∀ᵐ ω ∂P, eVariationOn (stopIndicator (τ n) X · ω) univ ≤ r n + C n ω) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P := by
  -- Localize on events of the initial σ-algebra of finite measure.
  set S := spanningSets (P.trim (𝓕.le ⊥))
  have hS (n : ℕ) : MeasurableSet[𝓕 ⊥] (S n) := measurableSet_spanningSets _ n
  refine hτ.locally_of_indicator hS (monotone_spanningSets _)
    (.of_forall (eventually_mem_spanningSets _)) fun n ↦ ?_
  have hle' : ∀ᵐ ω ∂P, eVariationOn (fun t ↦ (S n).indicator (stopIndicator (τ n) X t) ω) univ ≤
      (S n).indicator (fun _ ↦ r n) ω + C n ω := by
    filter_upwards [hle n] with ω h
    by_cases hω : ω ∈ S n
    · simpa only [indicator_of_mem hω] using h
    · simp only [indicator_of_notMem hω]
      exact (eVariationOn.constant_on (by simp)).trans_le zero_le
  refine (lintegral_mono_ae hle').trans_lt ?_
  rw [lintegral_add_left (measurable_const.indicator (𝓕.le ⊥ _ (hS n))),
    lintegral_indicator_const (𝓕.le ⊥ _ (hS n))]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (hr n).lt_top (measure_spanningSets_trim_lt_top (𝓕.le ⊥) P n), hC n⟩

/-- For a process of finite variation, the variation of a path up to time `t` is right-continuous
in `t`. -/
theorem TauCeti.HasFiniteVariation.isRightContinuous_eVariationOn_Iic [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [PseudoEMetricSpace E] {X : ι → Ω → E}
    (hv : HasFiniteVariation X) (ω : Ω) :
    IsRightContinuous fun t ↦ eVariationOn (X · ω) (Iic t) := by
  have heq (t : ι) : eVariationOn (X · ω) (Iic t) =
      ENNReal.ofReal (TauCeti.variationProcess X ⊥ t ω) := by
    simpa [Icc_bot] using
      (hv.locallyBoundedVariationOn ω).eVariationOn_Icc_eq_ofReal_variationProcess_sub ⊥ ⊥ t
  simpa only [heq, Function.comp_def] using
    ((hv.variationProcess ⊥).isRightContinuous ω).continuous_comp ENNReal.continuous_ofReal

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [PseudoEMetricSpace E] {X : ι → Ω → E}

/-- For a strongly adapted process of finite variation, the first times at which the variation of
the path reaches the levels `n` form a localizing sequence. No condition on the filtration is
needed. -/
theorem MeasureTheory.StronglyAdapted.isLocalizingSequence_leastGE_eVariationOn
    (hX : StronglyAdapted 𝓕 X) (hv : HasFiniteVariation X) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun n : ℕ ↦ leastGE (fun t ω ↦ eVariationOn (X · ω) (Iic t)) n) P := by
  refine Adapted.isLocalizingSequence_hittingAfter_Ici
    (A := fun t ω ↦ eVariationOn (X · ω) (Iic t)) (fun t ↦ ?_)
    (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.1
      (hv.isRightContinuous_eVariationOn_Iic ω))
    (fun ω s t hst ↦ eVariationOn.mono _ (Iic_subset_Iic.2 hst)) P
    (.of_forall fun ω t ↦ ?_) ENNReal.tendsto_nat_nhds_top Nat.mono_cast ⊥
  · simpa only [Icc_bot] using (hX.eVariationOn_Icc (a := ⊥)
      (fun ω ↦ (hv.isRightContinuous ω).isRightContinuousOn) t).measurable
  · simpa [Icc_bot, BoundedVariationOn] using
      hv.locallyBoundedVariationOn ω ⊥ t (mem_univ _) (mem_univ _)

/-- Let `X` be a strongly adapted process of finite variation, with values in a complete extended
pseudometric space with a distinguished point `0`, and let `P` be σ-finite on the initial
σ-algebra. If the jumps of `X` are almost surely bounded by a random variable with finite integral,
for instance by a constant when `P` is finite, then `X` has locally integrable variation. The jump
at a time `t` is the distance to the left limit at `t`, or to the value at the predecessor of `t` if
there is one. No other condition on the filtration is needed. -/
theorem MeasureTheory.StronglyAdapted.locally_lintegral_eVariationOn_lt_top_of_jump_le
    [Zero E] [CompleteSpace E] [SigmaFinite (P.trim (𝓕.le ⊥))] (hX : StronglyAdapted 𝓕 X)
    (hv : HasFiniteVariation X) {ξ : Ω → ℝ≥0∞} (hξ : ∫⁻ ω, ξ ω ∂P < ∞)
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → edist (X t ω) (X s ω) ≤ ξ ω)
    (hlim : ∀ᵐ ω ∂P, ∀ t, edist (X t ω) (Function.leftLim (X · ω) t) ≤ ξ ω) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P := by
  refine (hX.isLocalizingSequence_leastGE_eVariationOn hv P)
    |>.locally_lintegral_eVariationOn_lt_top_of_le ENNReal.natCast_ne_top (fun _ ↦ hξ) fun n ↦ ?_
  filter_upwards [hcov, hlim] with ω hcov hlim
  refine (eVariationOn_stopIndicator_univ_le_biSup _ _ ω).trans (iSup₂_le fun t ht ↦ ?_)
  exact eVariationOn.Iic_le_add_of_tendsto_nhdsLT
    (fun y hy ↦ (not_le.1 (Function.notMem_of_lt_hittingAfter bot_le
      ((WithTop.coe_lt_coe.2 hy).trans_le ht))).le)
    (fun y hy ↦ (edist_comm _ _).trans_le (hcov y t hy))
    ((hv.isCadlag ω).tendsto_nhdsLT_leftLim t) ((edist_comm _ _).trans_le (hlim t))
