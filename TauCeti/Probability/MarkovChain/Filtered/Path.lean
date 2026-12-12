/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.Kernel.Condexp
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Future-path laws relative to a filtration

For a chain satisfying `IsMarkovChain ℱ X κ μ`, on any measurable state space, the conditional law
of the entire future `processShift X n`, given `ℱ n`, is the chain started at `X n`.
The future includes the current state as coordinate zero. We give the restricted
pushforward law, its marginal for the single state `k` steps later (in particular the `t`-step
law of a chain started at a fixed state), an event identity, and conditional-expectation
identities for integrable path tests and indicators.

Unlike a statement about the natural history alone, these results retain the
specified filtration. They therefore apply when its additional information is
compatible with the one-step Markov hypothesis, not to arbitrary enlargements.
The measure on the sample space need not be a probability measure: its finiteness follows from
`IsMarkovChain ℱ X κ μ` (`TauCeti.Probability.IsMarkovChain.isFiniteMeasure`).

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.1 and §1.4.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti.Probability.IsMarkovChain

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {κ : Kernel S S} {μ : Measure Ω}
  [IsMarkovKernel κ]

/-- On an event known at time `n`, the future has the Markov-chain law whose initial
measure is the restricted law of the current state. No normalization of that event
is required, so the formula also covers null events. -/
theorem map_processShift_restrict (h : IsMarkovChain ℱ X κ μ) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    (μ.restrict A).map (processShift X n) =
      markovChainLaw ((μ.restrict A).map (X n)) κ := by
  have := h.isFiniteMeasure
  let Y : ℕ → Ω → S := fun k => X (n + k)
  have hshift : Monotone (fun k : ℕ ↦ n + k) := fun _ _ hkl ↦ Nat.add_le_add_left hkl n
  let 𝒢 : Filtration ℕ mΩ := ℱ.comp hshift
  -- On the event `A`, the shifted process is a chain for the shifted filtration.
  have hg : IsMarkovChain 𝒢 Y κ (μ.restrict A) := by
    refine ⟨h.adapted.comp _, fun k f hf hb => ?_⟩
    dsimp only [𝒢]
    rw [Filtration.comp_apply]
    obtain ⟨C, hC⟩ := hb
    have hi : Integrable (fun ω => f (X (n + k + 1) ω)) μ :=
      ⟨(hf.comp h.adapted.measurable).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω => hC _)⟩
    have hr := condExp_restrict_ae_eq_restrict (ℱ.le (n + k))
      (ℱ.mono (Nat.le_add_right n k) _ hA) hi
    simpa only [Y, Nat.add_assoc] using
      hr.trans (ae_restrict_of_ae (h.condExp_eq (n + k) f hf ⟨C, hC⟩))
  have hlaw := (hasLaw_markovChainLaw_iff ((μ.restrict A).map (Y 0)) κ
    fun k => h.adapted.measurable.aemeasurable).2 ⟨rfl, hg.map_prefix_succ_eq_compProd⟩
  have hp : (fun ω k => Y k ω) = processShift X n := by
    ext ω k
    simp only [Y, processShift_apply]
  simpa only [hp, Y, Nat.add_zero] using hlaw.map_eq

/-- On an event known at time `n`, the restricted law of the state `k` steps later is the
`k`-step kernel applied to the restricted law of the current state. As in
`map_processShift_restrict`, the event need not be normalized. -/
theorem map_restrict_add (h : IsMarkovChain ℱ X κ μ) (n k : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    (μ.restrict A).map (X (n + k)) = (κ ^ k) ∘ₘ (μ.restrict A).map (X n) := by
  have hshift := measurable_processShift (fun _ => h.adapted.measurable) (m := n)
  rw [← Measure.markovChainLaw_map_eval, ← h.map_processShift_restrict n hA,
    Measure.map_map (measurable_pi_apply k) hshift]
  simp only [Function.comp_def, processShift_apply]

/-- Under a probability measure, a chain started almost surely at the state `x` has the `t`-step
law `(κ ^ t) x` at time `t`. -/
theorem map_eq_pow_apply [IsProbabilityMeasure μ] (h : IsMarkovChain ℱ X κ μ) {x : S}
    (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ) :
    μ.map (X t) = (κ ^ t) x := by
  have h0 : μ.map (X 0) = Measure.dirac x := by
    rw [Measure.map_congr h₀, Measure.map_const, measure_univ, one_smul]
  simpa only [Measure.restrict_univ, zero_add, h0, Measure.dirac_bind (Kernel.measurable _)]
    using h.map_restrict_add 0 t MeasurableSet.univ

/-- The joint event identity for information available at time `n` and a measurable
future-path event. The path-law kernel is evaluated at the current state. -/
theorem measure_inter_processShift_preimage (h : IsMarkovChain ℱ X κ μ) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A)
    {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    μ (A ∩ processShift X n ⁻¹' B) =
      ∫⁻ ω in A, κ.markovChainKernel (X n ω) B ∂μ := by
  have hshift := measurable_processShift (fun _ => h.adapted.measurable) (m := n)
  apply (μ.map_restrict_apply_eq_comp_iff_measure_inter hB
    h.adapted.measurable.aemeasurable hshift.aemeasurable).mp
  rw [h.map_processShift_restrict n hA, Measure.markovChainLaw_eq_comp]

/-- The conditional expectation of a function integrable under the law of the whole future,
relative to the filtration in the Markov hypothesis. -/
theorem condExp_processShift (h : IsMarkovChain ℱ X κ μ) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (ℕ → S) → E} (hf : Integrable f (μ.map (processShift X n))) :
    μ[fun ω => f (processShift X n ω) | ℱ n] =ᵐ[μ]
      fun ω => ∫ w, f w ∂κ.markovChainKernel (X n ω) := by
  have := h.isFiniteMeasure
  have hshift := measurable_processShift (fun _ => h.adapted.measurable) (m := n)
  refine μ.condExp_ae_eq_integral_of_map_restrict_eq_comp (ℱ.le n)
    ⟨X n, h.adapted n, ae_eq_refl _⟩ hshift.aemeasurable ?_ hf
  intro A hA
  simpa only [Measure.markovChainLaw_eq_comp] using h.map_processShift_restrict n hA

/-- Conditional probabilities of measurable future-path events, relative to the
specified filtration. -/
theorem condExp_indicator_processShift (h : IsMarkovChain ℱ X κ μ) (n : ℕ)
    {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    μ[(processShift X n ⁻¹' B).indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω => (κ.markovChainKernel (X n ω)).real B := by
  have := h.isFiniteMeasure
  have hi : Integrable (B.indicator (fun _ => (1 : ℝ))) (μ.map (processShift X n)) :=
    (integrable_const (1 : ℝ)).indicator hB
  simpa only [← Set.indicator_comp_right, Function.comp_def,
    integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one] using
    h.condExp_processShift n hi

end TauCeti.Probability.IsMarkovChain
