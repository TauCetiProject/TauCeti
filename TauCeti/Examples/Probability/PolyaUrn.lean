/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Sigma
public import TauCeti.Probability.PolyaUrn.TwoColours
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Ergodic.StationaryFrequency
import TauCeti.Probability.Exchangeability.Stationary
import TauCeti.Probability.PolyaUrn.Frequency

/-!
# Pólya urns with two colours: the rule of succession and a uniform limit

Worked checks for the two-colour Pólya urn. For coin flips whose bias is uniform on `[0, 1]`,
Laplace's rule of succession says that after `n` heads in `n` flips the next `m` flips are all heads
with probability `(n + 1) / (n + m + 1)`. The urn started with one ball of each colour has a uniform
limit proportion. The draws are not independent: with initial weights `1` and `2`, the first two
draws both have the first colour with probability `1 / 6`, while each has it with probability
`1 / 3`. For the urn started with one ball of each colour, the event that the upper limiting
frequency of a colour is at most `1 / 2` is exchangeable and has probability `1 / 2`, so the
Hewitt–Savage zero-one law does not extend from i.i.d. to exchangeable sequences.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset unitInterval

namespace TauCeti.Examples.PolyaUrn

open TauCeti.Probability

/-- If the colour `false` has weight `1`, the first `m` draws are all `true` with probability
`a true / (a true + m)`. -/
theorem polyaWordProb_const_true {a : Bool → ℝ} (ht : 0 < a true) (hf : a false = 1) (m : ℕ) :
    polyaWordProb a (fun _ : Fin m => true) = a true / (a true + m) := by
  induction m with
  | zero => simp [ht.ne']
  | succ m ih =>
    have hword : (fun _ : Fin (m + 1) => true) = Fin.snoc (fun _ : Fin m => true) true := by
      ext i
      cases i using Fin.lastCases <;> simp
    rw [hword, polyaWordProb_snoc, ih, Fintype.sum_bool, hf]
    simp only [filter_true, card_univ, Fintype.card_fin]
    push_cast
    have : a true + m ≠ 0 := by positivity
    have : a true + 1 + m ≠ 0 := by positivity
    field_simp
    ring

/-- Laplace's rule of succession for a uniform bias: given `n` heads in the first `n` flips, the
next `m` flips are all heads with probability `(n + 1) / (n + m + 1)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) {Θ : Ω → I}
    (hlaw : μ.map (fun ω => (Θ ω : ℝ)) = uniformMeasure 0 1)
    (hc : ConditionallyIIDWith μ X fun ω => coinKernel (Θ ω)) (n m : ℕ) :
    (μ[|{ω | ∀ i : Fin n, X i ω = true}]).real {ω | ∀ i : Fin m, X (n + i) ω = true} =
      (n + 1) / (n + m + 1) := by
  have h : IsPolyaUrn μ X fun _ => 1 :=
    isPolyaUrn_of_conditionallyIIDWith_coinKernel (fun _ => one_pos) hX
      (hlaw.trans betaMeasure_one_one.symm) hc
  rw [(h.cond_prefix fun _ : Fin n => true).word m fun _ => true,
    polyaWordProb_const_true (by positivity) (by simp)]
  simp only [card_univ, Fintype.card_fin, filter_true]
  ring

/-- The proportion of one colour in the urn started with one ball of each of two colours has a
uniform limit. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (h : IsPolyaUrn μ X fun _ => 1) :
    ∃ Θ : Ω → I, μ.map (fun ω => (Θ ω : ℝ)) = uniformMeasure 0 1 ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => urnProportion (fun _ => 1) X true n ω) atTop (𝓝 (Θ ω : ℝ)) := by
  obtain ⟨Θ, -, hlim, -, hlaw, -⟩ := h.exists_tendsto_betaMeasure
  exact ⟨Θ, hlaw.trans betaMeasure_one_one, hlim⟩

/-- The draws of a Pólya urn are not independent: with weights `1` for `true` and `2` for `false`,
each of the first two draws is `true` with probability `1 / 3`, and both are with probability
`1 / 6`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (h : IsPolyaUrn μ X fun b => cond b 1 2) :
    μ.real {ω | X 0 ω = true} = 1 / 3 ∧ μ.real {ω | X 1 ω = true} = 1 / 3 ∧
      μ.real {ω | X 0 ω = true ∧ X 1 ω = true} = 1 / 6 ∧ ¬ IndepFun (X 0) (X 1) μ := by
  have h0 : μ.real {ω | X 0 ω = true} = 1 / 3 := by
    have := h.word 1 fun _ => true
    rw [polyaWordProb_eq] at this
    norm_num [ascPochhammer_succ_eval] at this
    simpa using this
  have h1 : μ.real {ω | X 1 ω = true} = 1 / 3 := by
    have := h.isProbabilityMeasure
    have hid := (Exchangeable.contractable h.exchangeable fun i =>
      (h.measurable i).aemeasurable).identDistrib_coord (i := 1) (j := 0)
        (h.measurable 1).aemeasurable (h.measurable 0).aemeasurable
    rw [← h0, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (hid.measure_mem_eq (measurableSet_singleton true))
  have h01 : μ.real {ω | X 0 ω = true ∧ X 1 ω = true} = 1 / 6 := by
    have := h.word 2 fun _ => true
    rw [polyaWordProb_eq] at this
    norm_num [ascPochhammer_succ_eval] at this
    simpa [Fin.forall_fin_two] using this
  refine ⟨h0, h1, h01, fun hind => ?_⟩
  have hmul : μ.real {ω | X 0 ω = true ∧ X 1 ω = true} =
      μ.real {ω | X 0 ω = true} * μ.real {ω | X 1 ω = true} := by
    simpa only [measureReal_def, ENNReal.toReal_mul, Set.preimage, Set.mem_singleton_iff,
      ← Set.ofPred_and] using congrArg ENNReal.toReal
      (hind.measure_inter_preimage_eq_mul {true} {true} (measurableSet_singleton _)
        (measurableSet_singleton _))
  rw [h0, h1, h01] at hmul
  norm_num at hmul

/-- The frequency of a colour converges almost surely, since the draws are exchangeable and hence
stationary. So the upper limiting frequency in the next example is a limit. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool} {a : Bool → ℝ}
    (h : IsPolyaUrn μ X a) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω = true} : ℝ) / n) atTop
      (𝓝 (limsup (fun n : ℕ => (#{i ∈ range n | X i ω = true} : ℝ) / n) atTop)) := by
  have := h.isProbabilityMeasure
  have hX (i : ℕ) : AEMeasurable (X i) μ := (h.measurable i).aemeasurable
  simpa only [Set.mem_singleton_iff] using
    (h.exchangeable.measurePreserving_shift hX).ae_tendsto_card_filter_mem_div hX
      (measurableSet_singleton true).nullMeasurableSet

/-- The Hewitt–Savage zero-one law needs independence: for the urn started with one ball of each of
two colours, the event that the upper limiting frequency of `true` is at most `1 / 2` is
exchangeable and has probability `1 / 2`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (h : IsPolyaUrn μ X fun _ => 1) :
    let E := {x : ℕ → Bool |
      limsup (fun n : ℕ => (#{i ∈ range n | x i = true} : ℝ) / n) atTop ≤ 1 / 2}
    MeasurableSet[exchangeableSigma Bool] E ∧ (pathLaw μ X).real E = 1 / 2 := by
  refine ⟨invariants_shift_le_exchangeableSigma _ ?_, ?_⟩
  · simpa only [Set.mem_singleton_iff] using (measurableSet_singleton true
      ).measurableSet_invariants_shift_setOf_limsup_card_filter_div_le (1 / 2)
  · have hhalf := h.measureReal_pathLaw_limsup_card_filter_mem_div_le (s := {true})
      ⟨false, by decide⟩ (1 / 2)
    rw [show ({true} : Finset Bool)ᶜ = {false} by decide, sum_singleton, sum_singleton,
      regularizedIncompleteBeta_one_right one_pos (by norm_num) (by norm_num),
      Real.rpow_one] at hhalf
    simpa only [mem_singleton] using hhalf

end TauCeti.Examples.PolyaUrn
