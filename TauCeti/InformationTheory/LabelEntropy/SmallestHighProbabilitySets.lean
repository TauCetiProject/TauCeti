/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy.TypicalSet
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Smallest sets of high probability for a memoryless source

The asymptotic equipartition property bounds the size of a collection containing
a specified positive fraction of the probability of all length-`n` blocks.

## Main results

* `AEMeasurable.eventually_card_ge_of_one_sub_le_sum_blockProbability`: the lower cardinality
  bound under the one-letter product law, with no process and any `δ < 1`.
* `ProbabilityTheory.iIndepFun.eventually_exists_card_le_and_forall_card_ge`: eventually some set
  of probability at least `1 - δ` has cardinality at most `exp (n * (H + ε))`, and every such set
  has cardinality at least `exp (n * (H - ε))`.

Here `H` is the entropy of a single letter, with natural logarithms.

## References

Gallager, *Principles of Digital Communication I*, MIT 6.450, Fall 2006,
Theorem 2.7.3; MacKay, *Information Theory, Inference, and Learning Algorithms*,
Theorem 4.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μ : Measure Ω} {X₀ : Ω → ι} {X : ℕ → Ω → ι} {δ ε : ℝ}

/-- For an almost everywhere measurable label on a finite alphabet with measurable singletons
under a probability measure, every set of words whose product mass is at least `1 - δ` eventually
contains at least `exp (n * (H - ε))` words, for `δ < 1` and `0 < ε`. -/
theorem _root_.AEMeasurable.eventually_card_ge_of_one_sub_le_sum_blockProbability
    [IsProbabilityMeasure μ] (hX₀ : AEMeasurable X₀ μ) (hδ₁ : δ < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset (Fin n → ι), 1 - δ ≤ (∑ x ∈ B, μ.blockProbability X₀ x) →
      exp (n * (labelEntropy μ X₀ - ε)) ≤ (#B : ℝ) := by
  classical
  have hhalf := hX₀.tendsto_sum_blockProbability_typicalSet (half_pos hε)
  have hhalf' := tendsto_const_nhds.eventually_lt hhalf
    (show (1 + δ) / 2 < (1 : ℝ) by linarith)
  have hsmall := (tendsto_const_mul_exp_neg_mul_atTop 1 (half_pos hε)).comp
    tendsto_natCast_atTop_atTop
  have hsmall' := hsmall.eventually_lt tendsto_const_nhds
    (show (0 : ℝ) < (1 - δ) / 2 by linarith)
  filter_upwards [hhalf', hsmall'] with n hnHalf hnSmall
  intro B hB
  simp only [Function.comp_apply, one_mul] at hnSmall
  set T := typicalSet μ X₀ (ε / 2) n with hT
  have hsum : (∑ x ∈ B ∪ T, μ.blockProbability X₀ x) +
      (∑ x ∈ B ∩ T, μ.blockProbability X₀ x) =
      (∑ x ∈ B, μ.blockProbability X₀ x) + ∑ x ∈ T, μ.blockProbability X₀ x :=
    sum_union_inter
  have hmassUnion : (∑ x ∈ B ∪ T, μ.blockProbability X₀ x) ≤ 1 := by
    rw [← hX₀.measureReal_pi_eq_sum_blockProbability]
    exact measureReal_le_one
  have hmassInter : (1 - δ) / 2 ≤ ∑ x ∈ B ∩ T, μ.blockProbability X₀ x := by
    linarith
  have hcount := μ.sum_blockProbability_mul_exp_le_card_of_subset_typicalSet X₀ (ε / 2) n
    (S := B ∩ T) (by
      rw [← hT]
      exact Finset.inter_subset_right)
  calc
    exp (n * (labelEntropy μ X₀ - ε)) =
        exp (-(ε / 2 * n)) * exp (n * (labelEntropy μ X₀ - ε / 2)) := by
      rw [← exp_add]
      congr 1
      ring
    _ ≤ (∑ x ∈ B ∩ T, μ.blockProbability X₀ x) *
        exp (n * (labelEntropy μ X₀ - ε / 2)) :=
      mul_le_mul_of_nonneg_right (hnSmall.le.trans hmassInter) (exp_pos _).le
    _ ≤ (#(B ∩ T) : ℝ) := hcount
    _ ≤ (#B : ℝ) := Nat.cast_le.mpr (card_le_card Finset.inter_subset_left)

/-- For a memoryless source, at sufficiently large block lengths a set of words of
probability at least `1 - δ` can be chosen with at most `exp (n * (H + ε))` words,
and every set of words having that probability has at least
`exp (n * (H - ε))` words, where `H` is the one-letter entropy. -/
theorem _root_.ProbabilityTheory.iIndepFun.eventually_exists_card_le_and_forall_card_ge
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ B : Finset (Fin n → ι),
        (#B : ℝ) ≤ exp (n * (labelEntropy μ (X 0) + ε)) ∧
          1 - δ ≤ μ.real (blockLabel X n ⁻¹' ↑B)) ∧
      (∀ B : Finset (Fin n → ι), 1 - δ ≤ μ.real (blockLabel X n ⁻¹' ↑B) →
        exp (n * (labelEntropy μ (X 0) - ε)) ≤ (#B : ℝ)) := by
  have := hind.isProbabilityMeasure
  have hX₀ := (hid 0).aemeasurable_fst
  have hfull := hX₀.tendsto_sum_blockProbability_typicalSet hε
  have hfull' := tendsto_const_nhds.eventually_lt hfull
    (show 1 - δ < (1 : ℝ) by linarith)
  filter_upwards [hfull', hX₀.eventually_card_ge_of_one_sub_le_sum_blockProbability hδ₁ hε]
    with n hn hlower
  have hprob (B : Finset (Fin n → ι)) :
      μ.real (blockLabel X n ⁻¹' ↑B) = ∑ x ∈ B, μ.blockProbability (X 0) x :=
    iIndepFun.measureReal_preimage_blockLabel (hind.precomp Fin.val_injective)
      (fun i : Fin n ↦ hid (i : ℕ)) B
  refine ⟨⟨typicalSet μ (X 0) ε n, card_typicalSet_le hX₀ ε n, ?_⟩, ?_⟩
  · rw [hprob]
    exact hn.le
  · intro B hB
    rw [hprob] at hB
    exact hlower B hB

end TauCeti
