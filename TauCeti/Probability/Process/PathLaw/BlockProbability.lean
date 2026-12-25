/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Probabilities of finite blocks of independent letters

`MeasureTheory.Measure.blockProbability` multiplies the real masses of the fibres of a
label along a word. For an almost everywhere measurable label with a σ-finite law on an
alphabet with measurable singletons, `AEMeasurable.measureReal_pi_eq_sum_blockProbability`
sums these weights to give the product measure of a finite set of words.
On an alphabet with measurable singletons, identically distributed labels have the same weights
(`ProbabilityTheory.IdentDistrib.blockProbability_eq`).

`ProbabilityTheory.iIndepFun.measureReal_preimage_blockLabel` gives the probability that
`TauCeti.blockLabel` belongs to such a set when the coordinates in the block are independent
and have the given label's law. These formulas reduce probabilities of finite-block events of
a memoryless source to finite sums of product weights.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X₀ : Ω → ι} {n : ℕ}

namespace MeasureTheory.Measure

/-- The product of the one-letter masses along a word. For an almost everywhere measurable
label `X₀` on a probability space with measurable singleton values, this is the probability
of the word under independent sampling from its law. -/
noncomputable def blockProbability (μ : Measure Ω) (X₀ : Ω → ι) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∏ i, μ.real (X₀ ⁻¹' {x i})

/-- Product formula for the mass of a word. -/
theorem blockProbability_def (μ : Measure Ω) (X₀ : Ω → ι) (x : Fin n → ι) :
    blockProbability μ X₀ x = ∏ i, μ.real (X₀ ⁻¹' {x i}) :=
  (rfl)

/-- The empty product assigns mass one to the empty word. -/
@[simp]
theorem blockProbability_zero (μ : Measure Ω) (X₀ : Ω → ι) (x : Fin 0 → ι) :
    blockProbability μ X₀ x = 1 := by
  simp [blockProbability_def]

/-- The product mass of every word is nonnegative. -/
@[simp]
theorem blockProbability_nonneg (μ : Measure Ω) (X₀ : Ω → ι) (x : Fin n → ι) :
    0 ≤ blockProbability μ X₀ x := by
  rw [blockProbability_def]
  exact prod_nonneg fun _ _ ↦ measureReal_nonneg

/-- A word has positive product weight exactly when every letter in it has nonzero
`μ.real` fibre mass. An infinite fibre, like a null fibre, has real mass zero. -/
@[simp]
theorem blockProbability_pos_iff {x : Fin n → ι} :
    0 < blockProbability μ X₀ x ↔ ∀ i, μ.real (X₀ ⁻¹' {x i}) ≠ 0 := by
  rw [lt_iff_le_and_ne', and_iff_right (blockProbability_nonneg μ X₀ x)]
  simp only [blockProbability_def, prod_ne_zero_iff, mem_univ, forall_true_left]

end MeasureTheory.Measure

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Identically distributed labels on an alphabet with measurable singletons give every word
the same product weight, even when they live on different measure spaces. -/
theorem ProbabilityTheory.IdentDistrib.blockProbability_eq {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {Y₀ : Ω' → ι} (h : IdentDistrib X₀ Y₀ μ ν) (x : Fin n → ι) :
    μ.blockProbability X₀ x = ν.blockProbability Y₀ x := by
  simp only [Measure.blockProbability_def, measureReal_def,
    h.measure_preimage_eq (measurableSet_singleton _)]

/-- For an almost everywhere measurable label with a σ-finite law on an alphabet with measurable
singletons, the product of `n` copies of the law gives a finite set of words mass equal to the
sum of its product weights. -/
theorem AEMeasurable.measureReal_pi_eq_sum_blockProbability [SigmaFinite (μ.map X₀)]
    (hX₀ : AEMeasurable X₀ μ) (s : Finset (Fin n → ι)) :
    (Measure.pi fun _ : Fin n ↦ μ.map X₀).real s =
      ∑ x ∈ s, μ.blockProbability X₀ x := by
  rw [← sum_measureReal_singleton]
  simp only [Measure.blockProbability_def, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod, Measure.map_apply_of_aemeasurable hX₀ (measurableSet_singleton _)]

/-- On an alphabet with measurable singletons, if the first `n` letters are independent and each
has the distribution of `X₀`, the probability of a finite set of blocks is the sum of the
corresponding product weights.
The reference label can live on another space, for instance when realizing its law on
a product space. -/
theorem ProbabilityTheory.iIndepFun.measureReal_preimage_blockLabel
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {X : ℕ → Ω' → ι} (hind : iIndepFun (fun i : Fin n ↦ X i) ν)
    (hid : ∀ i : Fin n, IdentDistrib (X i) X₀ ν μ) (s : Finset (Fin n → ι)) :
    ν.real (blockLabel X n ⁻¹' ↑s) = ∑ x ∈ s, μ.blockProbability X₀ x := by
  have := hind.isProbabilityMeasure
  cases n with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [hs.eq_univ, coe_univ, Set.preimage_univ, probReal_univ]
      simp
  | succ n =>
    have h₀ := (hid 0).aemeasurable_snd
    have hX (i : Fin (n + 1)) := (hid i).symm.hasLaw (hasLaw_map h₀)
    have := (hX 0).isProbabilityMeasure_iff.mp inferInstance
    have h := hind.hasLaw_pi hX
    rw [blockLabel_def, ← h₀.measureReal_pi_eq_sum_blockProbability]
    simpa only [Set.preimage, Set.ofPred_mem_eq] using
      h.measureReal_eq (p := (· ∈ (s : Set _))) s.measurableSet
