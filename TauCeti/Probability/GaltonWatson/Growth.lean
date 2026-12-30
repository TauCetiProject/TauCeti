/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Growth
public import TauCeti.Probability.GaltonWatson.Process
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.MeasureTheory.Integral.Lebesgue.RootGrowth
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# The growth rate of a Bienaymé–Galton–Watson tree is at most the offspring mean

Let `ν` be an offspring law of mean `m ∈ [0, ∞]`, and let `Z n` be the size of generation `n` of a
Bienaymé–Galton–Watson (BGW) process with offspring law `ν`. Since `E[Z n] = m ^ n`, almost surely
`limsup (Z n) ^ (1 / n) ≤ m`. No moment of the offspring law is assumed: for `m = ∞` the statement
is empty.

For the BGW tree this bounds two numerical invariants of the random tree: its lower growth rate
`liminf |T_n| ^ (1 / n)`, and its branching number, which is at most the lower growth rate for every
tree. On survival, both are in fact equal to `m` almost surely; only the upper bounds are proved
here, and the matching lower bounds, which rest on Lyons's percolation theorem for a fixed tree and
the zero–one law for inherited sets, are in `TauCeti.Probability.GaltonWatson.BranchingNumber`.

## Main statements

* `MeasureTheory.Measure.IsGaltonWatson.ae_limsup_rpow_inv_le`: almost surely
  `limsup (Z n) ^ (1 / n) ≤ m` for a BGW process.
* `MeasureTheory.Measure.ae_limsup_generationSize_le`: the same for the generation sizes of the BGW
  tree.
* `MeasureTheory.Measure.ae_lowerGrowth_le_offspringMean` and
  `MeasureTheory.Measure.ae_branchingNumber_le_offspringMean`: the lower growth rate and the
  branching number of the BGW tree are almost surely at most `m`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Exercise 5.4 and Corollary 5.10.
-/

public section

open Filter TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **Upper bound for the growth of a BGW process.** Almost surely, the size `Z n` of generation `n`
satisfies `limsup (Z n) ^ (1 / n) ≤ m`, where `m ∈ [0, ∞]` is the offspring mean. -/
theorem IsGaltonWatson.ae_limsup_rpow_inv_le {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} (h : IsGaltonWatson ν Z μ) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ (Z n ω : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop ≤ ν.offspringMean := by
  have hmean : limsup (fun n : ℕ ↦ (∫⁻ ω, (Z n ω : ℝ≥0∞) ∂μ) ^ (n : ℝ)⁻¹) atTop =
      ν.offspringMean := by
    refine (limsup_congr ?_).trans (limsup_const _)
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [h.lintegral_eq_pow, ENNReal.pow_rpow_inv_natCast hn]
  rw [← hmean]
  exact ae_limsup_rpow_inv_le_limsup_lintegral fun n ↦
    (measurable_of_countable _).comp_aemeasurable (h.hasLaw n).aemeasurable

variable (ν : Measure ℕ)

/-- **Upper bound for the growth of the BGW tree** (Lyons–Peres, Exercise 5.4, upper half). Almost
surely `limsup |T_n| ^ (1 / n) ≤ m`, where `|T_n|` is the size of generation `n` and `m ∈ [0, ∞]` is
the offspring mean. -/
theorem ae_limsup_generationSize_le :
    ∀ᵐ T ∂bgwLaw ν, limsup (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop ≤
      ν.offspringMean := by
  by_cases hν : IsProbabilityMeasure ν
  · exact (isGaltonWatson_generationSize ν).ae_limsup_rpow_inv_le
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]

/-- The lower growth rate of the BGW tree is almost surely at most the offspring mean. -/
theorem ae_lowerGrowth_le_offspringMean : ∀ᵐ T ∂bgwLaw ν, T.lowerGrowth ≤ ν.offspringMean := by
  filter_upwards [ae_limsup_generationSize_le ν] with T hT
  rw [LocallyFiniteTree.lowerGrowth_def]
  exact le_trans liminf_le_limsup hT

/-- The branching number of the BGW tree is almost surely at most the offspring mean (the upper
half of Lyons–Peres, Corollary 5.10). -/
theorem ae_branchingNumber_le_offspringMean :
    ∀ᵐ T ∂bgwLaw ν, T.branchingNumber ≤ ν.offspringMean := by
  filter_upwards [ae_lowerGrowth_le_offspringMean ν] with T hT
  exact T.branchingNumber_le_lowerGrowth.trans hT

end MeasureTheory.Measure
