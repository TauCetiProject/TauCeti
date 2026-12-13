/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The first Bonferroni lower bound for an intersection

For a probability measure and finitely many null measurable sets `s i`, the mass of the
intersection is at least `∑ i, μ.real (s i) - (d - 1)` with `d` the number of sets. The proof
applies the union bound to the complements.

## Main statements

* `MeasureTheory.sum_measureReal_sub_le_measureReal_iInter`: the first Bonferroni lower bound.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001; published in *Handbook of Heavy
  Tailed Distributions in Finance*, Elsevier, 2003, pp. 329-384,
  doi:10.1016/B978-044450896-6.50010-8. Theorem 2.3 (preprint, p. 5): the lower Fréchet-Hoeffding
  bound, an application of this inequality.
-/

public section

open Set

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- **The first Bonferroni lower bound.** For a probability measure `μ` and finitely many null
measurable sets `s i`, `μ.real (⋂ i, s i) ≥ ∑ i, μ.real (s i) - (d - 1)` with
`d = Fintype.card ι`. -/
theorem sum_measureReal_sub_le_measureReal_iInter (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : ι → Set Ω} (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∑ i, μ.real (s i) - ((Fintype.card ι : ℝ) - 1) ≤ μ.real (⋂ i, s i) := by
  have hunion := measureReal_iUnion_fintype_le (μ := μ) fun i ↦ (s i)ᶜ
  rw [← compl_iInter, measureReal_compl₀ (NullMeasurableSet.iInter hs), probReal_univ] at hunion
  have hsum : ∑ i, μ.real (s i)ᶜ = Fintype.card ι - ∑ i, μ.real (s i) := by
    rw [Fintype.sum_congr _ _ fun i ↦ measureReal_compl₀ (hs i)]
    simp [Finset.sum_sub_distrib]
  linarith

end MeasureTheory
