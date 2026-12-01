/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `Lᵖ` classes over a cover by two sets

Let `u ⊆ s ∪ t` with `s, t ⊆ u`. An element `f` of `Lᵖ(μ|u)`, `1 ≤ p`, is controlled by its two
restrictions `f|s ∈ Lᵖ(μ|s)` and `f|t ∈ Lᵖ(μ|t)` (`MeasureTheory.Lp.restrictOfSubsetL`):

`‖f‖ ≤ ‖f|s‖ + ‖f|t‖`

(`MeasureTheory.Lp.norm_le_norm_restrictOfSubsetL_add_norm_restrictOfSubsetL`), the case of two
sets of gluing `Lᵖ` classes along a finite cover
(`MeasureTheory.Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion`). The sets need not be disjoint or
measurable.

So an operator into `Lᵖ(μ|u)` is dominated by its two restrictions, and is compact as soon as
they are (`IsCompactOperator.of_norm_le_mul_sum`). This is how Rellich compactness of Sobolev
embeddings on a union of open sets follows from Rellich compactness on each of them.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s t u : Set X}

/-- **The `Lᵖ` norm over a cover by two sets.** If `s, t ⊆ u` cover `u`, the norm of
`f ∈ Lᵖ(μ|u)` is at most the sum of the norms of its restrictions to `s` and to `t`. -/
theorem Lp.norm_le_norm_restrictOfSubsetL_add_norm_restrictOfSubsetL (hs : s ⊆ u) (ht : t ⊆ u)
    (hu : u ⊆ s ∪ t) (f : Lp F p (μ.restrict u)) :
    ‖f‖ ≤ ‖Lp.restrictOfSubsetL hs f‖ + ‖Lp.restrictOfSubsetL ht f‖ := by
  -- Glue the two restrictions back along the cover `{s, t}` of `u`; the glued class is `f`.
  obtain ⟨G, hG, hGle⟩ := Lp.exists_ae_eq_norm_le_sum_of_subset_iUnion (u := fun b => cond b s t)
    (fun x hx => by simpa [or_comm] using hu hx)
    (fun b => Bool.rec (motive := fun b => Lp F p (μ.restrict (cond b s t)))
      (Lp.restrictOfSubsetL ht f) (Lp.restrictOfSubsetL hs f) b)
    (fun b => by cases b <;> exact Lp.coeFn_restrictOfSubsetL _ f)
  rw [Fintype.sum_bool] at hGle
  exact (congrArg norm (Lp.ext hG)).ge.trans hGle

end MeasureTheory
