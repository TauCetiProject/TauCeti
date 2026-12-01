/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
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

So the pair of restrictions embeds `Lᵖ(μ|u)` as a closed subspace of `Lᵖ(μ|s) × Lᵖ(μ|t)`, and
compactness of an operator into `Lᵖ(μ|u)` is local on the cover: an operator is compact as soon as
its two restrictions are (`MeasureTheory.Lp.isCompactOperator_of_restrictOfSubsetL_comp`). This
is how Rellich compactness of Sobolev embeddings on a union of open sets follows from Rellich
compactness on each of them.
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

/-- **Compactness into `Lᵖ` is local on a cover by two sets.** Let `s, t ⊆ u` cover `u`, and let
`T` map a space with a zero into `Lᵖ(μ|u)`. If the restrictions of `T` to `Lᵖ(μ|s)` and to
`Lᵖ(μ|t)` are compact operators, so is `T`. -/
theorem Lp.isCompactOperator_of_restrictOfSubsetL_comp [CompleteSpace F] {M : Type*} [Zero M]
    [TopologicalSpace M] (hs : s ⊆ u) (ht : t ⊆ u) (hu : u ⊆ s ∪ t)
    {T : M → Lp F p (μ.restrict u)} (hTs : IsCompactOperator (Lp.restrictOfSubsetL hs ∘ T))
    (hTt : IsCompactOperator (Lp.restrictOfSubsetL ht ∘ T)) : IsCompactOperator T := by
  -- The pair of restrictions `J` is bounded below, hence a closed embedding.
  set J := (Lp.restrictOfSubsetL (F := F) (μ := μ) (p := p) hs).prod (Lp.restrictOfSubsetL ht)
  have hJ : AntilipschitzWith 2 J := J.antilipschitz_of_bound fun f => by
    have h₁ : ‖Lp.restrictOfSubsetL hs f‖ ≤ ‖J f‖ := norm_fst_le (J f)
    have h₂ : ‖Lp.restrictOfSubsetL ht f‖ ≤ ‖J f‖ := norm_snd_le (J f)
    have h := Lp.norm_le_norm_restrictOfSubsetL_add_norm_restrictOfSubsetL hs ht hu f
    push_cast
    linarith
  obtain ⟨K₁, hK₁, h₁⟩ := hTs
  obtain ⟨K₂, hK₂, h₂⟩ := hTt
  -- `T` sends a neighbourhood of `0` into the preimage under `J` of the compact set `K₁ × K₂`.
  exact ⟨J ⁻¹' (K₁ ×ˢ K₂), (hJ.isClosedEmbedding J.uniformContinuous).isCompact_preimage
    (hK₁.prod hK₂), Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun x hx => ⟨hx.1, hx.2⟩⟩

end MeasureTheory
