/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.Coarsening
public import TauCeti.Combinatorics.Hypergraph.Polyad.Density

/-!
# Relative color densities under polyad coarsening

When the fine skeleton `T` refines `S` along a pair-color projection `f` recovering
`S.pairColors.color`, no injective triples move away from their coarse parent (`Q.coarsen hV f`).
Consequently, the count-scaled deviation of `H.relDensityOn c W` from any real target `a : ℝ` on
a subset `W ⊆ P.support` splits without moved-triple error across the fine children
`Q.coarsen hV f = P`.

## Main results

* `TauCeti.Colored3Graph.abs_relDensityOn_sub_mul_card_le_sum_coarsen`: exact-coarsening
  discrepancy aggregation along `Polyad3.coarsen`, valid for any real target `a : ℝ`.
-/

public section

open Finset

namespace TauCeti

namespace Colored3Graph

variable {κ κ₂ κ₂' V : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]
  {S : PairSkeleton3 κ₂ V} {T : PairSkeleton3 κ₂' V}

open Classical in
/-- For any subset `W ⊆ P.support`, vertex refinement `hV : T.vertexPart ≤ S.vertexPart`,
pair-color projection `f` recovering `S.pairColors.color`, and `a : ℝ`, the count-scaled deviation
of `H.relDensityOn c W` from `a` is bounded by the sum of count-scaled deviations on
`W ∩ Q.support` over fine children `Q.coarsen hV f = P`. -/
theorem abs_relDensityOn_sub_mul_card_le_sum_coarsen [Fintype κ₂']
    (H : Colored3Graph κ V) (hV : T.vertexPart ≤ S.vertexPart) (f : κ₂' → κ₂)
    (hf : ∀ p, S.pairColors.color p = f (T.pairColors.color p))
    {P : Polyad3 S} {W : Finset {x : Fin 3 → V // Function.Injective x}} (hWP : W ⊆ P.support)
    (c : κ) (a : ℝ) :
    |((H.relDensityOn c W : ℝ) - a) * #W| ≤
      ∑ Q : Polyad3 T with Q.coarsen hV f = P,
          |((H.relDensityOn c (W ∩ Q.support) : ℝ) - a) * #(W ∩ Q.support)| := by
  rw [H.relDensityOn_sub_mul_card_eq_sum_inter_support T c W a,
    ← Finset.sum_subset (Finset.filter_subset (fun Q : Polyad3 T ↦ Q.coarsen hV f = P) univ)
      fun Q _ hQ ↦ ?_]
  · exact abs_sum_le_sum_abs _ _
  · have hne : Q.coarsen hV f ≠ P := fun h ↦ hQ (mem_filter.2 ⟨mem_univ Q, h⟩)
    have hdisj : Disjoint W Q.support :=
      (Polyad3.pairwise_disjoint_support hne).symm.mono hWP
        (Polyad3.support_subset_coarsen hV f hf Q)
    simp [disjoint_iff_inter_eq_empty.1 hdisj]

end Colored3Graph

end TauCeti
