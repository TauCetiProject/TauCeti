/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Peierls
import TauCeti.Probability.Percolation.Dimension
import TauCeti.Probability.ProductMeasure.Harris

/-!
# An upper bound for the critical probability of bond percolation

On the square lattice, opening the first `m` edges of the positive horizontal ray forces any
surrounding closed dual cycle to cross the ray farther out. Harris's inequality gives a lower
bound for the probability of opening these edges and having no such distant cycle. On this
event the origin has an infinite cluster by `SimpleGraph.exists_isCycle_surrounds_of_finite`.

For `p > 2/3`, Peierls's contour estimate makes this lower bound positive for some `m`.
Comparison of dimensions then gives `p_c(d) ≤ 2/3` for every `d ≥ 2`.

## Main results

* `TauCeti.pow_mul_one_sub_bondPercolation_real_closedDualCycleEvent_le_percolationProb`
  bounds the percolation probability below by `p^m (1 - P(B_m))` for every `p` and `m`, where
  `B_m` is `TauCeti.closedDualCycleEvent m`.
* `TauCeti.percolationProb_pos_of_two_thirds_lt` gives positivity on `ℤ²` for `p > 2/3`.
* `TauCeti.criticalProb_le_two_thirds` gives the upper bound in dimensions at least two.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018,
  inequality (3.6) and Theorems 3.2, 3.10 and 3.12. We use the path count with three
  choices per step after the first in place of the connective constant.
* R. Peierls, *On Ising's model of ferromagnetism*, Proc. Cambridge Philos. Soc. 32
  (1936), 477–481, for the contour method.
* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), Lemma 4.1, for positive correlation. We use
  `ProbabilityTheory.setBernoulli_real_mul_le_of_isUpperSet` for countably many edges.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph

namespace TauCeti

/-- A lower bound for the percolation probability on the square lattice in terms of the
probability of a surrounding closed dual cycle crossing the ray at index at least `m`. -/
theorem pow_mul_one_sub_bondPercolation_real_closedDualCycleEvent_le_percolationProb
    (p : I) (m : ℕ) :
    (p : ℝ) ^ m * (1 - (bondPercolation 2 p).real (closedDualCycleEvent m)) ≤
      percolationProb 2 p := by
  let ray (k : ℕ) := s(![(k : ℤ), -1], ![(k : ℤ), 0])
  let F := (Finset.range m).image (fun k => (ray k).latticeDualCrossedEdge)
  have hF : (F : Set (Sym2 (Fin 2 → ℤ))) ⊆ (latticeGraph 2).edgeSet := by
    intro e he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact Sym2.bijOn_latticeDualCrossedEdge.mapsTo (rayEdges_subset_edgeSet
      (mem_rayEdges.mpr ⟨k, rfl⟩))
  let A := {G : SimpleGraph (Fin 2 → ℤ) | (F : Set (Sym2 (Fin 2 → ℤ))) ⊆ G.edgeSet}
  have hA : MeasurableSet A :=
    measurableSet_setOfPred.2 (measurable_const.subset measurable_edgeSet)
  have hu : IsUpperSet A := by
    simpa only [A, edgeSet, Set.Ici, Set.preimage_ofPred_eq] using
      (IsUpperSet.Ici (F : Set (Sym2 (Fin 2 → ℤ)))).preimage (edgeSetEmbedding (Fin 2 → ℤ)).monotone
  have hB := measurableSet_closedDualCycleEvent m
  have hmono : Monotone (fromEdgeSet (V := Fin 2 → ℤ)) := fun _ _ => fromEdgeSet_mono
  -- At most m distinct primal edges were specified, which suffices since p ≤ 1.
  have hprob : (p : ℝ) ^ m ≤ (bondPercolation 2 p).real A := by
    rw [bondPercolation_real_setOf_subset_edgeSet p hF]
    exact pow_le_pow_of_le_one p.property.1 p.property.2
      (Finset.card_image_le.trans_eq (Finset.card_range m))
  rw [← probReal_compl_eq_one_sub hB, percolationProb_def]
  refine (mul_le_mul_of_nonneg_right hprob measureReal_nonneg).trans ?_
  calc
    _ ≤ (bondPercolation 2 p).real (A ∩ (closedDualCycleEvent m)ᶜ) := by
      rw [bondPercolation_def, map_measureReal_apply measurable_fromEdgeSet hA,
        map_measureReal_apply measurable_fromEdgeSet hB.compl,
        map_measureReal_apply measurable_fromEdgeSet (hA.inter hB.compl), Set.preimage_inter]
      exact setBernoulli_real_mul_le_of_isUpperSet _ _ (measurable_fromEdgeSet hA)
        (measurable_fromEdgeSet hB.compl) (hu.preimage hmono)
        ((isLowerSet_closedDualCycleEvent m).compl.preimage hmono)
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro G hG
      simp only [Set.mem_inter_iff, A, Set.mem_ofPred_eq, Set.mem_compl_iff] at hG
      obtain ⟨hopen, hnone⟩ := hG
      rw [Set.mem_ofPred_eq, Set.Infinite]
      intro hfin
      obtain ⟨u, c, hc, hs⟩ := exists_isCycle_surrounds_of_finite G hfin
      obtain ⟨k, he⟩ := hs.exists_mem_edges
      refine hnone (mem_closedDualCycleEvent.mpr ⟨u, c, hc, hs, k, ?_, he⟩)
      -- A crossing before m would require one of the edges in F to be closed.
      have hclosed := c.edges_subset_edgeSet he
      rw [edgeSet_closedDualGraph, Set.mem_sdiff, Set.mem_preimage] at hclosed
      refine le_of_not_gt fun hk => hclosed.2 (hopen (Finset.mem_coe.mpr ?_))
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- **Peierls's argument.** On the square lattice the origin has positive probability of
belonging to an infinite open cluster whenever `p > 2/3`. -/
theorem percolationProb_pos_of_two_thirds_lt (p : I) (hp : (2 / 3 : ℝ) < p) :
    0 < percolationProb 2 p := by
  obtain ⟨m, hm⟩ := exists_bondPercolation_real_closedDualCycleEvent_lt_one hp
  exact (mul_pos (pow_pos (lt_trans (by norm_num) hp) m) (sub_pos.mpr hm)).trans_le
    (pow_mul_one_sub_bondPercolation_real_closedDualCycleEvent_le_percolationProb p m)

/-- The critical probability of bond percolation on `ℤ^d` is at most `2/3` for `d ≥ 2`. -/
theorem criticalProb_le_two_thirds {d : ℕ} (hd : 2 ≤ d) : criticalProb d ≤ 2 / 3 := by
  refine (criticalProb_antitone hd).trans (criticalProb_le fun p hp => le_of_not_gt fun h => ?_)
  exact (percolationProb_pos_of_two_thirds_lt p h).ne' hp

end TauCeti
