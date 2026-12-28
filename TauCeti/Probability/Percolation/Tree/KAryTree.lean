/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.KAryTree
public import TauCeti.Probability.Percolation.Tree.Lyons

import TauCeti.Combinatorics.Tree.Growth

/-!
# Percolation on the complete `b`-ary plane tree

The complete `b`-ary tree occurs in two forms: as the locally finite plane tree `prune fun _ ↦ b`,
whose vertices are the words with letters `1, …, b`, and as the simple graph
`TauCeti.kAryTree b` on the words over `Fin b`. Shifting letters by one identifies the vertices, and
in both models each edge is open with probability `p` independently, so the root percolates with the
same probability. The explicit formulas for `kAryTree b`, which come from the extinction
probabilities of Galton–Watson processes, therefore hold for the plane tree too.

By Lyons's theorem the critical probability of the plane tree is `1 / b` for `b ≥ 1`.

## Main statements

* `TauCeti.LocallyFiniteTree.percolationProb_prune_const`: the percolation probability of the
  complete `b`-ary plane tree is the probability that the open cluster of the root of
  `TauCeti.kAryTree b` is infinite.
* `TauCeti.LocallyFiniteTree.criticalProb_prune_const`: the critical probability of the complete
  `b`-ary plane tree is `b⁻¹` for `b ≠ 0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.2 and Theorem 5.15.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval

namespace TauCeti.LocallyFiniteTree

variable {b : ℕ}

/-- The word over `ℕ` with the letters of `w`, shifted by one. -/
private def shift (w : List (Fin b)) : List ℕ :=
  w.map fun i : Fin b ↦ (i : ℕ) + 1

private theorem shift_injective : Function.Injective (shift (b := b)) :=
  List.map_injective_iff.2 fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

/-- The shifted words are the vertices of the complete `b`-ary plane tree. -/
private theorem range_shift :
    Set.range (shift (b := b)) = {u | (prune fun _ ↦ b).IsVertex u} := by
  ext u
  have : u ∈ Set.range (shift (b := b)) ↔ ∀ j ∈ u, j ∈ Set.range fun i : Fin b ↦ (i : ℕ) + 1 := by
    have h : (shift (b := b)) = List.map fun i : Fin b ↦ (i : ℕ) + 1 := rfl
    rw [h, Set.range_list_map, Set.mem_ofPred_eq]
  rw [this, Set.mem_ofPred_eq, isVertex_prune, isAddress_const]
  refine forall₂_congr fun j _ ↦ ⟨?_, fun hj ↦ ⟨⟨j - 1, by omega⟩, Nat.sub_add_cancel hj.1⟩⟩
  rintro ⟨i, rfl⟩
  exact ⟨Nat.succ_pos _, i.isLt⟩

/-- The edge from `u` to its child `u ++ [i]`, as a non-root vertex of the plane tree. -/
private def shiftEdge (b : ℕ) : List (Fin b) × Fin b ↪ List ℕ where
  toFun x := shift (x.1 ++ [x.2])
  inj' := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ h
    simpa using shift_injective h

private theorem shiftEdge_apply (x : List (Fin b) × Fin b) :
    shiftEdge b x = shift (x.1 ++ [x.2]) :=
  rfl

/-- The open cluster of the root of the plane tree consists of the shifts of the open words. -/
private theorem rootCluster_prune_const (ω : Set (List ℕ)) :
    (prune fun _ ↦ b).rootCluster ω = shift '' {w | IsOpenWord (shiftEdge b ⁻¹' ω) w} := by
  have key (w : List (Fin b)) :
      (∀ y, y <+: shift w → y ≠ [] → y ∈ ω) ↔ IsOpenWord (shiftEdge b ⁻¹' ω) w := by
    have htake (k : ℕ) : (shift w).take k = shift (w.take k) := by
      simp [shift, List.map_take]
    simp only [isOpenWord_iff, Set.mem_preimage, shiftEdge_apply, List.take_append_getElem]
    refine ⟨fun h k hk ↦ ?_, fun h y hy hne ↦ ?_⟩
    · rw [← htake]
      refine h _ (List.take_prefix _ _) ?_
      rw [← List.length_pos_iff, List.length_take, shift, List.length_map]
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (List.length_pos_iff.2 hne).ne'
      have hle := hy.length_le
      rw [shift, List.length_map] at hle
      rw [List.prefix_iff_eq_take.1 hy, hk, htake]
      exact h k (by omega)
  ext u
  rw [mem_rootCluster]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨w, rfl⟩ := range_shift.symm.subset hu
    exact ⟨w, (key w).1 h, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨range_shift.subset ⟨w, rfl⟩, (key w).2 hw⟩

/-- The sets of pairs with infinitely many open words form a measurable set. -/
private theorem measurableSet_setOf_infinite_isOpenWord :
    MeasurableSet {S : Set (List (Fin b) × Fin b) | {w | IsOpenWord S w}.Infinite} := by
  simp only [infinite_setOf_isOpenWord_iff, Set.Nonempty, Set.mem_ofPred_eq]
  simp only [isOpenWord_iff]
  exact measurableSet_setOfPred.2 <| Measurable.forall fun n ↦ Measurable.exists fun w ↦
    measurable_const.and <| Measurable.forall fun k ↦ Measurable.forall fun hk ↦
      measurable_set_mem _

/-- The percolation probability of the complete `b`-ary plane tree is the probability that the open
cluster of the root is infinite in Bernoulli bond percolation on the simple graph `kAryTree b`. -/
theorem percolationProb_prune_const (b : ℕ) (p : I) :
    (prune fun _ ↦ b).percolationProb p =
      (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} := by
  set E := {S : Set (List (Fin b) × Fin b) | {w | IsOpenWord S w}.Infinite}
  have hE : MeasurableSet E := measurableSet_setOf_infinite_isOpenWord
  have hedge : Measurable fun ω : Set (List ℕ) ↦ shiftEdge b ⁻¹' ω :=
    measurable_set_iff.2 fun x ↦ measurable_set_mem (shiftEdge b x)
  have huniv : shiftEdge b ⁻¹' {x | (prune fun _ ↦ b).IsVertex x ∧ x ≠ []} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨range_shift.subset ⟨_, rfl⟩, by simp [shiftEdge_apply, shift]⟩
  -- both probabilities are that of `E` for a Bernoulli random set of pairs
  have hplane : {ω | ((prune fun _ ↦ b).rootCluster ω).Infinite} =
      (fun ω ↦ shiftEdge b ⁻¹' ω) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, rootCluster_prune_const, Set.mem_preimage, E,
      Set.infinite_image_iff shift_injective.injOn]
  have hgraph : {G : SimpleGraph (List (Fin b)) | (G.connectedComponentMk []).supp.Infinite} =ᵐ[
      treePercolation b p] (fun G ↦ {x | G.Adj x.1 (x.1 ++ [x.2])}) ⁻¹' E := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [treePercolation_ae_le_kAryTree p] with G hG
    simp only [Set.mem_ofPred_eq, supp_connectedComponentMk_nil_eq hG, Set.mem_preimage, E]
  have hlaw := hasLaw_setOf_adj_treePercolation b p
  have hleft : (prune fun _ ↦ b).percolationProb p = setBer(Set.univ, p).real E := by
    rw [percolationProb_def, hplane, ← map_measureReal_apply hedge hE, percolationLaw_def,
      map_preimage_setBernoulli, huniv]
  have hright : (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} =
      setBer(Set.univ, p).real E := by
    rw [measureReal_congr hgraph, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hE,
      hlaw.map_eq]
  rw [hleft, hright]

/-- The critical probability of the complete `b`-ary plane tree is `b⁻¹` for `b ≠ 0`. -/
@[simp]
theorem criticalProb_prune_const (hb : b ≠ 0) : (prune fun _ ↦ b).criticalProb = (b : ℝ)⁻¹ := by
  rw [criticalProb_eq_toReal_inv_branchingNumber (by simpa using hb), branchingNumber_prune_const]
  simp

end TauCeti.LocallyFiniteTree
