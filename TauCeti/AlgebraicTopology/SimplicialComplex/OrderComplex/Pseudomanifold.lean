/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Pure
import TauCeti.Order.Chain.Maximal

/-!
# The ridge condition for order complexes

The facets of the order complex of a nonempty partial order `P` are its finite maximal chains. Let
`y` be an element of a finite maximal chain `C`. The faces that contain `C` without `y` and have as
many elements as `C` correspond to the elements that can take the place of `y` in `C`. These are the
elements above everything in `C` below `y` and below everything in `C` above `y`.

If `P` is nonempty and its order complex is pure, then all facets have as many elements as `C`. So
`C` without `y` is a ridge, or the empty set in dimension `0`, and the faces above are the facets
that contain it. The ridge condition of a pseudomanifold then says that there are always exactly two
elements that can take the place of `y`, one of which is `y` itself.

## Main results

* `TauCeti.AbstractSimplicialComplex.ncard_cofaces_erase_of_isMaxChain`: the number of faces that
  contain a finite maximal chain `C` with one element removed and have as many elements as `C`.
  Purity is not assumed.
* `TauCeti.AbstractSimplicialComplex.isPseudomanifoldOfDim_orderComplex_iff_forall_isMaxChain`: the
  ridge condition of the order complex of a nonempty partial order, if it is pure, in terms of the
  maximal chains.
-/

public section

open Finset PreAbstractSimplicialComplex

namespace TauCeti

namespace AbstractSimplicialComplex

variable {P : Type*} [PartialOrder P] {d : ℕ}

/-- Let `y` be an element of a finite maximal chain `C`. The number of faces of the order
complex that contain `C.erase y` and have as many elements as `C` is the number of elements that can
take the place of `y`, namely those above everything in `C` below `y` and below everything in `C`
above `y`. -/
theorem ncard_cofaces_erase_of_isMaxChain [DecidableEq P] {C : Finset P}
    (hC : IsMaxChain (· ≤ ·) (C : Set P)) {y : P} (hy : y ∈ C) :
    {τ | τ ∈ (orderComplex P).toPreAbstractSimplicialComplex ∧ C.erase y ⊆ τ ∧
        τ.card = C.card}.ncard =
      {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c}.ncard := by
  have herase : (C.erase y).card + 1 = C.card := card_erase_add_one hy
  have hiff (w : P) : ((∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c) ↔
      w ∉ C.erase y ∧ ∀ c ∈ C.erase y, w ≤ c ∨ c ≤ w := by
    simpa only [← coe_erase, mem_coe] using
      hC.forall_lt_and_forall_gt_iff (mem_coe.mpr hy) (w := w)
  have himage : {τ | τ ∈ (orderComplex P).toPreAbstractSimplicialComplex ∧ C.erase y ⊆ τ ∧
      τ.card = C.card} = (fun w => insert w (C.erase y)) ''
        {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_image, hiff]
    refine ⟨fun ⟨hτ, hsub, hτcard⟩ => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by rw [herase, hτcard]⟩
      exact ⟨w, ⟨hw, fun c hc => le_or_le_of_mem_orderComplex hτ (mem_insert_self _ _)
        (mem_insert_of_mem hc)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hcomp⟩, rfl⟩
      refine ⟨mem_orderComplex_iff.mpr ⟨insert_nonempty _ _, ?_⟩, subset_insert _ _, by
        rw [card_insert_of_notMem hw, herase]⟩
      rw [coe_insert]
      exact (hC.isChain.mono (coe_subset.mpr (erase_subset _ _))).insert fun c hc _ => hcomp c hc
  rw [himage, Set.InjOn.ncard_image]
  intro w hw w' _ heq
  exact (insert_inj ((hiff w).mp hw).1).mp heq

/-- **The ridge condition in terms of maximal chains.** Let `P` be a nonempty partial order whose
order complex is pure of dimension `d`. Every ridge of the order complex lies in exactly two facets
if and only if for every element `y` of a maximal chain `C` exactly two elements, one of which is
`y`, lie above everything in `C` below `y` and below everything in `C` above `y`. -/
theorem isPseudomanifoldOfDim_orderComplex_iff_forall_isMaxChain [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) :
    IsPseudomanifoldOfDim (orderComplex P).toPreAbstractSimplicialComplex d ↔
      ∀ C : Set P, IsMaxChain (· ≤ ·) C → ∀ y ∈ C,
        {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c}.ncard = 2 := by
  classical
  rw [isPseudomanifoldOfDim_iff]
  refine ⟨fun hK C hC y hy => ?_, fun h ρ hρ hρcard => ?_⟩
  · have hcard := isPure_orderComplex_iff_forall_isMaxChain.mp hP C hC
    lift C to Finset P using Set.finite_of_ncard_ne_zero (hcard.trans_ne d.succ_ne_zero)
    rw [Set.ncard_coe_finset] at hcard
    simp only [mem_coe] at hy ⊢
    rw [← ncard_cofaces_erase_of_isMaxChain hC hy, hcard]
    refine hK ?_ (by rw [card_erase_of_mem hy, hcard, Nat.add_sub_cancel])
    refine (C.erase y).eq_empty_or_nonempty.imp_right fun hne => ?_
    exact mem_orderComplex_iff.mpr ⟨hne, hC.isChain.mono (coe_subset.mpr (erase_subset _ _))⟩
  · have hchain : IsChain (· ≤ ·) (ρ : Set P) := by
      rcases hρ with rfl | hρ
      · simp
      · exact (mem_orderComplex_iff.mp hρ).2
    -- Write the ridge as a maximal chain with one element `y` removed.
    obtain ⟨C, hC, hsub, hcard⟩ := hP.exists_isMaxChain_superset hchain
    obtain ⟨y, hyρ, hins⟩ :=
      exists_eq_insert_iff.mpr ⟨coe_subset.mp hsub, by rw [hρcard, hcard]⟩
    have hy : y ∈ C := hins ▸ mem_insert_self y ρ
    rw [← erase_insert hyρ, hins, ← hcard, ncard_cofaces_erase_of_isMaxChain hC hy]
    simpa only [mem_coe] using h C hC y (mem_coe.mpr hy)

end AbstractSimplicialComplex

end TauCeti
