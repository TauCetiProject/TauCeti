/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import TauCeti.Order.Chain.WithBotTop
import TauCeti.Order.Grade.MaxChain

/-!
# Purity of order complexes

The faces of the order complex of a partial order `P` are the nonempty finite chains of `P`. So for
nonempty `P` it is pure of dimension `d` if and only if every maximal chain of `P` has `d + 1`
elements, and this says that `P` with a new least and a new greatest element is graded.

## Main results

* `TauCeti.AbstractSimplicialComplex.isPure_orderComplex_iff_forall_isMaxChain`: purity in terms of
  the maximal chains.
* `TauCeti.AbstractSimplicialComplex.isPure_orderComplex_iff_exists_gradeMinOrder`: the order
  complex is pure of dimension `d` if and only if `WithBot (WithTop P)` is graded of rank `d + 2`.
* `TauCeti.AbstractSimplicialComplex.isPure_orderComplex_orderDual_iff`: purity for the dual order.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984),
  7--16, Section 4.
-/

public section

open Finset PreAbstractSimplicialComplex

namespace TauCeti

namespace AbstractSimplicialComplex

variable {P : Type*} [PartialOrder P] {d : ℕ}

/-- The order complex of a nonempty partial order is pure of dimension `d` if and only if every
maximal chain has `d + 1` elements. -/
theorem isPure_orderComplex_iff_forall_isMaxChain [Nonempty P] :
    IsPure (orderComplex P).toPreAbstractSimplicialComplex d ↔
      ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = d + 1 := by
  refine ⟨fun h C hC => ?_, fun h => isPure_iff.mpr fun σ hσ => ?_⟩
  · have hfin : C.Finite := by
      by_contra hinf
      obtain ⟨s, hsC, hs⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 2)
      have := h.card_le (σ := s) (mem_orderComplex_iff.mpr
        ⟨card_pos.mp (by omega), hC.isChain.mono hsC⟩)
      omega
    lift C to Finset P using hfin
    obtain ⟨τ, hτ, hsub, hcard⟩ := h.exists_coface (σ := C)
      (mem_orderComplex_iff.mpr ⟨coe_nonempty.mp (hC.nonempty_iff.mp ‹_›), hC.isChain⟩)
    have hCτ : C = τ := coe_injective (hC.2 (mem_orderComplex_iff.mp hτ).2 (coe_subset.mpr hsub))
    rw [Set.ncard_coe_finset, hCτ, hcard]
  · obtain ⟨hne, hchain⟩ := mem_orderComplex_iff.mp hσ
    obtain ⟨C, hC, hσC⟩ := hchain.exists_maxChain
    have hcard := h C hC
    lift C to Finset P using Set.finite_of_ncard_ne_zero (hcard.trans_ne d.succ_ne_zero)
    rw [Set.ncard_coe_finset] at hcard
    exact ⟨C, mem_orderComplex_iff.mpr ⟨hne.mono (coe_subset.mp hσC), hC.isChain⟩,
      coe_subset.mp hσC, hcard⟩

/-- **Purity of the order complex is gradedness.** The order complex of a nonempty partial order `P`
is pure of dimension `d` if and only if `P` with a least and a greatest element adjoined is graded
of rank `d + 2`. -/
theorem isPure_orderComplex_iff_exists_gradeMinOrder [Nonempty P] :
    IsPure (orderComplex P).toPreAbstractSimplicialComplex d ↔
      ∃ g : GradeMinOrder ℕ (WithBot (WithTop P)),
        @grade ℕ (WithBot (WithTop P)) _ _ g.toGradeOrder ⊤ = d + 2 := by
  rw [isPure_orderComplex_iff_forall_isMaxChain, ← WithTop.forall_isMaxChain_ncard_eq_iff,
    ← WithBot.forall_isMaxChain_ncard_eq_iff]
  have card_eq (g : GradeMinOrder ℕ (WithBot (WithTop P))) {D : Set (WithBot (WithTop P))}
      (hD : IsMaxChain (· ≤ ·) D) :
      D.ncard = @grade ℕ (WithBot (WithTop P)) _ _ g.toGradeOrder ⊤ + 1 :=
    hD.ncard_eq_grade_add_one ⟨hD.top_mem, fun _ _ => le_top⟩
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ D hD => by rw [card_eq g hD, hg]⟩
  obtain ⟨g⟩ := nonempty_gradeMinOrder_of_ncard_eq h
  obtain ⟨D, hD, -⟩ :=
    (IsChain.empty (α := WithBot (WithTop P)) (r := (· ≤ ·))).exists_maxChain
  have := card_eq g hD
  rw [h D hD] at this
  exact ⟨g, by omega⟩

/-- The order complexes of a partial order and of its dual are pure in the same dimensions. -/
@[simp]
theorem isPure_orderComplex_orderDual_iff :
    IsPure (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex d ↔
      IsPure (orderComplex P).toPreAbstractSimplicialComplex d := by
  classical
  rw [← map_toDual_orderComplex, isPure_map_iff _ OrderDual.toDual.injective]

end AbstractSimplicialComplex

end TauCeti
