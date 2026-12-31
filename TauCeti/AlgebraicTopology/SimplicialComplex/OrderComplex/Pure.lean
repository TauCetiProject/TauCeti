/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Chain.WithBotTop
import TauCeti.Order.Grade
import TauCeti.Order.Grade.MaxChain

/-!
# Purity of order complexes

The faces of the order complex of a preorder `P` are the nonempty finite chains of `P`. So for
nonempty `P` it is pure of dimension `d` if and only if every maximal chain of `P` has `d + 1`
elements. For a partial order this says that `P` with a new least and a new greatest element is
graded of rank `d + 2`.

Purity also controls the ends of a partial order `P`: if an element covers a minimal element, then
everything below it is minimal, and dually.

## Main results

* `TauCeti.AbstractSimplicialComplex.isPure_orderComplex_iff_forall_isMaxChain`: purity in terms of
  the maximal chains.
* `PreAbstractSimplicialComplex.IsPure.exists_isMaxChain_superset`: if the order complex of a
  nonempty preorder is pure of dimension `d`, every chain lies in a maximal chain with `d + 1`
  elements.
* `TauCeti.AbstractSimplicialComplex.isPure_orderComplex_orderDual_iff`: purity for the dual order.
* `TauCeti.AbstractSimplicialComplex.isPure_orderComplex_iff_exists_gradeMinOrder`: for a
  nonempty partial order `P`, the order complex is pure of dimension `d` if and only if
  `WithBot (WithTop P)` is graded of rank `d + 2`.
* `PreAbstractSimplicialComplex.IsPure.isMin_of_lt_of_covBy`,
  `PreAbstractSimplicialComplex.IsPure.isMax_of_lt_of_covBy`: if the order complex is pure, all
  elements below a cover of a minimal element are minimal, and dually.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984),
  7--16, Section 4.
-/

public section

open Finset PreAbstractSimplicialComplex

namespace TauCeti

namespace AbstractSimplicialComplex

section Preorder

variable {P : Type*} [Preorder P] {d : ℕ}

/-- The order complex of a nonempty preorder is pure of dimension `d` if and only if every maximal
chain has `d + 1` elements. -/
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
    rw [Set.ncard_coe_finset]
    exact h.card_eq_of_maximal
      ⟨mem_orderComplex_iff.mpr ⟨coe_nonempty.mp (hC.nonempty_iff.mp ‹_›), hC.isChain⟩,
        fun τ hτ hsub => coe_subset.mp
          (hC.2 (mem_orderComplex_iff.mp hτ).2 (coe_subset.mpr hsub)).ge⟩
  · obtain ⟨hne, hchain⟩ := mem_orderComplex_iff.mp hσ
    obtain ⟨C, hC, hσC⟩ := hchain.exists_maxChain
    have hcard := h C hC
    lift C to Finset P using Set.finite_of_ncard_ne_zero (hcard.trans_ne d.succ_ne_zero)
    rw [Set.ncard_coe_finset] at hcard
    exact ⟨C, mem_orderComplex_iff.mpr ⟨hne.mono (coe_subset.mp hσC), hC.isChain⟩,
      coe_subset.mp hσC, hcard⟩

/-- If the order complex of a nonempty preorder is pure of dimension `d`, then every chain lies in a
finite maximal chain, which has `d + 1` elements. -/
theorem _root_.PreAbstractSimplicialComplex.IsPure.exists_isMaxChain_superset [Nonempty P]
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {s : Set P}
    (hs : IsChain (· ≤ ·) s) :
    ∃ C : Finset P, IsMaxChain (· ≤ ·) (C : Set P) ∧ s ⊆ C ∧ C.card = d + 1 := by
  obtain ⟨C, hC, hsC⟩ := hs.exists_maxChain
  have hcard := isPure_orderComplex_iff_forall_isMaxChain.mp hP C hC
  lift C to Finset P using Set.finite_of_ncard_ne_zero (hcard.trans_ne d.succ_ne_zero)
  exact ⟨C, hC, hsC, by rwa [Set.ncard_coe_finset] at hcard⟩

/-- The order complexes of a preorder and of its dual are pure in the same dimensions. -/
@[simp]
theorem isPure_orderComplex_orderDual_iff :
    IsPure (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex d ↔
      IsPure (orderComplex P).toPreAbstractSimplicialComplex d := by
  classical
  rw [← map_toDual_orderComplex, isPure_map_iff _ OrderDual.toDual.injective]

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P] {d : ℕ}

/-- **Purity of the order complex is gradedness.** The order complex of a nonempty partial order `P`
is pure of dimension `d` if and only if `P` with a least and a greatest element adjoined is graded
of rank `d + 2`. -/
theorem isPure_orderComplex_iff_exists_gradeMinOrder [Nonempty P] :
    IsPure (orderComplex P).toPreAbstractSimplicialComplex d ↔
      ∃ g : GradeMinOrder ℕ (WithBot (WithTop P)),
        @grade ℕ (WithBot (WithTop P)) _ _ g.toGradeOrder ⊤ = d + 2 := by
  rw [isPure_orderComplex_iff_forall_isMaxChain, ← WithTop.forall_isMaxChain_ncard_eq_iff,
    ← WithBot.forall_isMaxChain_ncard_eq_iff]
  refine ⟨fun h => ?_, fun ⟨_, hg⟩ D hD => by
    rw [hD.ncard_eq_grade_add_one (isGreatest_top_iff.mpr hD.top_mem), hg]⟩
  have : WellFoundedGT (WithBot (WithTop P)) := wellFoundedGT_of_forall_isMaxChain_finite
    fun D hD => Set.finite_of_ncard_ne_zero ((h D hD).trans_ne (Nat.succ_ne_zero _))
  obtain ⟨g, hg⟩ := (forall_isMaxChain_ncard_eq_iff (d + 2)).mp h
  exact ⟨g, hg ⊤ isMax_top⟩

/-- In a poset with pure order complex, all elements below a cover of a minimal element are
minimal. -/
theorem _root_.PreAbstractSimplicialComplex.IsPure.isMin_of_lt_of_covBy
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {w x y : P} (hx : IsMin x)
    (hxy : x ⋖ y) (hwy : w < y) : IsMin w := by
  have : Nonempty P := ⟨x⟩
  -- Grade `P` by the sizes of its maximal chains; the minimal elements are those of grade zero.
  obtain ⟨_⟩ := nonempty_gradeMinOrder_of_ncard_eq (isPure_orderComplex_iff_forall_isMaxChain.mp hP)
  have hx0 : grade ℕ x = 0 := isMin_iff_eq_bot.mp (hx.grade ℕ)
  have hy : grade ℕ y = grade ℕ x + 1 := hxy.grade_eq_add_one
  have hw : grade ℕ w < grade ℕ y := grade_strictMono hwy
  exact isMin_iff_forall_not_lt.mpr fun u huw => by
    have := grade_strictMono (𝕆 := ℕ) huw
    omega

/-- In a poset with pure order complex, all elements above an element that a maximal element covers
are maximal. -/
theorem _root_.PreAbstractSimplicialComplex.IsPure.isMax_of_lt_of_covBy
    (hP : IsPure (orderComplex P).toPreAbstractSimplicialComplex d) {w x y : P} (hy : IsMax y)
    (hxy : x ⋖ y) (hxw : x < w) : IsMax w :=
  ((isPure_orderComplex_orderDual_iff.mpr hP).isMin_of_lt_of_covBy hy.toDual hxy.toDual
    (OrderDual.toDual_lt_toDual.mpr hxw)).ofDual

end PartialOrder

end AbstractSimplicialComplex

end TauCeti
