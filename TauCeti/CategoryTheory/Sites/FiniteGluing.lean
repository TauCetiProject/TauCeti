/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.Order.CompleteLattice.MulticoequalizerDiagram
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Finite gluing for presheaves of types on a distributive lattice

Let `G` be a presheaf of types on a distributive lattice with a bottom element. Suppose that `G ⊥`
is terminal and that `G` takes the square of `b ⊓ c ≤ b, c ≤ b ⊔ c` to a pullback square. Then
sections glue uniquely along every finite supremum, by induction on the number of members.

## Main results

* `CategoryTheory.Functor.eq_of_forall_map_eq_of_finset`: uniqueness of gluing.
* `CategoryTheory.Functor.exists_forall_map_eq_of_finset`: existence of gluing.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.Functor

variable {α : Type u} [DistribLattice α] (G : αᵒᵖ ⥤ Type v)

/-- Restriction in two steps is restriction in one step. -/
private theorem map_op_map_op {a b c : α} (h : a ≤ b) (h' : b ≤ c) (x : G.obj (op c)) :
    G.map (homOfLE h).op (G.map (homOfLE h').op x) = G.map (homOfLE (h.trans h')).op x := by
  simp only [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, homOfLE_comp]

variable [OrderBot α]
  (hG₀ : Nonempty (Limits.IsTerminal (G.obj (op ⊥))))
  (hG : ∀ {a b c d : α} (h : Lattice.BicartSq a b c d),
    IsPullback (G.map (homOfLE h.le₂₄).op) (G.map (homOfLE h.le₃₄).op) (G.map (homOfLE h.le₁₂).op)
      (G.map (homOfLE h.le₁₃).op))
  {ι : Type*} (K : ι → α)

include hG₀ hG

/-- Uniqueness of gluing: two elements of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`,
agree if they agree on every element below `L` lying in a single member. -/
theorem eq_of_forall_map_eq_of_finset (s : Finset ι) {L : α} (hL : L ≤ s.sup K)
    {x y : G.obj (op L)}
    (h : ∀ i ∈ s, ∀ (M : α) (hM : M ≤ L), M ≤ K i →
      G.map (homOfLE hM).op x = G.map (homOfLE hM).op y) : x = y := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    have := Limits.Types.isTerminalEquivUnique _ hG₀.some
    exact Subsingleton.elim x y
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    refine Types.ext_of_isPullback (hG ⟨hL', rfl⟩)
      (h a (Finset.mem_insert_self a s) _ inf_le_left inf_le_right) ?_
    refine ih inf_le_right fun i hi M hM hMi ↦ ?_
    rw [map_op_map_op, map_op_map_op]
    exact h i (Finset.mem_insert_of_mem hi) _ _ hMi

/-- Existence of gluing: a family of elements of `G(K i)` agreeing on every element lying below two
members glues to an element of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`. -/
theorem exists_forall_map_eq_of_finset (x : ∀ i, G.obj (op (K i)))
    (hx : ∀ i j (M : α) (hi : M ≤ K i) (hj : M ≤ K j),
      G.map (homOfLE hi).op (x i) = G.map (homOfLE hj).op (x j)) (s : Finset ι) {L : α}
    (hL : L ≤ s.sup K) : ∃ y : G.obj (op L),
      ∀ i ∈ s, ∀ (M : α) (hM : M ≤ L) (hMi : M ≤ K i),
        G.map (homOfLE hM).op y = G.map (homOfLE hMi).op (x i) := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    exact ⟨(Limits.Types.isTerminalEquivUnique _ hG₀.some).default,
      fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    obtain ⟨y₂, hy₂⟩ := ih (L := L ⊓ s.sup K) inf_le_right
    obtain ⟨y, hy₁, hy₂'⟩ := Types.exists_of_isPullback
      (hG (a := L ⊓ K a ⊓ (L ⊓ s.sup K)) ⟨hL', rfl⟩)
      (G.map (homOfLE (inf_le_right : L ⊓ K a ≤ K a)).op (x a)) y₂ <| by
        -- both sides agree on every element below a member `K i` with `i ∈ s`
        refine eq_of_forall_map_eq_of_finset G hG₀ hG K s (inf_le_right.trans inf_le_right)
          fun i hi M hM hMi ↦ ?_
        rw [map_op_map_op, map_op_map_op, map_op_map_op, hy₂ i hi _ _ hMi]
        exact hx a i M _ hMi
    refine ⟨y, fun i hi M hM hMi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hM' : M ≤ L ⊓ K i := le_inf hM hMi
      rw [← map_op_map_op G hM' inf_le_left, hy₁,
        map_op_map_op]
    · have hM' : M ≤ L ⊓ s.sup K := le_inf hM (hMi.trans (Finset.le_sup hi))
      rw [← map_op_map_op G hM' inf_le_left, hy₂', hy₂ i hi]

end CategoryTheory.Functor
