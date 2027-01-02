/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationGrid
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.CategoryTheory.Category.Preorder

/-!
# Extensionality for diagrams on the interval poset

A functor on the upper triangle is determined by its entries and the elementary steps
between consecutive layers. Indeed, each covering relation is either a horizontal step
or a vertical step, and every inequality is a composite of covering relations.
-/

universe u v

namespace CategoryTheory.UpperTriangularGrid

variable {n : ℕ}

private lemma exists_slot (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) :
    ∃ (k i : ℕ) (h : i + k ≤ n), slot k i h = x := by
  obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h⟩ := x
  change i ≤ j at h
  exact ⟨j - i, i, by omega, Subtype.ext (Prod.ext rfl (Fin.ext (Nat.add_sub_of_le h)))⟩

variable {C : Type u} [Category.{v} C]
  {F G : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ⥤ C}

/-- A cover increases exactly one coordinate by one. -/
private lemma map_cover
    (hh : ∀ k i h, Arrow.mk (F.map (acrossStep k i h)) = Arrow.mk (G.map (acrossStep k i h)))
    (hv : ∀ k i h, Arrow.mk (F.map (downStep k i h)) = Arrow.mk (G.map (downStep k i h)))
    {a b : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}} (h : a ⋖ b) :
    Arrow.mk (F.map (homOfLE h.le)) = Arrow.mk (G.map (homOfLE h.le)) := by
  obtain ⟨k, i, hi, rfl⟩ := exists_slot a
  have hrow : i ≤ b.val.1.val := h.le.1
  have hcol : i + k ≤ b.val.2.val := h.le.2
  rcases hcol.lt_or_eq with lt | eq
  · have e : slot (k + 1) i (by omega : i + (k + 1) ≤ n) = b := by
      refine (h.eq_or_eq (leOfHom (acrossStep k i (by omega))) ⟨hrow, lt⟩).resolve_left ?_
      intro he
      have : i + (k + 1) = i + k := congrArg (fun p => p.val.2.val) he
      omega
    generalize_proofs bound at e
    subst b
    exact hh k i bound
  · have hne : i ≠ b.val.1.val :=
      fun e => h.ne (Subtype.ext (Prod.ext (Fin.ext e) (Fin.ext eq)))
    have : b.val.1.val ≤ b.val.2.val := b.property
    obtain _ | k := k
    · omega
    have e : slot k (i + 1) (by omega : i + 1 + k ≤ n) = b := by
      refine (h.eq_or_eq (leOfHom (downStep k i hi)) ⟨?_, ?_⟩).resolve_left ?_
      · exact Nat.lt_of_le_of_ne hrow hne
      · exact show i + 1 + k ≤ b.val.2.val by omega
      · intro he
        have : i + 1 = i := congrArg (fun p => p.val.1.val) he
        omega
    generalize_proofs at e
    subst b
    exact hv k i hi

/-- Functors on the interval poset agree if they agree on slots and on both kinds
of elementary steps. The equalities in the arrow category include the endpoints. -/
public theorem interval_ext (h₀ : ∀ k i h, F.obj (slot k i h) = G.obj (slot k i h))
    (hh : ∀ k i h, Arrow.mk (F.map (acrossStep k i h)) = Arrow.mk (G.map (acrossStep k i h)))
    (hv : ∀ k i h, Arrow.mk (F.map (downStep k i h)) = Arrow.mk (G.map (downStep k i h))) :
    F = G := by
  have hobj : ∀ x, F.obj x = G.obj x := by
    intro x
    obtain ⟨k, i, hi, rfl⟩ := exists_slot x
    exact h₀ k i hi
  refine Functor.ext_of_covBy hobj (fun _ _ h => ?_)
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).mp (map_cover hh hv h)
  exact e

end CategoryTheory.UpperTriangularGrid
