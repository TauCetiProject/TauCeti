/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Successor transitions of sequence functors

A transition ending at `n + 1` splits into the transition to `n` and the last arrow. A functor
carries the transitions of a sequence functor to those of the image sequence
(`CategoryTheory.Functor.map_ofSequence_map`). Points of the stages of a sequence in a concrete
category that are compatible with its successor maps are compatible with all of its maps
(`CategoryTheory.Functor.map_homOfLE_apply_eq_of_forall_succ`).
-/

public section

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {X : ℕ → C}

/-- Split a transition of `Functor.ofSequence` at its last arrow. -/
theorem ofSequence_map_homOfLE_le_succ (f : ∀ n, X n ⟶ X (n + 1)) {i n : ℕ} (h : i ≤ n) :
    (ofSequence f).map (homOfLE (h.trans (Nat.le_succ n))) =
      (ofSequence f).map (homOfLE h) ≫ f n := by
  rw [← homOfLE_comp h (Nat.le_succ n), Functor.map_comp, ofSequence_map_homOfLE_succ]

/-- A functor carries the transitions of `Functor.ofSequence f` to those of the sequence functor
of the image arrows. -/
theorem map_ofSequence_map {D : Type*} [Category* D] (F : C ⥤ D) (f : ∀ n, X n ⟶ X (n + 1))
    {i j : ℕ} (φ : i ⟶ j) :
    F.map ((ofSequence f).map φ) = (ofSequence fun n ↦ F.map (f n)).map φ := by
  suffices ∀ (j : ℕ) (h : i ≤ j), F.map ((ofSequence f).map (homOfLE h)) =
      (ofSequence fun n ↦ F.map (f n)).map (homOfLE h) from this j (leOfHom φ)
  intro j h
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [ofSequence_map_homOfLE_le_succ _ h, F.map_comp, ih, ofSequence_map_homOfLE_le_succ _ h]

/-- Points `bₙ` of the stages of a sequence `F` in a concrete category that are compatible with its
successor maps are compatible with all of its maps: `F.map (homOfLE h) (b m) = b n` for `m ≤ n`. -/
theorem map_homOfLE_apply_eq_of_forall_succ {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (F : ℕ ⥤ C)
    {b : ∀ n, ToType (F.obj n)} (hb : ∀ n, F.map (homOfLE (n.le_add_right 1)) (b n) = b (n + 1))
    {m n : ℕ} (hmn : m ≤ n) : F.map (homOfLE hmn) (b m) = b n := by
  induction n, hmn using Nat.le_induction with
  | base => rw [Subsingleton.elim (homOfLE _) (𝟙 m), F.map_id, ConcreteCategory.id_apply]
  | succ n hmn ih =>
    rw [← homOfLE_comp hmn (n.le_add_right 1), F.map_comp, ConcreteCategory.comp_apply, ih, hb]

end CategoryTheory.Functor
