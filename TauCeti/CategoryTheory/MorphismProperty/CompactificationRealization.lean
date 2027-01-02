/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationEntries

/-!
# Realizing triangular grids by compactifications

Suppose a triangular grid has horizontal arrows in `E₂`, vertical arrows in `E₁` and
commuting elementary squares. If its diagonal is the row over a given index, it is
realized by a compactification over that index. We use the distance from the diagonal
as the first argument of each entry, so deleting the diagonal shifts it by one.
-/

@[expose] public section

universe u v

namespace CategoryTheory.MorphismProperty.CompactificationRow

variable {C : Type u} [Category.{v} C] {E₂ E₁ : MorphismProperty C} {n : ℕ}

/-- An upper triangular grid in which `obj k i h` denotes the entry at `(i, i + k)`. -/
structure GapGrid (E₂ E₁ : MorphismProperty C) (n : ℕ) where
  /-- The object at distance `k` from the diagonal in row `i`. -/
  obj (k i : ℕ) (h : i + k ≤ n) : C
  /-- The arrow to the right. -/
  horiz (k i : ℕ) (h : i + (k + 1) ≤ n) : obj k i (by omega) ⟶ obj (k + 1) i h
  /-- The arrow down. -/
  vert (k i : ℕ) (h : i + (k + 1) ≤ n) : obj (k + 1) i h ⟶ obj k (i + 1) (by omega)
  /-- The two paths around each elementary square agree. -/
  comm (k i : ℕ) (h : i + (k + 2) ≤ n) :
    horiz (k + 1) i h ≫ vert (k + 1) i h = vert k i (by omega) ≫ horiz k (i + 1) (by omega)
  /-- Horizontal arrows lie in the class of first legs. -/
  horiz_mem (k i : ℕ) (h : i + (k + 1) ≤ n) : E₂ (horiz k i h)
  /-- Vertical arrows lie in the class of second legs. -/
  vert_mem (k i : ℕ) (h : i + (k + 1) ≤ n) : E₁ (vert k i h)

section

variable (R : CompactificationRow C (n + 1)) (G : GapGrid E₂ E₁ (n + 1))
  (base : R.Index)
  (ho : ∀ i : Fin (n + 2), (R.obj i).obj base = G.obj 0 i.val (by omega))
  (ha : ∀ i : Fin (n + 1), Arrow.mk ((R.arrow i).app base) =
    Arrow.mk (G.horiz 0 i.val (by omega) ≫ G.vert 0 i.val (by omega)))

/-- Remove the diagonal, keeping all the remaining entries and arrows. -/
def GapGrid.tail : GapGrid E₂ E₁ n where
  obj k i h := G.obj (k + 1) i (by omega)
  horiz k i h := G.horiz (k + 1) i (by omega)
  vert k i h := G.vert (k + 1) i (by omega)
  comm k i h := G.comm (k + 1) i (by omega)
  horiz_mem k i h := G.horiz_mem (k + 1) i (by omega)
  vert_mem k i h := G.vert_mem (k + 1) i (by omega)

/-- Factor all the arrows of the input row through the first off-diagonal entries. -/
private def firstStep : R.Step E₂ E₁ := by
  refine ⟨base, Discrete.functor (fun i ↦ G.obj 1 i.val (by omega)),
    Discrete.natTrans (fun i ↦ eqToHom (ho i.as.castSucc) ≫ G.horiz 0 i.as.val (by omega)),
    Discrete.natTrans (fun i ↦ G.vert 0 i.as.val (by omega) ≫ eqToHom (ho i.as.succ).symm),
    NatTrans.ext (funext fun i ↦ ?_), fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp (ha i.as)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans h.symm)
  · exact E₂.of_eq (G.horiz_mem 0 i.as.val (by omega)) (ho i.as.castSucc).symm rfl (by simp)
  · exact E₁.of_eq (G.vert_mem 0 i.as.val (by omega)) rfl (ho i.as.succ).symm (by simp)

include ho ha in
private lemma firstStep_arrow (i : Fin n) :
    Arrow.mk (((R.nextRow E₂ E₁).arrow i).app (R.firstStep G base ho ha)) =
      Arrow.mk (G.tail.horiz 0 i.val (by omega) ≫ G.tail.vert 0 i.val (by omega)) := by
  change Arrow.mk ((G.vert 0 i.val (by omega) ≫ eqToHom (ho i.castSucc.succ).symm) ≫
    eqToHom (ho i.castSucc.succ) ≫ G.horiz 0 (i.val + 1) (by omega)) =
      Arrow.mk (G.horiz 1 i.val (by omega) ≫ G.vert 1 i.val (by omega))
  rw [G.comm 0 i.val (by omega), Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end

/-- Every prescribed grid with the given diagonal is realized over the specified index.
The `Arrow.mk` equalities compare arrows whose endpoints agree by the object equalities. -/
theorem exists_realization (R : CompactificationRow C n) (G : GapGrid E₂ E₁ n)
    (base : R.Index)
    (ho : ∀ i : Fin (n + 1), (R.obj i).obj base = G.obj 0 i.val (by omega))
    (ha : ∀ i : Fin n, Arrow.mk ((R.arrow i).app base) =
      Arrow.mk (G.horiz 0 i.val (by omega) ≫ G.vert 0 i.val (by omega))) :
    ∃ d : R.compactifications E₂ E₁, (R.projection E₂ E₁).obj d = base ∧
      (∀ k i h, (R.entry E₂ E₁ k i h).obj d = G.obj k i h) ∧
      (∀ k i h, Arrow.mk ((R.horizontalAt E₂ E₁ k i h).app d) = Arrow.mk (G.horiz k i h)) ∧
      (∀ k i h, Arrow.mk ((R.verticalAt E₂ E₁ k i h).app d) = Arrow.mk (G.vert k i h)) := by
  induction n with
  | zero =>
    refine ⟨base, rfl, ?_, fun _ _ h ↦ by omega, fun _ _ h ↦ by omega⟩
    intro k i h
    obtain rfl : k = 0 := by omega
    exact ho ⟨i, by omega⟩
  | succ n ih =>
    obtain ⟨d, hb, he, hh, hv⟩ := ih (R.nextRow E₂ E₁) G.tail (R.firstStep G base ho ha)
      (fun _ ↦ rfl) (R.firstStep_arrow G base ho ha)
    refine ⟨d, congrArg (R.forget E₂ E₁).obj hb, ?_, ?_, ?_⟩
    · rintro (_ | k) i h
      · exact (congrArg ((R.forget E₂ E₁ ⋙ R.obj ⟨i, by omega⟩).obj) hb).trans (ho ⟨i, by omega⟩)
      · exact he k i (by omega)
    · rintro (_ | k) i h
      · refine (congrArg (fun b ↦ Arrow.mk ((R.horizontal E₂ E₁ ⟨i, h⟩).app b)) hb).trans ?_
        exact Arrow.arrow_mk_eqToHom_comp (G.horiz 0 i h) (ho ⟨i, by omega⟩)
      · exact hh k i (by omega)
    · rintro (_ | k) i h
      · refine (congrArg (fun b ↦ Arrow.mk ((R.vertical E₂ E₁ ⟨i, h⟩).app b)) hb).trans ?_
        exact Arrow.arrow_mk_comp_eqToHom (G.vert 0 i h) (ho ⟨i + 1, by omega⟩).symm
      · exact hv k i (by omega)

end CategoryTheory.MorphismProperty.CompactificationRow
