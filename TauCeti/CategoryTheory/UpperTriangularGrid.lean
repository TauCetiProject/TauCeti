/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Order.Fin.Basic

/-!
# Upper triangular grids in a category

A diagram indexed by the pairs `(i, j)` with `0 ≤ i ≤ j ≤ n` can be specified by its
adjacent horizontal and vertical maps and the commutativity of the elementary squares.
The associated functor moves horizontally first, then vertically. Commutativity of
larger rectangles shows that this construction preserves composition.
-/

@[expose] public section

universe u v

namespace CategoryTheory

/-- An upper triangular array of objects with commuting elementary squares. -/
structure UpperTriangularGrid (C : Type u) [Category.{v} C] (n : ℕ) where
  /-- The entry in row `i`, column `j`. -/
  obj (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) : C
  /-- An adjacent horizontal map. -/
  horiz (i j : ℕ) (h : i ≤ j) (hj : j < n) :
    obj i j h hj.le ⟶ obj i (j + 1) (Nat.le_succ_of_le h) hj
  /-- An adjacent vertical map. -/
  vert (i j : ℕ) (h : i < j) (hj : j ≤ n) :
    obj i j h.le hj ⟶ obj (i + 1) j h hj
  /-- The two paths around each elementary square agree. -/
  comm (i j : ℕ) (h : i < j) (hj : j < n) :
    horiz i j h.le hj ≫ vert i (j + 1) (Nat.lt_succ_of_lt h) hj =
      vert i j h hj.le ≫ horiz (i + 1) j h hj

namespace UpperTriangularGrid

variable {C : Type u} [Category.{v} C] {n : ℕ} (G : UpperTriangularGrid C n)

/-- The composite from column `j` to column `k` in row `i`. -/
def horizMap (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    G.obj i j hij (hjk.trans hk) ⟶ G.obj i k (hij.trans hjk) hk :=
  Nat.leRec (motive := fun l h ↦ ∀ hl : l ≤ n,
      G.obj i j hij (h.trans hl) ⟶ G.obj i l (hij.trans h) hl)
    (fun _ ↦ 𝟙 _) (fun l h f hl ↦ f (by omega) ≫ G.horiz i l (hij.trans h) hl) hjk hk

/-- The composite from row `i` to row `j` in column `k`. -/
def vertMap (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    G.obj i k (hij.trans hjk) hk ⟶ G.obj j k hjk hk :=
  Nat.leRec (motive := fun l h ↦ ∀ hl : l ≤ k,
      G.obj i k (h.trans hl) hk ⟶ G.obj l k hl hk)
    (fun _ ↦ 𝟙 _) (fun l _ f hl ↦ f (by omega) ≫ G.vert l k hl hk) hij hjk

@[simp]
lemma horizMap_self (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    G.horizMap i j j hij le_rfl hj = 𝟙 _ := by
  rw [horizMap, Nat.leRec_self]

@[simp]
lemma vertMap_self (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    G.vertMap i i j le_rfl hij hj = 𝟙 _ := by
  rw [vertMap, Nat.leRec_self]

lemma horizMap_succ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    G.horizMap i j (k + 1) hij (Nat.le_succ_of_le hjk) hk =
      G.horizMap i j k hij hjk hk.le ≫ G.horiz i k (hij.trans hjk) hk := by
  rw [horizMap, Nat.leRec_succ _ _ hjk]
  rfl

lemma vertMap_succ (i j k : ℕ) (hij : i ≤ j) (hjk : j < k) (hk : k ≤ n) :
    G.vertMap i (j + 1) k (Nat.le_succ_of_le hij) hjk hk =
      G.vertMap i j k hij hjk.le hk ≫ G.vert j k hjk hk := by
  rw [vertMap, Nat.leRec_succ _ _ hij]
  rfl

@[reassoc]
lemma horizMap_comp (i j k l : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hl : l ≤ n) :
    G.horizMap i j k hij hjk (hkl.trans hl) ≫ G.horizMap i k l (hij.trans hjk) hkl hl =
      G.horizMap i j l hij (hjk.trans hkl) hl := by
  induction l, hkl using Nat.le_induction with
  | base => rw [G.horizMap_self, Category.comp_id]
  | succ l hkl ih =>
    rw [G.horizMap_succ i k l _ hkl, G.horizMap_succ i j l _ (hjk.trans hkl),
      ← Category.assoc, ih (by omega)]

@[reassoc]
lemma vertMap_comp (i j k l : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hl : l ≤ n) :
    G.vertMap i j l hij (hjk.trans hkl) hl ≫ G.vertMap j k l hjk hkl hl =
      G.vertMap i k l (hij.trans hjk) hkl hl := by
  induction k, hjk using Nat.le_induction with
  | base => rw [G.vertMap_self, Category.comp_id]
  | succ k hjk ih =>
    rw [G.vertMap_succ j k l hjk, G.vertMap_succ i k l (hij.trans hjk),
      ← Category.assoc, ih (by omega)]

/-- Commutativity of a strip of height one. -/
@[reassoc]
lemma horizMap_vert (i j k : ℕ) (hij : i < j) (hjk : j ≤ k) (hk : k ≤ n) :
    G.horizMap i j k hij.le hjk hk ≫ G.vert i k (hij.trans_le hjk) hk =
      G.vert i j hij (hjk.trans hk) ≫ G.horizMap (i + 1) j k hij hjk hk := by
  induction k, hjk using Nat.le_induction with
  | base => rw [G.horizMap_self, G.horizMap_self, Category.id_comp, Category.comp_id]
  | succ k hjk ih =>
    rw [G.horizMap_succ i j k _ hjk, G.horizMap_succ (i + 1) j k _ hjk, Category.assoc,
      G.comm i k (hij.trans_le hjk), ← Category.assoc, ih (by omega), Category.assoc]

/-- All rectangles contained in the upper triangle commute. -/
@[reassoc]
lemma horizMap_vertMap (i j k l : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hl : l ≤ n) :
    G.horizMap i k l (hij.trans hjk) hkl hl ≫ G.vertMap i j l hij (hjk.trans hkl) hl =
      G.vertMap i j k hij hjk (hkl.trans hl) ≫ G.horizMap j k l hjk hkl hl := by
  induction j, hij using Nat.le_induction with
  | base => rw [G.vertMap_self, G.vertMap_self, Category.comp_id, Category.id_comp]
  | succ j hij ih =>
    rw [G.vertMap_succ i j l hij, G.vertMap_succ i j k hij, ← Category.assoc,
      ih (by omega), Category.assoc, G.horizMap_vert j k l hjk, Category.assoc]

/-- The position with coordinates `(i, j)` in the upper triangle. -/
def pos (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  ⟨(⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩, ⟨j, Nat.lt_succ_of_le hj⟩), hij⟩

/-- The diagram associated to the grid, moving horizontally and then vertically. -/
def toFunctor : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ⥤ C where
  obj p := G.obj p.val.1 p.val.2 p.property (Nat.le_of_lt_succ p.val.2.isLt)
  map {p q} f :=
    G.horizMap p.val.1 p.val.2 q.val.2 p.property (leOfHom f).2 (Nat.le_of_lt_succ q.val.2.isLt) ≫
    G.vertMap p.val.1 q.val.1 q.val.2 (leOfHom f).1 q.property (Nat.le_of_lt_succ q.val.2.isLt)
  map_id p := by rw [G.horizMap_self, G.vertMap_self, Category.id_comp]
  map_comp {p q r} f g := by
    rw [Category.assoc, ← G.horizMap_vertMap_assoc _ _ _ _ (leOfHom f).1 q.property
      (leOfHom g).2, G.vertMap_comp, ← Category.assoc, G.horizMap_comp]

@[simp]
lemma toFunctor_obj (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    G.toFunctor.obj (pos i j hij hj) = G.obj i j hij hj := rfl

lemma toFunctor_map_horizMap (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    G.toFunctor.map (homOfLE (show pos i j hij (hjk.trans hk) ≤ pos i k (hij.trans hjk) hk
      from ⟨le_rfl, hjk⟩)) = G.horizMap i j k hij hjk hk := by
  change G.horizMap i j k hij hjk hk ≫ G.vertMap i i k le_rfl (hij.trans hjk) hk = _
  rw [G.vertMap_self, Category.comp_id]

lemma toFunctor_map_vertMap (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    G.toFunctor.map (homOfLE (show pos i k (hij.trans hjk) hk ≤ pos j k hjk hk
      from ⟨hij, le_rfl⟩)) = G.vertMap i j k hij hjk hk := by
  change G.horizMap i k k (hij.trans hjk) le_rfl hk ≫ G.vertMap i j k hij hjk hk = _
  rw [G.horizMap_self, Category.id_comp]

lemma toFunctor_map_horiz (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    G.toFunctor.map (homOfLE (show pos i j hij hj.le ≤ pos i (j + 1) (Nat.le_succ_of_le hij) hj
      from ⟨le_rfl, Nat.le_succ _⟩)) = G.horiz i j hij hj := by
  rw [G.toFunctor_map_horizMap i j _ hij (Nat.le_succ _), G.horizMap_succ i j j _ le_rfl,
    G.horizMap_self, Category.id_comp]

lemma toFunctor_map_vert (i j : ℕ) (hij : i < j) (hj : j ≤ n) :
    G.toFunctor.map (homOfLE (show pos i j hij.le hj ≤ pos (i + 1) j hij hj
      from ⟨Nat.le_succ _, le_rfl⟩)) = G.vert i j hij hj := by
  rw [G.toFunctor_map_vertMap i _ j (Nat.le_succ _), G.vertMap_succ i i j le_rfl,
    G.vertMap_self, Category.id_comp]

/-- Consecutive entries on the diagonal are joined by a horizontal and a vertical step. -/
lemma toFunctor_map_diag (i : ℕ) (hi : i < n) :
    G.toFunctor.map (homOfLE (show pos i i le_rfl hi.le ≤ pos (i + 1) (i + 1) le_rfl hi
      from ⟨Nat.le_succ _, Nat.le_succ _⟩)) =
      G.horiz i i le_rfl hi ≫ G.vert i (i + 1) (Nat.lt_succ_self _) hi := by
  rw [← G.toFunctor_map_horiz, ← G.toFunctor_map_vert]
  exact G.toFunctor.map_comp (homOfLE (show pos i i le_rfl hi.le ≤ pos i (i + 1)
    (Nat.le_succ _) hi from ⟨le_rfl, Nat.le_succ _⟩)) (homOfLE (show pos i (i + 1)
    (Nat.le_succ _) hi ≤ pos (i + 1) (i + 1) le_rfl hi from ⟨Nat.le_succ _, le_rfl⟩))

variable {E : MorphismProperty C} [E.ContainsIdentities] [E.IsStableUnderComposition]

/-- It suffices to check a multiplicative morphism property on adjacent horizontal maps. -/
lemma horizMap_mem (h : ∀ i j hij hj, E (G.horiz i j hij hj))
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    E (G.horizMap i j k hij hjk hk) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [G.horizMap_self]
    exact E.id_mem _
  | succ k hjk ih =>
    rw [G.horizMap_succ i j k _ hjk]
    exact E.comp_mem _ _ (ih (by omega)) (h _ _ _ _)

/-- It suffices to check a multiplicative morphism property on adjacent vertical maps. -/
lemma vertMap_mem (h : ∀ i j hij hj, E (G.vert i j hij hj))
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    E (G.vertMap i j k hij hjk hk) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [G.vertMap_self]
    exact E.id_mem _
  | succ j hij ih =>
    rw [G.vertMap_succ i j k hij]
    exact E.comp_mem _ _ (ih (by omega)) (h _ _ _ _)

/-- Every horizontal arrow in the diagram has the property of the horizontal generators. -/
lemma toFunctor_map_horiz_mem (h : ∀ i j hij hj, E (G.horiz i j hij hj))
    {p q : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}} (f : p ⟶ q)
    (e : p.val.1 = q.val.1) : E (G.toFunctor.map f) := by
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain ⟨⟨i', k⟩, hq⟩ := q
  change i = i' at e
  subst i'
  have hjk : j ≤ k := (leOfHom f).2
  have hk := Nat.le_of_lt_succ k.isLt
  change E (G.horizMap i j k hp hjk hk ≫ G.vertMap i i k le_rfl hq hk)
  rw [G.vertMap_self, Category.comp_id]
  exact G.horizMap_mem h _ _ _ _ _ _

/-- Every vertical arrow in the diagram has the property of the vertical generators. -/
lemma toFunctor_map_vert_mem (h : ∀ i j hij hj, E (G.vert i j hij hj))
    {p q : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}} (f : p ⟶ q)
    (e : p.val.2 = q.val.2) : E (G.toFunctor.map f) := by
  obtain ⟨⟨i, k⟩, hp⟩ := p
  obtain ⟨⟨j, k'⟩, hq⟩ := q
  change k = k' at e
  subst k'
  have hij : i ≤ j := (leOfHom f).1
  have hk := Nat.le_of_lt_succ k.isLt
  change E (G.horizMap i k k hp le_rfl hk ≫ G.vertMap i j k hij hq hk)
  rw [G.horizMap_self, Category.id_comp]
  exact G.vertMap_mem h _ _ _ _ _ _

/-- The diagonal inclusion of a finite chain into the poset of its intervals. -/
def diagonal (n : ℕ) :
    Fin (n + 1) ⥤ {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  (show Monotone (fun i : Fin (n + 1) ↦
    (⟨(i, i), le_rfl⟩ : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})) from
    fun _ _ h ↦ ⟨h, h⟩).functor

/-- Apply a monotone map to both endpoints of an interval. -/
def reindex {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ⥤
      {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  (show Monotone (fun p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ↦
    (⟨(α p.val.1, α p.val.2), α.monotone p.property⟩ :
      {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})) from
    fun _ _ h ↦ ⟨α.monotone h.1, α.monotone h.2⟩).functor

end UpperTriangularGrid

end CategoryTheory
