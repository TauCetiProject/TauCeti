/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationEntries
public import TauCeti.CategoryTheory.UpperTriangularGrid

/-!
# The diagram associated to a triangular compactification

The elementary arrows in each layer define an upper triangular grid valued in
the category of diagrams on the indexing category of compactifications.
Evaluating at one compactification produces its diagram on the interval poset.
-/

open CategoryTheory.UpperTriangularGrid

universe u v

namespace CategoryTheory.UpperTriangularGrid

variable {n : ℕ}

/-- Position indexed by distance from the diagonal. -/
@[expose]
public def slot (k i : ℕ) (h : i + k ≤ n) : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  pos i (i + k) (Nat.le_add_right _ _) h

/-- The horizontal step increasing the distance from the diagonal. -/
@[expose]
public def acrossStep (k i : ℕ) (h : i + (k + 1) ≤ n) :
    slot k i (by omega) ⟶ slot (k + 1) i h :=
  homOfLE ⟨le_rfl, Nat.le_succ _⟩

/-- The vertical step returning to the preceding layer. -/
@[expose]
public def downStep (k i : ℕ) (h : i + (k + 1) ≤ n) :
    slot (k + 1) i h ⟶ slot k (i + 1) (by omega) :=
  homOfLE ⟨Nat.le_succ _, show i + (k + 1) ≤ i + 1 + k by omega⟩

end CategoryTheory.UpperTriangularGrid

namespace CategoryTheory.MorphismProperty.CompactificationRow

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C)
  {n : ℕ} (R : CompactificationRow C n)

-- Allow either endpoint to be indexed by the difference of its coordinates.
private def across (i a b : ℕ) (ha : i + a ≤ n) (hb : i + b ≤ n) (e : b = a + 1) :
    R.entry E₂ E₁ a i ha ⟶ R.entry E₂ E₁ b i hb := by
  subst b
  exact R.horizontalAt E₂ E₁ a i hb

private def down (i a b : ℕ) (ha : i + a ≤ n) (hb : i + 1 + b ≤ n) (e : a = b + 1) :
    R.entry E₂ E₁ a i ha ⟶ R.entry E₂ E₁ b (i + 1) hb := by
  subst a
  exact R.verticalAt E₂ E₁ b i ha

private lemma comm (i a b c d : ℕ) (ha : i + a ≤ n) (hb : i + b ≤ n)
    (hc : i + 1 + c ≤ n) (hd : i + 1 + d ≤ n)
    (e : b = a + 1) (f : a = c + 1) (g : d = c + 1) :
    R.across E₂ E₁ i a b ha hb e ≫ R.down E₂ E₁ i b d hb hd (by omega) =
    R.down E₂ E₁ i a c ha hc f ≫ R.across E₂ E₁ (i + 1) c d hc hd g := by
  subst b a d
  exact R.square E₂ E₁ c i hb

/-- The universal upper triangular grid, before evaluation at an individual
compactification. -/
public def grid : UpperTriangularGrid (R.compactifications E₂ E₁ ⥤ C) n where
  obj i j h hj := R.entry E₂ E₁ (j - i) i (by omega)
  horiz i j h hj := R.across E₂ E₁ i (j - i) (j + 1 - i) _ _ (by omega)
  vert i j h hj := R.down E₂ E₁ i (j - i) (j - (i + 1)) _ _ (by omega)
  comm i j h hj := R.comm E₂ E₁ i (j - i) (j + 1 - i) (j - (i + 1)) (j + 1 - (i + 1))
    _ _ _ _ (by omega) (by omega) (by omega)

/-- The diagram carried by a compactification, functorial in all comparison maps. -/
@[expose]
public def diagram :
    R.compactifications E₂ E₁ ⥤ {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ⥤ C :=
  (R.grid E₂ E₁).toFunctor.flip

variable (d : R.compactifications E₂ E₁)

public lemma diagram_obj_obj (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) :
    ((R.diagram E₂ E₁).obj d).obj (pos i j h hj) =
      (R.entry E₂ E₁ (j - i) i (by omega)).obj d := (rfl)

private lemma across_mem (i a b : ℕ) (ha : i + a ≤ n) (hb : i + b ≤ n) (e : b = a + 1) :
    E₂ ((R.across E₂ E₁ i a b ha hb e).app d) := by
  subst b
  exact (R.legs_mem E₂ E₁ a i hb d).1

private lemma down_mem (i a b : ℕ) (ha : i + a ≤ n) (hb : i + 1 + b ≤ n) (e : a = b + 1) :
    E₁ ((R.down E₂ E₁ i a b ha hb e).app d) := by
  subst a
  exact (R.legs_mem E₂ E₁ b i ha d).2

section Maps

variable {p q : {x : Fin (n + 1) × Fin (n + 1) // x.1 ≤ x.2}}

/-- Every horizontal map of the resulting interval diagram belongs to `E₂`. -/
public lemma diagram_map_horiz_mem [E₂.ContainsIdentities] [E₂.IsStableUnderComposition]
    (f : p ⟶ q) (e : p.val.1 = q.val.1) :
    E₂ (((R.diagram E₂ E₁).obj d).map f) := by
  let ev := (evaluation (R.compactifications E₂ E₁) C).obj d
  exact (R.grid E₂ E₁).toFunctor_map_horiz_mem (E := E₂.inverseImage ev)
    (fun i j h hj ↦ R.across_mem E₂ E₁ d i (j - i) (j + 1 - i)
      (by omega) (by omega) (by omega)) f e

/-- Every vertical map of the resulting interval diagram belongs to `E₁`. -/
public lemma diagram_map_vert_mem [E₁.ContainsIdentities] [E₁.IsStableUnderComposition]
    (f : p ⟶ q) (e : p.val.2 = q.val.2) :
    E₁ (((R.diagram E₂ E₁).obj d).map f) := by
  let ev := (evaluation (R.compactifications E₂ E₁) C).obj d
  exact (R.grid E₂ E₁).toFunctor_map_vert_mem (E := E₁.inverseImage ev)
    (fun i j h hj ↦ R.down_mem E₂ E₁ d i (j - i) (j - (i + 1))
      (by omega) (by omega) (by omega)) f e

/-- Every component of a comparison is vertical if this holds on the starting row. -/
public lemma diagram_map_mem (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z),
    E₁ p → (E₁ (q ≫ p) ↔ E₁ q)) (hR : R.MapsTo E₁)
    {A B : R.compactifications E₂ E₁} (f : A ⟶ B) :
    E₁ (((R.diagram E₂ E₁).map f).app p) :=
  R.entry_map_mem E₂ E₁ h₁ hR (p.val.2.val - p.val.1.val) p.val.1 (by
    have : p.val.1.val ≤ p.val.2.val := p.property
    omega) f

end Maps

private lemma diag_aux (i a b c : ℕ) (hi : i < n) (ha : a = 0) (hb : b = 1) (hc : c = 0) :
    Arrow.mk (((R.across E₂ E₁ i a b (by omega) (by omega) (by omega)) ≫
      R.down E₂ E₁ i b c (by omega) (by omega) (by omega)).app d) =
    Arrow.mk ((R.arrow ⟨i, hi⟩).app ((R.projection E₂ E₁).obj d)) := by
  subst a b c
  exact congrArg Arrow.mk (NatTrans.congr_app (R.horizontalAt_verticalAt E₂ E₁ i hi) d)

/-- Adjacent diagonal arrows are precisely the arrows in the original row. -/
public lemma diagram_map_diag (i : ℕ) (hi : i < n) :
    Arrow.mk (((R.diagram E₂ E₁).obj d).map (homOfLE
      (show pos i i le_rfl hi.le ≤ pos (i + 1) (i + 1) le_rfl hi
        from ⟨Nat.le_succ _, Nat.le_succ _⟩))) =
    Arrow.mk ((R.arrow ⟨i, hi⟩).app ((R.projection E₂ E₁).obj d)) := by
  have h := (R.grid E₂ E₁).toFunctor_map_diag i hi
  refine (congrArg Arrow.mk (NatTrans.congr_app h d)).trans ?_
  exact R.diag_aux E₂ E₁ d i (i - i) (i + 1 - i) (i + 1 - (i + 1)) hi
    (by omega) (by omega) (by omega)

/-- Evaluation at a position indexed by distance from the diagonal. -/
public lemma diagram_obj_slot (k i : ℕ) (h : i + k ≤ n) :
    ((R.diagram E₂ E₁).obj d).obj (slot k i h) = (R.entry E₂ E₁ k i h).obj d := by
  have e (a : ℕ) (ha : a = k) : R.entry E₂ E₁ a i (by omega) = R.entry E₂ E₁ k i h := by
    subst a
    rfl
  exact congrArg (fun F ↦ F.obj d) (e (i + k - i) (by omega))

/-- The comparison at a position is the map at the corresponding layer. -/
public lemma diagram_map_slot {a b : R.compactifications E₂ E₁} (f : a ⟶ b)
    (k i : ℕ) (h : i + k ≤ n) :
    Arrow.mk (((R.diagram E₂ E₁).map f).app (slot k i h)) =
      Arrow.mk ((R.entry E₂ E₁ k i h).map f) := by
  have e (l : ℕ) (hl : l = k) : R.entry E₂ E₁ l i (by omega) = R.entry E₂ E₁ k i h := by
    subst l
    rfl
  exact congrArg (fun F ↦ Arrow.mk (F.map f)) (e (i + k - i) (by omega))

public lemma diagram_map_acrossStep (k i : ℕ) (h : i + (k + 1) ≤ n) :
    Arrow.mk (((R.diagram E₂ E₁).obj d).map (acrossStep k i h)) =
      Arrow.mk ((R.horizontalAt E₂ E₁ k i h).app d) := by
  have aux (a b : ℕ) (ha : a = k) (hb : b = k + 1) :
      Arrow.mk ((R.across E₂ E₁ i a b (by omega) (by omega) (by omega)).app d) =
      Arrow.mk ((R.horizontalAt E₂ E₁ k i h).app d) := by
    subst a b
    rfl
  have e := (R.grid E₂ E₁).toFunctor_map_horiz i (i + k) (by omega) h
  refine (congrArg Arrow.mk (NatTrans.congr_app e d)).trans ?_
  exact aux (i + k - i) (i + k + 1 - i) (by omega) (by omega)

public lemma diagram_map_downStep (k i : ℕ) (h : i + (k + 1) ≤ n) :
    Arrow.mk (((R.diagram E₂ E₁).obj d).map (downStep k i h)) =
      Arrow.mk ((R.verticalAt E₂ E₁ k i h).app d) := by
  have aux (a b : ℕ) (ha : a = k + 1) (hb : b = k) :
      Arrow.mk ((R.down E₂ E₁ i a b (by omega) (by omega) (by omega)).app d) =
      Arrow.mk ((R.verticalAt E₂ E₁ k i h).app d) := by
    subst a b
    rfl
  have e := (R.grid E₂ E₁).toFunctor_map_vert i (i + k + 1) (by omega) h
  have e' : pos (i + 1) (i + k + 1) (by omega) h = slot k (i + 1) (by omega) := by
    simp [slot, pos, Nat.add_right_comm i k 1]
  have eq : ∀ {x y z : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}}
      (f : x ⟶ y) (g : x ⟶ z), y = z →
      Arrow.mk (((R.diagram E₂ E₁).obj d).map f) = Arrow.mk (((R.diagram E₂ E₁).obj d).map g) := by
    intro x y z f g he
    subst z
    rw [Subsingleton.elim f g]
  refine (eq (downStep k i h) (homOfLE (show slot (k + 1) i h ≤
    pos (i + 1) (i + k + 1) (by omega) h from ⟨Nat.le_succ i, le_rfl⟩)) e'.symm).trans ?_
  refine (congrArg Arrow.mk (NatTrans.congr_app e d)).trans ?_
  exact aux (i + k + 1 - i) (i + k + 1 - (i + 1)) (by omega) (by omega)

end CategoryTheory.MorphismProperty.CompactificationRow
