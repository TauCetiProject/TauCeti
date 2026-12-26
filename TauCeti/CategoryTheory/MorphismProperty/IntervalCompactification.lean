/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.CompactificationDiagram

/-!
# The category of interval compactifications of a chain

A compactification of a chain is a diagram on the upper triangle with that diagonal,
horizontal maps in the first class and vertical maps in the second class. Comparisons
are natural transformations with identity components on the diagonal.
-/

@[expose] public section

open CategoryTheory.UpperTriangularGrid

universe u v

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C)
  {n : ℕ} (F : ComposableArrows C n)

/-- A factorization of a chain by an upper triangular diagram. -/
@[ext]
structure IntervalCompactification where
  /-- The diagram on the poset of intervals. -/
  diagram : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ⥤ C
  /-- The prescribed diagonal. -/
  diag : UpperTriangularGrid.diagonal n ⋙ diagram = F
  /-- All horizontal maps are first legs. -/
  horiz {p q : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}} (f : p ⟶ q) :
    p.val.1 = q.val.1 → E₂ (diagram.map f)
  /-- All vertical maps are second legs. -/
  vert {p q : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}} (f : p ⟶ q) :
    p.val.2 = q.val.2 → E₁ (diagram.map f)

namespace IntervalCompactification

variable {E₂ E₁ F}

lemma obj_diag (A : IntervalCompactification E₂ E₁ F) (i : Fin (n + 1)) :
    A.diagram.obj ((UpperTriangularGrid.diagonal n).obj i) = F.obj i :=
  Functor.congr_obj A.diag i

instance : Category (IntervalCompactification E₂ E₁ F) where
  Hom A B := {f : A.diagram ⟶ B.diagram // ∀ i,
    f.app ((UpperTriangularGrid.diagonal n).obj i) =
      eqToHom ((A.obj_diag i).trans (B.obj_diag i).symm)}
  id A := ⟨𝟙 _, fun _ ↦ rfl⟩
  comp f g := ⟨f.val ≫ g.val, fun i ↦ by
    rw [NatTrans.comp_app, f.property, g.property, eqToHom_trans]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

variable (E₂ E₁ F)

/-- The faithful functor forgetting the conditions on a compactification. -/
def forget : IntervalCompactification E₂ E₁ F ⥤
    {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ⥤ C where
  obj A := A.diagram
  map f := f.val

instance : (forget E₂ E₁ F).Faithful where
  map_injective h := Subtype.ext h

lemma forget_map_diag {A B : IntervalCompactification E₂ E₁ F} (f : A ⟶ B)
    (i : Fin (n + 1)) :
    Arrow.mk (((forget E₂ E₁ F).map f).app ((UpperTriangularGrid.diagonal n).obj i)) =
      Arrow.mk (𝟙 (F.obj i)) := by
  change Arrow.mk (f.val.app ((UpperTriangularGrid.diagonal n).obj i)) = _
  refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨A.obj_diag i, B.obj_diag i, ?_⟩
  rw [Category.id_comp, eqToHom_trans]
  exact f.property i

/-- All components of a comparison belong to the vertical class by cancellation
against the arrow from their position to the diagonal in the same column. -/
lemma comparison_mem (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z),
    E₁ p → (E₁ (q ≫ p) ↔ E₁ q)) {A B : IntervalCompactification E₂ E₁ F} (f : A ⟶ B)
    (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) :
    E₁ (((forget E₂ E₁ F).map f).app p) := by
  let g : p ⟶ (UpperTriangularGrid.diagonal n).obj p.val.2 := homOfLE ⟨p.property, le_rfl⟩
  change E₁ (f.val.app p)
  apply (h₁ _ _ (B.vert g rfl)).mp
  rw [← f.val.naturality, f.property]
  have aux {X Y Z : C} (a : X ⟶ Y) (e : Y = Z) (ha : E₁ a) : E₁ (a ≫ eqToHom e) := by
    subst Z
    simpa using ha
  exact aux _ _ (A.vert g rfl)

variable [E₂.ContainsIdentities] [E₁.ContainsIdentities]
  [E₂.IsStableUnderComposition] [E₁.IsStableUnderComposition]

open CompactificationRow triangularCompactification

/-- Realize the successive factorizations as an interval compactification. -/
def ofTriangle : triangularCompactification E₂ E₁ F ⥤ IntervalCompactification E₂ E₁ F where
  obj d :=
    { diagram := (triangularCompactification.diagram E₂ E₁ F).obj d
      diag := diagonal_diagram E₂ E₁ F d
      horiz := (initial F).diagram_map_horiz_mem E₂ E₁ d
      vert := (initial F).diagram_map_vert_mem E₂ E₁ d }
  map f := ⟨(triangularCompactification.diagram E₂ E₁ F).map f, fun i ↦ by
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp (diagram_map_diag E₂ E₁ F f i)
    rw [Category.id_comp, eqToHom_trans] at h
    exact h⟩
  map_id d := Subtype.ext ((triangularCompactification.diagram E₂ E₁ F).map_id d)
  map_comp f g := Subtype.ext ((triangularCompactification.diagram E₂ E₁ F).map_comp f g)

@[simp]
lemma ofTriangle_forget :
    ofTriangle E₂ E₁ F ⋙ forget E₂ E₁ F = triangularCompactification.diagram E₂ E₁ F := rfl

end IntervalCompactification

end CategoryTheory.MorphismProperty
