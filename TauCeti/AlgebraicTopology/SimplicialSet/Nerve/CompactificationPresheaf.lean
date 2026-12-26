/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.IntervalCompactification

/-!
# Compactifications as a presheaf on simplices

Restriction along any simplicial operator acts on both endpoints of an interval.
It preserves the prescribed diagonal and both classes of maps. This makes the
nerves of the compactification categories into a presheaf on the category of
simplices of the ordinary nerve, with weakly contractible values.
-/

@[expose] public section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {m n : ℕ}

/-- Apply a monotone map to both endpoints of an interval. -/
def UpperTriangularGrid.reindex (α : Fin (m + 1) →o Fin (n + 1)) :
    {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ⥤
      {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  (show Monotone (fun p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ↦
    (⟨(α p.val.1, α p.val.2), α.monotone p.property⟩ :
      {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})) from
    fun _ _ h ↦ ⟨α.monotone h.1, α.monotone h.2⟩).functor

namespace MorphismProperty.IntervalCompactification

variable {C : Type u} [Category.{v} C] (E₂ E₁ : MorphismProperty C)

/-- Restrict an interval compactification to a possibly degenerate subsimplex. -/
def restrict {F : ComposableArrows C m} {G : ComposableArrows C n}
    (α : Fin (m + 1) →o Fin (n + 1)) (e : α.monotone.functor ⋙ G = F) :
    IntervalCompactification E₂ E₁ G ⥤ IntervalCompactification E₂ E₁ F where
  obj A :=
    { diagram := UpperTriangularGrid.reindex α ⋙ A.diagram
      diag := (congrArg (α.monotone.functor ⋙ ·) A.diag).trans e
      horiz := fun f h ↦ A.horiz ((UpperTriangularGrid.reindex α).map f) (congrArg α h)
      vert := fun f h ↦ A.vert ((UpperTriangularGrid.reindex α).map f) (congrArg α h) }
  map f := ⟨Functor.whiskerLeft (UpperTriangularGrid.reindex α) f.val,
    fun i ↦ f.property (α i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The composable arrows underlying an object of the category of simplices. -/
def chain (x : (nerve C).Elements) : ComposableArrows C x.obj.unop.len := x.val

/-- The category-valued presheaf on the category of simplices of the nerve. -/
def categories : (nerve C).Elements ⥤ Cat.{v, max u v} where
  obj x := Cat.of (IntervalCompactification E₂ E₁ (chain x))
  map {x y} f := (restrict E₂ E₁ (F := chain y) (G := chain x)
    f.hom.unop.toOrderHom f.map_val).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf of spaces of compactifications. -/
def presheaf : (nerve C).Elements ⥤ SSet.{max u v} :=
  categories E₂ E₁ ⋙ nerveFunctor

lemma presheaf_obj (x : (nerve C).Elements) :
    (presheaf E₂ E₁).obj x = nerve (IntervalCompactification E₂ E₁ (chain x)) := rfl

variable {E₂ E₁} [HasPullbacks C] [E₁.IsStableUnderBaseChange]
  [E₂.ContainsIdentities] [E₂.IsStableUnderComposition]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac in
/-- The compactification presheaf is objectwise weakly contractible. -/
theorem isWeaklyContractible_presheaf_obj (x : (nerve C).Elements) :
    SSet.IsWeaklyContractible ((presheaf E₂ E₁).obj x) :=
  isWeaklyContractible_nerve h₁ hfac (chain x)

end MorphismProperty.IntervalCompactification

end CategoryTheory
