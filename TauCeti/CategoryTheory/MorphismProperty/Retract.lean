/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Stability under retracts of induced morphism properties

If a class of morphisms of a category is stable under retracts, then so are the classes which it
induces on the categories `Over X` and `Under X`, and so is the class of the morphisms of arrows
both of whose components lie in the given class. The classes induced on a product of two
categories, or of a family of categories, by classes which are stable under retracts are stable
under retracts.

A morphism that sits in front of a morphism of `W`, in a ladder of two commutative squares whose
rows compose to isomorphisms, is a retract of it (`CategoryTheory.RetractArrow.ofLadder`), hence
lies in `W` (`CategoryTheory.MorphismProperty.of_ladder_isIso_comp`).
-/

public section

universe w v v' u u'

namespace CategoryTheory

/-- In a ladder of two commutative squares with vertical maps `a`, `b` and `c` whose rows compose
to isomorphisms, `a` is a retract of `b`: the first square is the inclusion, and the second one
followed by the inverses of the composites of the rows is the retraction. -/
@[expose, simps]
noncomputable def RetractArrow.ofLadder {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    {u₁ : X₁ ⟶ Y₁} {v₁ : Y₁ ⟶ Z₁} {u₂ : X₂ ⟶ Y₂} {v₂ : Y₂ ⟶ Z₂} {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂}
    {c : Z₁ ⟶ Z₂} (hu : u₁ ≫ b = a ≫ u₂) (hv : v₁ ≫ c = b ≫ v₂) [IsIso (u₁ ≫ v₁)]
    [IsIso (u₂ ≫ v₂)] : RetractArrow a b where
  i := Arrow.homMk u₁ u₂ hu
  r := Arrow.homMk (v₁ ≫ inv (u₁ ≫ v₁)) (v₂ ≫ inv (u₂ ≫ v₂)) <| by
    have hw : inv (u₁ ≫ v₁) ≫ a = c ≫ inv (u₂ ≫ v₂) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, Category.assoc u₁, hv,
        reassoc_of% hu]
    simp only [Arrow.mk_hom, Category.assoc, hw, reassoc_of% hv]
  retract := by ext <;> simp [← Category.assoc]

end CategoryTheory

namespace CategoryTheory.MorphismProperty

section Comma

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsStableUnderRetracts] (X : C)

/-- If `W` is stable under retracts, then so is the class it induces on `Over X`. -/
instance IsStableUnderRetracts.over : (W.over (X := X)).IsStableUnderRetracts := by
  rw [over_eq_inverseImage]
  infer_instance

/-- If `W` is stable under retracts, then so is the class it induces on `Under X`. -/
instance IsStableUnderRetracts.under : (W.under (X := X)).IsStableUnderRetracts := by
  rw [under_eq_inverseImage]
  infer_instance

end Comma

/-- If `W` is stable under retracts, then so is the class of the morphisms of arrows both of whose
components lie in `W`. -/
instance IsStableUnderRetracts.arrow {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    [W.IsStableUnderRetracts] : W.arrow.IsStableUnderRetracts where
  of_retract h hg :=
    ⟨of_retract (h.map Arrow.leftFunc) hg.1, of_retract (h.map Arrow.rightFunc) hg.2⟩

/-- The product of two classes of morphisms which are stable under retracts is stable under
retracts. -/
instance IsStableUnderRetracts.prod {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : MorphismProperty C) (W' : MorphismProperty D) [W.IsStableUnderRetracts]
    [W'.IsStableUnderRetracts] : (W.prod W').IsStableUnderRetracts where
  of_retract h hg :=
    ⟨of_retract (h.map (Prod.fst C D)) hg.1, of_retract (h.map (Prod.snd C D)) hg.2⟩

/-- The product of a family of classes of morphisms which are stable under retracts is stable under
retracts. -/
instance IsStableUnderRetracts.pi {J : Type w} {C : J → Type u} [∀ j, Category.{v} (C j)]
    (W : ∀ j, MorphismProperty (C j)) [∀ j, (W j).IsStableUnderRetracts] :
    (MorphismProperty.pi W).IsStableUnderRetracts where
  of_retract h hg j := of_retract (h.map (Pi.eval C j)) (hg j)

/-- In a ladder of two commutative squares with vertical maps `a`, `b` and `c` whose rows compose
to isomorphisms, `a` lies in every class of morphisms which contains `b` and is stable under
retracts, by `CategoryTheory.RetractArrow.ofLadder`. -/
theorem of_ladder_isIso_comp {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    [W.IsStableUnderRetracts] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} {u₁ : X₁ ⟶ Y₁} {v₁ : Y₁ ⟶ Z₁} {u₂ : X₂ ⟶ Y₂}
    {v₂ : Y₂ ⟶ Z₂} {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂} {c : Z₁ ⟶ Z₂} (hu : u₁ ≫ b = a ≫ u₂)
    (hv : v₁ ≫ c = b ≫ v₂) [IsIso (u₁ ≫ v₁)] [IsIso (u₂ ≫ v₂)] (hb : W b) : W a :=
  W.of_retract (RetractArrow.ofLadder hu hv) hb

end CategoryTheory.MorphismProperty
