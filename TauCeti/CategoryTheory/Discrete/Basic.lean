/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Discrete categories

Basic facts about the class `CategoryTheory.IsDiscrete` of categories with at most one morphism
between two objects, which then are equal.

## Main declarations

* `CategoryTheory.IsDiscrete.homRec`: dependent elimination of morphisms of a discrete
  category to identities.
* `CategoryTheory.IsDiscrete.nonempty_hom_iff`: in a discrete category there is a morphism
  between two objects if and only if they are equal.
* `CategoryTheory.Functor.map_eq_eqToHom_of_isDiscrete`: a functor out of a discrete category
  sends every morphism to an `eqToHom`.
* `CategoryTheory.IsDiscrete.naturality`, `CategoryTheory.IsDiscrete.natTrans`,
  `CategoryTheory.IsDiscrete.natIso`: every family of morphisms between two functors out of a
  discrete category is natural, so it is a natural transformation, and a family of isomorphisms is
  a natural isomorphism.
* `CategoryTheory.IsDiscrete.equivalenceOfEquiv`: a discrete category whose objects are in
  bijection with a type `α` is equivalent to `Discrete α`.
* `CategoryTheory.isDiscrete_ulift`: lifting the objects of a discrete category to a larger
  universe gives a discrete category.
-/

public section

universe w' w v

namespace CategoryTheory

/-- Dependent elimination for morphisms in a discrete category: every morphism has equal
endpoints and equals the identity. The body is exposed so it computes definitionally at
identities in dependent types. -/
@[expose, elab_as_elim]
def IsDiscrete.homRec {C : Type*} [Category* C] [IsDiscrete C]
    {motive : ∀ {a b : C}, (a ⟶ b) → Sort*}
    (id : ∀ a : C, motive (𝟙 a)) {a b : C} (f : a ⟶ b) : motive f := by
  cases IsDiscrete.eq_of_hom f
  exact (Subsingleton.elim (𝟙 a) f) ▸ id a

@[simp]
theorem IsDiscrete.homRec_id {C : Type*} [Category* C] [IsDiscrete C]
    {motive : ∀ {a b : C}, (a ⟶ b) → Sort*}
    (id : ∀ a : C, motive (𝟙 a)) (a : C) :
    @IsDiscrete.homRec C _ _ motive id a a (𝟙 a) = id a := (rfl)

/-- In a discrete category there is a morphism between two objects if and only if they are
equal. -/
@[simp]
lemma IsDiscrete.nonempty_hom_iff {D : Type*} [Category* D] [IsDiscrete D] {x y : D} :
    Nonempty (x ⟶ y) ↔ x = y :=
  ⟨fun ⟨f⟩ ↦ IsDiscrete.eq_of_hom f, fun h ↦ ⟨eqToHom h⟩⟩

/-- Every family of morphisms between two functors out of a discrete category is natural. -/
lemma IsDiscrete.naturality {D E : Type*} [Category* D] [Category* E] [IsDiscrete D]
    {G H : D ⥤ E} (app : ∀ a, G.obj a ⟶ H.obj a) {a b : D} (φ : a ⟶ b) :
    G.map φ ≫ app b = app a ≫ H.map φ := by
  obtain rfl := IsDiscrete.eq_of_hom φ
  obtain rfl := Subsingleton.elim φ (𝟙 a)
  simp

/-- A functor out of a discrete category sends every morphism to an `eqToHom`. -/
lemma Functor.map_eq_eqToHom_of_isDiscrete {D E : Type*} [Category* D] [Category* E]
    [IsDiscrete D] (P : D ⥤ E) {a b : D} (φ : a ⟶ b) :
    P.map φ = eqToHom (congrArg P.obj (IsDiscrete.eq_of_hom φ)) := by
  obtain rfl := IsDiscrete.eq_of_hom φ
  obtain rfl := Subsingleton.elim φ (𝟙 a)
  simp

/-- The natural transformation between two functors out of a discrete category given by a family
of morphisms; naturality is automatic by `IsDiscrete.naturality`. -/
@[expose, simps] def IsDiscrete.natTrans {D E : Type*} [Category* D] [Category* E] [IsDiscrete D]
    {G H : D ⥤ E} (app : ∀ a, G.obj a ⟶ H.obj a) : G ⟶ H where
  app := app
  naturality _ _ φ := IsDiscrete.naturality app φ

/-- The natural isomorphism between two functors out of a discrete category given by a family of
isomorphisms; naturality is automatic by `IsDiscrete.naturality`. -/
@[expose] def IsDiscrete.natIso {D E : Type*} [Category* D] [Category* E] [IsDiscrete D]
    {G H : D ⥤ E} (app : ∀ a, G.obj a ≅ H.obj a) : G ≅ H :=
  NatIso.ofComponents app fun φ ↦ IsDiscrete.naturality (fun a ↦ (app a).hom) φ

@[simp]
lemma IsDiscrete.natIso_hom_app {D E : Type*} [Category* D] [Category* E] [IsDiscrete D]
    {G H : D ⥤ E} (app : ∀ a, G.obj a ≅ H.obj a) (a : D) :
    (IsDiscrete.natIso app).hom.app a = (app a).hom := by
  simp [IsDiscrete.natIso]

@[simp]
lemma IsDiscrete.natIso_inv_app {D E : Type*} [Category* D] [Category* E] [IsDiscrete D]
    {G H : D ⥤ E} (app : ∀ a, G.obj a ≅ H.obj a) (a : D) :
    (IsDiscrete.natIso app).inv.app a = (app a).inv := by
  simp [IsDiscrete.natIso]

/-- A discrete category whose objects are in bijection with a type `α` is equivalent to
`Discrete α`. The functor sends `⟨a⟩` to `e a` and the inverse sends `d` to `⟨e.symm d⟩`. -/
@[expose] def IsDiscrete.equivalenceOfEquiv {α D : Type*} [Category* D] [IsDiscrete D]
    (e : α ≃ D) : Discrete α ≌ D where
  functor := Discrete.functor e
  inverse :=
    { obj d := ⟨e.symm d⟩
      map f := eqToHom (congrArg (Discrete.mk ∘ e.symm) (IsDiscrete.eq_of_hom f)) }
  unitIso := IsDiscrete.natIso fun a ↦ eqToIso (congrArg Discrete.mk (e.symm_apply_apply a.as).symm)
  counitIso := IsDiscrete.natIso fun d ↦ eqToIso (e.apply_symm_apply d)
  functor_unitIso_comp _ := Subsingleton.elim _ _

@[simp]
lemma IsDiscrete.equivalenceOfEquiv_functor_obj {α D : Type*} [Category* D] [IsDiscrete D]
    (e : α ≃ D) (a : α) : (IsDiscrete.equivalenceOfEquiv e).functor.obj ⟨a⟩ = e a :=
  rfl

@[simp]
lemma IsDiscrete.equivalenceOfEquiv_inverse_obj {α D : Type*} [Category* D] [IsDiscrete D]
    (e : α ≃ D) (d : D) : (IsDiscrete.equivalenceOfEquiv e).inverse.obj d = ⟨e.symm d⟩ :=
  rfl

attribute [local instance] uliftCategory

/-- Lifting the objects of a discrete category to a larger universe gives a discrete
category. -/
instance isDiscrete_ulift (D : Type w) [Category.{v} D] [IsDiscrete D] :
    IsDiscrete (ULift.{w'} D) where
  subsingleton X Y := inferInstanceAs (Subsingleton (X.down ⟶ Y.down))
  eq_of_hom f := ULift.ext (IsDiscrete.eq_of_hom (C := D) f)

end CategoryTheory
