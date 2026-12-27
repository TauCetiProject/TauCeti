/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf

/-!
# The orbit sheaf of a sheaf with a group action

Let `G` be a sheaf of groups on a site, `X` a sheaf of sets with an action of `G`, and `i : K ⟶ G`
a morphism of sheaves of groups. The orbit sheaf `K\X` is the sheafification of the presheaf
`U ↦ K(U)\X(U)`, where `K` acts on `X` through `i`. The quotient map `X ⟶ K\X` is universal among
the `K`-invariant morphisms from `X` to sheaves of sets.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheaf X i`: the orbit sheaf `K\X`.
* `CategoryTheory.Sheaf.MulActionSheaf.toOrbitSheaf X i`: the quotient map `X ⟶ K\X`. It is locally
  surjective.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafMk i x`: the class of a section `x` of `X`.
* `CategoryTheory.Sheaf.MulActionSheaf.orbitSheafDesc u hu`: the morphism out of `K\X` induced by a
  `K`-invariant morphism `u`; `MulActionSheaf.orbitSheaf_hom_ext` is its uniqueness.
-/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Sheaf.MulActionSheaf

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K G : Sheaf J GrpCat.{w}} (X : MulActionSheaf G) (i : K ⟶ G)

/-- The presheaf of orbits `U ↦ K(U)\X(U)` of the sections of `X` under the image of
`i : K ⟶ G`. -/
private def orbitPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := MulAction.orbitRel.Quotient (i.hom.app U).hom.range (X.sheaf.obj.obj U)
  map {U V} f := ↾Quotient.map' (X.sheaf.obj.map f) fun x y h ↦ by
    obtain ⟨⟨_, k, rfl⟩, rfl⟩ := h
    refine ⟨⟨_, K.obj.map f k, rfl⟩, ?_⟩
    simp only [Subgroup.smul_def, X.map_smul]
    exact congrArg (· • X.sheaf.obj.map f y) (NatTrans.naturality_apply i.hom f k)
  map_id U := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg Quotient.mk'' (by simp)
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with
    | h x => exact congrArg Quotient.mk'' (by simp)

/-- The quotient map from `X` to the presheaf of orbits. -/
private def toOrbitPresheaf : X.sheaf.obj ⟶ X.orbitPresheaf i where
  app U := ↾fun x : X.sheaf.obj.obj U ↦ Quotient.mk'' x
  naturality _ _ _ := rfl

variable [HasWeakSheafify J (Type w)]

/-- The orbit sheaf `K\X`: the sheafification of the presheaf of orbits `U ↦ K(U)\X(U)`. Use
`toOrbitSheaf`, `orbitSheafMk`, `orbitSheafDesc` and `orbitSheaf_hom_ext` rather than unfolding
it. -/
def orbitSheaf : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (X.orbitPresheaf i)

/-- The quotient map `X ⟶ K\X`. -/
def toOrbitSheaf : X.sheaf ⟶ X.orbitSheaf i :=
  ObjectProperty.homMk (X.toOrbitPresheaf i ≫ toSheafify J (X.orbitPresheaf i))

/-- Every section of the orbit sheaf is locally the class of a section of `X`. -/
instance isLocallySurjective_toOrbitSheaf [J.WEqualsLocallyBijective (Type w)] :
    IsLocallySurjective (X.toOrbitSheaf i) := by
  have hq : Presheaf.IsLocallySurjective J (X.toOrbitPresheaf i) :=
    Presheaf.isLocallySurjective_of_surjective J _ fun U ↦ Quotient.mk''_surjective
  have hs : Presheaf.IsLocallySurjective J (toSheafify J (X.orbitPresheaf i)) :=
    (J.W_toSheafify (X.orbitPresheaf i)).isLocallySurjective
  exact Presheaf.isLocallySurjective_comp J (X.toOrbitPresheaf i)
    (toSheafify J (X.orbitPresheaf i))

variable {X}

/-- The class in the orbit sheaf of a section of `X`. -/
def orbitSheafMk {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) : (X.orbitSheaf i).obj.obj U :=
  (X.toOrbitSheaf i).hom.app U x

/-- The quotient map sends a section to its class. -/
@[simp]
theorem toOrbitSheaf_hom_app {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (X.toOrbitSheaf i).hom.app U x = orbitSheafMk i x :=
  (rfl)

variable {i}

/-- Restriction of the class of a section is the class of the restricted section. -/
@[simp]
theorem orbitSheaf_map_orbitSheafMk {U V : Cᵒᵖ} (f : U ⟶ V) (x : X.sheaf.obj.obj U) :
    (X.orbitSheaf i).obj.map f (orbitSheafMk i x) = orbitSheafMk i (X.sheaf.obj.map f x) :=
  (NatTrans.naturality_apply (X.toOrbitSheaf i).hom f x).symm

/-- A section of `K` does not change the class in the orbit sheaf. -/
@[simp]
theorem orbitSheafMk_smul {U : Cᵒᵖ} (k : K.obj.obj U) (x : X.sheaf.obj.obj U) :
    orbitSheafMk i (i.hom.app U k • x) = orbitSheafMk i x :=
  congrArg ((toSheafify J (X.orbitPresheaf i)).app U) (Quotient.sound' ⟨⟨_, k, rfl⟩, rfl⟩)

/-- Two maps out of the orbit sheaf are equal if they agree on the classes of sections. -/
theorem orbitSheaf_hom_ext {Y : Sheaf J (Type w)} {f f' : X.orbitSheaf i ⟶ Y}
    (h : ∀ (U : Cᵒᵖ) (x : X.sheaf.obj.obj U),
      f.hom.app U (orbitSheafMk i x) = f'.hom.app U (orbitSheafMk i x)) : f = f' := by
  refine ObjectProperty.hom_ext _ (sheafify_hom_ext J _ _ Y.property ?_)
  ext U q
  induction q using Quotient.inductionOn with
  | h x => exact h U x

/-- A `K`-invariant morphism `u : X ⟶ Y` to a sheaf of sets factors through the orbit sheaf,
sending the class of `x` to `u x`. -/
def orbitSheafDesc {Y : Sheaf J (Type w)} (u : X.sheaf ⟶ Y)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • x) = u.hom.app U x) : X.orbitSheaf i ⟶ Y :=
  ObjectProperty.homMk (sheafifyLift J
    { app U := ↾_root_.Quotient.lift (fun x ↦ u.hom.app U x) (by
        rintro _ x ⟨⟨_, k, rfl⟩, rfl⟩
        exact hu U k x)
      naturality U V f := by
        ext q
        induction q using Quotient.inductionOn with
        | h x => exact NatTrans.naturality_apply u.hom f x }
    Y.property)

/-- The morphism induced by a `K`-invariant `u` restricts to `u` along the quotient map. -/
@[reassoc (attr := simp)]
theorem toOrbitSheaf_orbitSheafDesc {Y : Sheaf J (Type w)} (u : X.sheaf ⟶ Y)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • x) = u.hom.app U x) :
    X.toOrbitSheaf i ≫ orbitSheafDesc u hu = u := by
  ext U x
  exact congrArg (fun t : X.orbitPresheaf i ⟶ Y.obj ↦ t.app U (Quotient.mk'' x))
    (toSheafify_sheafifyLift J _ Y.property)

/-- Elementwise form of `toOrbitSheaf_orbitSheafDesc`. -/
@[simp]
theorem orbitSheafDesc_hom_app_orbitSheafMk {Y : Sheaf J (Type w)} (u : X.sheaf ⟶ Y)
    (hu : ∀ (U : Cᵒᵖ) (k : K.obj.obj U) (x : X.sheaf.obj.obj U),
      u.hom.app U (i.hom.app U k • x) = u.hom.app U x) {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    (orbitSheafDesc u hu).hom.app U (orbitSheafMk i x) = u.hom.app U x :=
  congrArg (fun t ↦ t.hom.app U x) (toOrbitSheaf_orbitSheafDesc u hu)

end CategoryTheory.Sheaf.MulActionSheaf
