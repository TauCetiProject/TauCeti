/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.SmallObject.Construction

/-!
# Functoriality of the one-step small object construction

For a family `f` of morphisms, the one-step construction of the small object argument attaches to a
morphism `π` one cell for every commutative square from a member of `f` to `π`. These squares are
the elements of `SmallObject.FunctorObjIndex f π`. This file records that they depend functorially
on `π` as an object of the arrow category (`SmallObject.FunctorObjIndex.map`), and describes the
middle object of the construction as a functor of `π`: it is the pushout, in the category of
functors `Arrow C ⥤ C`, of the coproduct of the generators over all squares along the map to the
source of `π` (`SmallObject.isPushout_functor_comp_leftFunc`).

## Main declarations

* `SmallObject.squareCoproduct`: for a family `X` of objects, the functor sending `π` to the
  coproduct of the objects `X x.i` over all squares `x` from a member of `f` to `π`.
* `SmallObject.squareCoproductTop`, `SmallObject.squareCoproductLeft`, `SmallObject.ιFunctorLeft`,
  `SmallObject.ρFunctorLeft`: the four maps of the pushout square, as natural transformations.
* `SmallObject.isPushout_functor_comp_leftFunc`: they form a pushout square of functors.
-/

public section

universe v u uι

namespace CategoryTheory

open Limits

namespace SmallObject

variable {C : Type u} [Category.{v} C] {ι : Type uι} {A B : ι → C} (f : ∀ i, A i ⟶ B i)

namespace FunctorObjIndex

/-- Equality of square indices is determined by their generator and boundary maps. -/
lemma ext {π : Arrow C} {i : ι} {t₁ t₂ : A i ⟶ π.left} {b₁ b₂ : B i ⟶ π.right}
    {w₁ : t₁ ≫ π.hom = f i ≫ b₁} {w₂ : t₂ ≫ π.hom = f i ≫ b₂}
    (ht : t₁ = t₂) (hb : b₁ = b₂) :
    (FunctorObjIndex.mk i t₁ b₁ w₁ : FunctorObjIndex f π.hom) =
      FunctorObjIndex.mk i t₂ b₂ w₂ := by
  subst ht
  subst hb
  rfl

/-- Postcomposition of a commutative square from a generator to `π` with a morphism of arrows
`τ : π ⟶ π'`. -/
abbrev map {π π' : Arrow C} (τ : π ⟶ π') (x : FunctorObjIndex f π.hom) :
    FunctorObjIndex f π'.hom :=
  FunctorObjIndex.mk x.i (x.t ≫ τ.left) (x.b ≫ τ.right) (by simp)

@[simp]
lemma map_id {π : Arrow C} (x : FunctorObjIndex f π.hom) : map f (𝟙 π) x = x := by
  apply FunctorObjIndex.ext <;> simp

lemma map_comp {π π' π'' : Arrow C} (τ : π ⟶ π') (τ' : π' ⟶ π'')
    (x : FunctorObjIndex f π.hom) :
    map f (τ ≫ τ') x = map f τ' (map f τ x) := by
  apply FunctorObjIndex.ext <;> simp [map, Category.assoc]

end FunctorObjIndex

/-- The target-coproduct inclusion is natural in the lifting square. -/
@[reassoc (attr := simp)]
lemma ρFunctorObj_naturality {S T X Y : C} {πX : X ⟶ S} {πY : Y ⟶ T}
    [HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C]
    [HasColimitsOfShape (Discrete (FunctorObjIndex f πY)) C]
    [HasPushout (functorObjTop f πX) (functorObjLeft f πX)]
    [HasPushout (functorObjTop f πY) (functorObjLeft f πY)]
    (τ : Arrow.mk πX ⟶ Arrow.mk πY) :
    ρFunctorObj f πX ≫ functorMap f τ = functorMapTgt f τ ≫ ρFunctorObj f πY := by
  simp [functorMap, pushout.map, ρFunctorObj]

section Functor

variable [∀ {X S : C} (πX : X ⟶ S), HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C]

-- The bodies are exposed since the types of the statements below, for example of `functorObjTop` as
-- a component of `squareCoproductTop`, use the values of this functor on objects.
/-- For a family `X` of objects indexed like the family `f` of morphisms, the functor sending an
arrow `π` to the coproduct of the objects `X x.i` over all commutative squares `x` from a member of
`f` to `π`. -/
@[expose, simps obj]
noncomputable def squareCoproduct (X : ι → C) : Arrow C ⥤ C where
  obj π := ∐ fun x : FunctorObjIndex f π.hom ↦ X x.i
  map {π π'} τ := Sigma.map' (FunctorObjIndex.map f τ)
    (fun x : FunctorObjIndex f π.hom ↦ 𝟙 (X x.i))
  map_id π := by
    have h : FunctorObjIndex.map f (𝟙 π) = id := funext (FunctorObjIndex.map_id f)
    convert Sigma.map'_id_id (f := fun x : FunctorObjIndex f π.hom ↦ X x.i) using 1
    congr 1
  map_comp {π π' π''} τ τ' := by
    have h : FunctorObjIndex.map f (τ ≫ τ') =
        FunctorObjIndex.map f τ' ∘ FunctorObjIndex.map f τ :=
      funext fun x ↦ FunctorObjIndex.map_comp f τ τ' x
    convert (Sigma.map'_comp_map' (f := fun x : FunctorObjIndex f π''.hom ↦ X x.i)
      (g := fun x : FunctorObjIndex f π'.hom ↦ X x.i)
      (h := fun x : FunctorObjIndex f π.hom ↦ X x.i)
      (FunctorObjIndex.map f τ') (FunctorObjIndex.map f τ) (fun _ ↦ 𝟙 _) (fun _ ↦ 𝟙 _)).symm
    simp

lemma squareCoproduct_map (X : ι → C) {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f X).map τ = Sigma.map' (FunctorObjIndex.map f τ)
      (fun x : FunctorObjIndex f π.hom ↦ 𝟙 (X x.i)) := (rfl)

/-- A map of arrows sends the summand of a square to the summand of the composite square. -/
@[reassoc (attr := simp)]
lemma ι_squareCoproduct_map (X : ι → C) {π π' : Arrow C} (τ : π ⟶ π')
    (x : FunctorObjIndex f π.hom) :
    Sigma.ι (fun x : FunctorObjIndex f π.hom ↦ X x.i) x ≫ (squareCoproduct f X).map τ =
      Sigma.ι (fun x : FunctorObjIndex f π'.hom ↦ X x.i) (FunctorObjIndex.map f τ x) :=
  (Sigma.ι_comp_map' (f := fun x : FunctorObjIndex f π'.hom ↦ X x.i)
    (g := fun x : FunctorObjIndex f π.hom ↦ X x.i) (FunctorObjIndex.map f τ)
    (fun x ↦ 𝟙 (X x.i)) x).trans (Category.id_comp _)

/-- On morphisms, `squareCoproduct f A` is Mathlib's `functorMapSrc`. -/
lemma squareCoproduct_map_eq_functorMapSrc {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f A).map τ = functorMapSrc f τ := (rfl)

/-- On morphisms, `squareCoproduct f B` is Mathlib's `functorMapTgt`. -/
lemma squareCoproduct_map_eq_functorMapTgt {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f B).map τ = functorMapTgt f τ := (rfl)

/-- The natural map from the coproduct of the sources of the generators to the source of an arrow,
given on the summand of a square by its upper map. -/
noncomputable def squareCoproductTop : squareCoproduct f A ⟶ Arrow.leftFunc where
  app π := functorObjTop f π.hom
  naturality _ _ τ := by
    rw [squareCoproduct_map_eq_functorMapSrc]
    exact functorMapSrc_functorObjTop f τ

@[simp]
lemma squareCoproductTop_app (π : Arrow C) :
    (squareCoproductTop f).app π = functorObjTop f π.hom := (rfl)

/-- The natural map from the coproduct of the sources of the generators to the coproduct of their
targets, given on the summand of a square by the generator. -/
noncomputable def squareCoproductLeft : squareCoproduct f A ⟶ squareCoproduct f B where
  app π := functorObjLeft f π.hom
  naturality _ _ τ := by
    rw [squareCoproduct_map_eq_functorMapSrc, squareCoproduct_map_eq_functorMapTgt]
    exact (functorMap_comm f τ).symm

@[simp]
lemma squareCoproductLeft_app (π : Arrow C) :
    (squareCoproductLeft f).app π = functorObjLeft f π.hom := (rfl)

variable [HasPushouts C]

/-- The natural map from the source of an arrow to the middle object of the one-step
construction. -/
noncomputable def ιFunctorLeft : Arrow.leftFunc ⟶ functor f ⋙ Arrow.leftFunc where
  app π := ιFunctorObj f π.hom
  naturality _ _ τ := (ιFunctorObj_naturality f τ).symm

@[simp]
lemma ιFunctorLeft_app (π : Arrow C) : (ιFunctorLeft f).app π = ιFunctorObj f π.hom := (rfl)

/-- `ιFunctorLeft f` is the source component of the natural transformation `ε f`. -/
lemma ε_app_left (π : Arrow C) : ((ε f).app π).left = (ιFunctorLeft f).app π := (rfl)

/-- The natural map from the coproduct of the targets of the generators to the middle object of the
one-step construction. -/
noncomputable def ρFunctorLeft : squareCoproduct f B ⟶ functor f ⋙ Arrow.leftFunc where
  app π := ρFunctorObj f π.hom
  naturality _ _ τ := by
    rw [squareCoproduct_map_eq_functorMapTgt]
    exact (ρFunctorObj_naturality f τ).symm

@[simp]
lemma ρFunctorLeft_app (π : Arrow C) : (ρFunctorLeft f).app π = ρFunctorObj f π.hom := (rfl)

/-- The middle object of the one-step construction, as a functor of the given arrow, is the pushout
of the coproduct of the generators over all squares along the map to the source of the arrow. -/
lemma isPushout_functor_comp_leftFunc :
    IsPushout (squareCoproductTop f) (squareCoproductLeft f) (ιFunctorLeft f) (ρFunctorLeft f) where
  w := by
    ext1
    funext π
    exact functorObj_comm f π.hom
  isColimit' := ⟨evaluationJointlyReflectsColimits _ fun π ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).symm (functorObj_isPushout f π.hom).isColimit⟩

end Functor

end SmallObject

end CategoryTheory
