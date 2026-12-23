/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Full subpseudofunctors and descent

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `P : F.ObjectProperty` a property of the
objects of its fibres which is stable under pullback, so that the objects with `P` form a full
subpseudofunctor `P.fullsubcategory` of `F`. For a Grothendieck topology `J`, the property `P` is
*local* if an object has `P` as soon as its pullbacks along the arrows of a covering sieve do. If
`F` is a stack and `P` is local and invariant under isomorphism, then `P.fullsubcategory` is a
stack.

A strong transformation `η : G ⟶ F` whose values have `P` factors through `P.fullsubcategory`. The
smallest property invariant under isomorphism with this feature is membership in the essential
images of the components of `η`. It is stable under pullback, and it is local when `η` has fully
faithful components, `G` is a stack and `F` is a prestack.

## Main declarations

* `CategoryTheory.Pseudofunctor.ObjectProperty.IsLocal`: a property of objects which can be checked
  on a covering sieve.
* `CategoryTheory.Pseudofunctor.ObjectProperty.isStack_fullsubcategory`: the full subpseudofunctor
  of a stack on a local property is a stack.
* `CategoryTheory.Pseudofunctor.ObjectProperty.lift`: the factorization of a strong transformation
  through a full subpseudofunctor containing its values.
* `CategoryTheory.Pseudofunctor.StrongTrans.essImageObjectProperty`: the essential images of the
  components of a strong transformation.

## References

* [Stacks Project, Definition 026F](https://stacks.math.columbia.edu/tag/026F)
-/

public section

universe w₁ v₁ u₁ v' u' v u

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

namespace ObjectProperty

section Lift

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : Pseudofunctor B Cat.{v', u'}}
  (P : F.ObjectProperty) [P.IsClosedUnderMapObj]

/-- A strong transformation `η : G ⟶ F` whose values have the property `P` factors through the full
subpseudofunctor of `F` of the objects with `P`. -/
def lift (η : StrongTrans G F) (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) :
    StrongTrans G P.fullsubcategory where
  app X := ((P.prop X).lift (η.app X).toFunctor (h X)).toCatHom
  naturality f := Cat.Hom.isoMk
    (NatIso.ofComponents (fun x ↦ (P.prop _).isoMk ((Cat.Hom.toNatIso (η.naturality f)).app x))
      fun φ ↦ ObjectProperty.hom_ext _ ((η.naturality f).hom.toNatTrans.naturality φ))
  naturality_naturality {X Y f g} α := by
    ext x
    refine ObjectProperty.hom_ext _ ?_
    exact congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_naturality α)
  naturality_id X := by
    ext x
    refine ObjectProperty.hom_ext _ ?_
    exact congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_id X)
  naturality_comp f g := by
    ext x
    refine ObjectProperty.hom_ext _ ?_
    exact congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_comp f g)

/-- The object of `F` underlying the value at `x` of the factorization of `η` is `η x`. -/
@[simp]
lemma lift_app_toFunctor_obj_obj (η : StrongTrans G F)
    (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) (X : B) (x : G.obj X) :
    (((P.lift η h).app X).toFunctor.obj x).obj = (η.app X).toFunctor.obj x :=
  (rfl)

/-- The factorization of `η` through `P.fullsubcategory`, followed by the inclusion, is `η`. -/
def liftCompι (η : G ⟶ F) (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) :
    P.lift η h ≫ ObjectProperty.ι P ≅ η :=
  StrongTrans.isoMk (fun X ↦ Iso.refl (η.app X)) fun f ↦ by
    ext x
    -- The associators and the naturality isomorphisms of the inclusion have identity components.
    change 𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x =
      (𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (F.map f).toFunctor.map (𝟙 _)
    simp

end Lift

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A property `P` of the objects of the fibres of a pseudofunctor is *local* for a Grothendieck
topology `J` if an object has `P` as soon as its pullbacks along all the arrows of some
`J`-covering sieve have `P`. -/
class IsLocal (P : F.ObjectProperty) (J : GrothendieckTopology C) : Prop where
  /-- An object has the property if its pullbacks along the arrows of a covering sieve do. -/
  prop_of_covering {U : C} {M : F.obj (.mk (op U))} {R : Sieve U} (hR : R ∈ J U)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U), R f → P.prop _ ((F.map f.op.toLoc).toFunctor.obj M)) :
    P.prop _ M

variable (P : F.ObjectProperty) (J : GrothendieckTopology C) [P.IsClosedUnderMapObj]

/-- A local property which is stable under pullback can be tested on a covering sieve. -/
lemma prop_iff_of_covering [P.IsLocal J] {U : C} (M : F.obj (.mk (op U))) {R : Sieve U}
    (hR : R ∈ J U) :
    P.prop _ M ↔ ∀ ⦃V : C⦄ (f : V ⟶ U), R f → P.prop _ ((F.map f.op.toLoc).toFunctor.obj M) :=
  ⟨fun h _ f _ ↦ P.map_obj h f.op.toLoc, IsLocal.prop_of_covering hR⟩

/-- **Full subpseudofunctors of a prestack are prestacks.** -/
instance isPrestack_fullsubcategory [F.IsPrestack J] : P.fullsubcategory.IsPrestack J :=
  isPrestack_source_of_fullyFaithful (ObjectProperty.ι P)
    fun U ↦ (P.prop (.mk (op U))).fullyFaithfulι

/-- **Full subpseudofunctors of a stack.** The full subpseudofunctor of a stack `F` on the objects
with a property that is stable under pullback, invariant under isomorphism and local, is a stack. -/
instance isStack_fullsubcategory [P.IsClosedUnderIsomorphisms] [P.IsLocal J] [F.IsStack J] :
    P.fullsubcategory.IsStack J :=
  .of_isStackFor fun S R hR ↦ (isStackFor_iff _ _).2 <| by
    have := (F.isStackFor' R hR).isEquivalence
    refine (ObjectProperty.ι P).isEquivalence_toDescentData_of_essImage _
      (fun U ↦ (P.prop (.mk (op U))).fullyFaithfulι) fun z hz ↦
        ⟨⟨z, IsLocal.prop_of_covering hR fun V f hf ↦ ?_⟩, ⟨Iso.refl _⟩⟩
    obtain ⟨N, ⟨e⟩⟩ := hz ⟨Over.mk f, hf⟩
    exact (P.prop _).prop_of_iso e N.property

end ObjectProperty

namespace StrongTrans

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : Pseudofunctor B Cat.{v', u'}}
  (η : StrongTrans F G)

/-- The property of being, up to isomorphism, a value of the strong transformation `η : F ⟶ G`. -/
def essImageObjectProperty : G.ObjectProperty where
  prop X := (η.app X).toFunctor.essImage

@[simp]
lemma essImageObjectProperty_prop (X : B) :
    η.essImageObjectProperty.prop X = (η.app X).toFunctor.essImage :=
  (rfl)

instance isClosedUnderMapObj_essImageObjectProperty :
    η.essImageObjectProperty.IsClosedUnderMapObj where
  map_obj h f := η.map_obj_mem_essImage f h

instance isClosedUnderIsomorphisms_essImageObjectProperty :
    η.essImageObjectProperty.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    (η.app X).toFunctor.essImage.IsClosedUnderIsomorphisms

end

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- **The essential image of a fully faithful transformation is local.** If `η : F ⟶ G` has fully
faithful components, `F` is a stack and `G` a prestack, then an object of `G` lies in the essential
image of `η` as soon as its pullbacks along the arrows of a covering sieve do. -/
instance isLocal_essImageObjectProperty (η : StrongTrans F G) (J : GrothendieckTopology C)
    [∀ X, (η.app X).toFunctor.Full] [∀ X, (η.app X).toFunctor.Faithful]
    [F.IsStack J] [G.IsPrestack J] : η.essImageObjectProperty.IsLocal J where
  prop_of_covering {U M R} hR h := by
    have := (F.isStackFor' R hR).isEquivalence
    exact η.mem_essImage_of_toDescentData _ (fun _ ↦ .ofFullyFaithful _)
      (G.isPrestackFor' R hR).fullyFaithful M fun i ↦ h i.obj.hom i.property

end StrongTrans

end CategoryTheory.Pseudofunctor
