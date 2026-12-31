/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Full subpseudofunctors and descent

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `P : F.ObjectProperty` a property of the
objects of its fibres which is stable under pullback, so that the objects with `P` form a full
subpseudofunctor `P.fullsubcategory` of `F`. For a Grothendieck topology `J`, the property `P` is
*local* if an object has `P` as soon as its pullbacks along the arrows of a covering sieve do. If
`F` is a stack and `P` is local and invariant under isomorphism, then `P.fullsubcategory` is a
stack.

For a strong transformation `η : G ⟶ F`, membership in the essential images of the components of `η`
is stable under pullback and invariant under isomorphism. It is local when `η` has fully faithful
components, `G` is a stack and `F` is a prestack. The inverse image under `η` of a local property
invariant under isomorphism is local.

The class `IsLocal` and the theorem that `P.fullsubcategory` is a stack carry out the plan stated by
Joël Riou in the TODO of `Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty`.

## Main declarations

* `CategoryTheory.Pseudofunctor.ObjectProperty.IsLocal`: a property of objects which can be checked
  on a covering sieve.
* `CategoryTheory.Pseudofunctor.ObjectProperty.isStack_fullsubcategory`: the full subpseudofunctor
  of a stack on a local property is a stack.
* `CategoryTheory.Pseudofunctor.ObjectProperty.isLocal_inverseImage`: inverse images under
  strong transformations of local properties invariant under isomorphism are local.
* `CategoryTheory.Pseudofunctor.StrongTrans.isLocal_essImageObjectProperty`: the essential image of
  a fully faithful transformation from a stack to a prestack is local.

## References

* [Stacks Project, Definition 026F](https://stacks.math.columbia.edu/tag/026F)
-/

public section

universe v' u' v u

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

namespace ObjectProperty

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A property `P` of the objects of the fibres of a pseudofunctor is *local* for a Grothendieck
topology `J` if an object has `P` as soon as its pullbacks along all the arrows of some
`J`-covering sieve have `P`. -/
class IsLocal (P : F.ObjectProperty) (J : GrothendieckTopology C) : Prop where
  /-- An object has the property if its pullbacks along the arrows of a covering sieve do. -/
  prop_of_covering {U : C} {M : F.obj (.mk (op U))} {R : Sieve U} (hR : R ∈ J U)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U), R f → P.prop _ ((F.map f.op.toLoc).toFunctor.obj M)) :
    P.prop _ M

/-- A property which is local for a topology is local for every coarser topology. -/
lemma IsLocal.of_le {P : F.ObjectProperty} {J K : GrothendieckTopology C} (h : J ≤ K)
    [P.IsLocal K] : P.IsLocal J where
  prop_of_covering hR := prop_of_covering (h _ hR)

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

omit [P.IsClosedUnderMapObj] in
/-- For a property invariant under isomorphism, pullback along a composite and iterated pullback
have it at the same time. -/
lemma prop_map_comp_iff [P.IsClosedUnderIsomorphisms] {U V W : C} (g : V ⟶ U) (f : W ⟶ V)
    (M : F.obj (.mk (op U))) :
    P.prop _ ((F.map (f ≫ g).op.toLoc).toFunctor.obj M) ↔
      P.prop _ ((F.map f.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj M)) :=
  (P.prop _).prop_iff_of_iso (F.compIso g.op f.op (f ≫ g).op rfl M)

/-- Let `F` be a pseudofunctor on the objects over `S`. A morphism `r : T' ⟶ T` over `S`, and the
morphism to `T` with the same underlying morphism whose source is `T'.left` with the structure
morphism `r.left ≫ T.hom`, define pullbacks with the same properties. -/
lemma prop_map_homMk_left_iff {S : C} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms] {T T' : Over S}
    (r : T' ⟶ T) (x : F.obj (.mk (op T))) :
    P.prop _ ((F.map (Over.homMk r.left : Over.mk (r.left ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj
        x) ↔ P.prop _ ((F.map r.op.toLoc).toFunctor.obj x) := by
  let e : Over.mk (r.left ≫ T.hom) ≅ T' := Over.isoMk (Iso.refl _)
  have he : e.hom ≫ r = (Over.homMk r.left : Over.mk (r.left ≫ T.hom) ⟶ T) := by ext; simp [e]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← (Iso.inv_comp_eq e).mpr he.symm]
    exact (P.prop_map_comp_iff _ e.inv x).mpr (P.map_obj h _)
  · rw [← he]
    exact (P.prop_map_comp_iff r e.hom x).mpr (P.map_obj h _)

/-- The inverse image under a strong transformation of a local property invariant under isomorphism
is local. -/
instance isLocal_inverseImage {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : StrongTrans G F)
    (P : F.ObjectProperty) [P.IsClosedUnderIsomorphisms] [P.IsLocal J] :
    (P.inverseImage η).IsLocal J where
  prop_of_covering {_ x _} hR h := (P.inverseImage_prop_iff η _).mpr <|
    IsLocal.prop_of_covering (P := P) hR fun _ g hg ↦
      (P.prop _).prop_of_iso (η.naturalityObjIso g.op.toLoc x)
        ((P.inverseImage_prop_iff η _).mp (h g hg))

end ObjectProperty

namespace StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- **The essential image of a fully faithful transformation is local.** If `η : F ⟶ G` has fully
faithful components, `F` is a stack and `G` a prestack, then an object of `G` lies in the essential
image of `η` as soon as its pullbacks along the arrows of a covering sieve do. -/
instance isLocal_essImageObjectProperty (η : StrongTrans F G) (J : GrothendieckTopology C)
    [∀ X, (η.app X).toFunctor.Full] [∀ X, (η.app X).toFunctor.Faithful]
    [F.IsStack J] [G.IsPrestack J] : η.essImageObjectProperty.IsLocal J where
  prop_of_covering {U M R} hR h := by
    have := (F.isStackFor' R hR).isEquivalence
    simp only [essImageObjectProperty_prop] at h ⊢
    exact η.mem_essImage_of_toDescentData _ (fun _ ↦ .ofFullyFaithful _)
      (G.isPrestackFor' R hR).fullyFaithful M fun i ↦ h i.obj.hom i.property

end StrongTrans

end CategoryTheory.Pseudofunctor
