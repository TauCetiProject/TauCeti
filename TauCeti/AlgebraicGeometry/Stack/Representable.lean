/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# Morphisms representable by algebraic spaces

A pseudofunctor `P` on schemes is *representable by an algebraic space* if it is equivalent to the
stack in setoids `StackInGroupoids.ofSheaf F` of an algebraic space `F`: there is a strong
transformation `ofSheaf F ⟶ P` whose components are equivalences of categories. A morphism
`f : X ⟶ Y` of pseudofunctors on schemes is *representable by algebraic spaces* if for every
scheme `T` and every morphism `y : h_T ⟶ Y` from the stack of `T`, the 2-fiber product
`T ×_Y X = twoFiberProduct y f` is representable by an algebraic space (Stacks, Definition 94.9.1
(02ZW)).

Stacks phrases the condition with objects `y` of the fiber `Y(T)`; by the 2-Yoneda lemma these are
the morphisms `h_T ⟶ Y` up to isomorphism, so the two formulations agree. This notion underlies
the definition of algebraic stacks (the diagonal is representable by algebraic spaces) and of the
properties of morphisms of stacks defined by base change to algebraic spaces.

The definitions make sense for arbitrary `Cat`-valued pseudofunctors on schemes; morphisms of
stacks in groupoids (`StackInGroupoids.Hom`) are a special case.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace`: a pseudofunctor on schemes equivalent to the
  stack in setoids of an algebraic space.
* `TauCeti.AlgebraicGeometry.isRepresentableBySpace_iff_of_isEquivalence`: being representable by
  an algebraic space is invariant under strong transformations whose components are equivalences.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces`: morphisms representable by algebraic
  spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_isEquivalence`: a morphism whose
  components are equivalences, in particular an identity, is representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.baseChange`: representability by
  algebraic spaces is stable under base change.

* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.ofSchemeHom`: morphisms of schemes are
  representable by algebraic spaces, with scheme pullbacks computing their 2-fibre products.

## References

* [Stacks Project, Definition 94.9.1](https://stacks.math.columbia.edu/tag/02ZW)
* [Stacks Project, Lemma 94.9.7](https://stacks.math.columbia.edu/tag/0300)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-- A pseudofunctor `P` on schemes is *representable by an algebraic space* if it is equivalent to
the stack in setoids of an algebraic space: there are an fppf sheaf `F` which is an algebraic
space and a strong transformation `StackInGroupoids.ofSheaf F ⟶ P` whose components are
equivalences of categories. -/
def IsRepresentableBySpace (P : SchPseudofunctor.{u}) : Prop :=
  ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ P),
    Spaces.IsAlgebraicSpace F.obj ∧ ∀ S, (φ.app S).toFunctor.IsEquivalence

/-- Unfolding `IsRepresentableBySpace`: the witnessing algebraic space `F` and strong
transformation `ofSheaf F ⟶ P` with equivalence components. -/
lemma isRepresentableBySpace_iff (P : SchPseudofunctor.{u}) :
    IsRepresentableBySpace P ↔
      ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
        (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ P),
        Spaces.IsAlgebraicSpace F.obj ∧ ∀ S, (φ.app S).toFunctor.IsEquivalence :=
  Iff.rfl

/-- The stack in setoids of an algebraic space is representable by an algebraic space. -/
lemma isRepresentableBySpace_ofSheaf (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (hF : Spaces.IsAlgebraicSpace F.obj) :
    IsRepresentableBySpace (StackInGroupoids.ofSheaf F).toSchPseudofunctor :=
  ⟨F, 𝟙 _, hF, fun _ ↦ by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance⟩

/-- The stack of a scheme is representable by an algebraic space. -/
lemma isRepresentableBySpace_ofScheme (T : Scheme.{u}) :
    IsRepresentableBySpace (StackInGroupoids.ofScheme T).toSchPseudofunctor :=
  isRepresentableBySpace_ofSheaf _ (Spaces.IsAlgebraicSpace.yoneda_obj T)

/-- Being representable by an algebraic space is transported along a strong transformation whose
components are equivalences. -/
lemma IsRepresentableBySpace.of_isEquivalence {P Q : SchPseudofunctor.{u}} (ψ : P ⟶ Q)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] (hP : IsRepresentableBySpace P) :
    IsRepresentableBySpace Q := by
  obtain ⟨F, φ, hF, hφ⟩ := hP
  refine ⟨F, φ ≫ ψ, hF, fun S ↦ ?_⟩
  have := hφ S
  rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  infer_instance

/-- Being representable by an algebraic space is invariant under strong transformations whose
components are equivalences. -/
lemma isRepresentableBySpace_iff_of_isEquivalence {P Q : SchPseudofunctor.{u}} (ψ : P ⟶ Q)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    IsRepresentableBySpace P ↔ IsRepresentableBySpace Q := by
  refine ⟨IsRepresentableBySpace.of_isEquivalence ψ, fun hQ ↦ ?_⟩
  -- The inverse of `ψ` has the chosen quasi-inverses of the components of `ψ` as components.
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (ψ.equivalenceOfIsEquivalence.inv.app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app, Functor.toCatHom_toFunctor]
    infer_instance
  exact hQ.of_isEquivalence ψ.equivalenceOfIsEquivalence.inv

/-- A morphism `f : X ⟶ Y` of pseudofunctors on schemes is *representable by algebraic spaces* if
for every scheme `T` and every morphism `y : h_T ⟶ Y` from the stack of `T`, the 2-fiber product
`T ×_Y X` of `y` and `f` is representable by an algebraic space (Stacks, Definition 94.9.1
(02ZW)). -/
@[stacks 02ZW]
def IsRepresentableBySpaces {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
    IsRepresentableBySpace (twoFiberProduct.{u + 1, u} y f)

lemma isRepresentableBySpaces_iff {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y) :
    IsRepresentableBySpaces f ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
        IsRepresentableBySpace (twoFiberProduct.{u + 1, u} y f) :=
  Iff.rfl

namespace IsRepresentableBySpaces

/-- A morphism whose components are equivalences of categories is representable by algebraic
spaces: its 2-fiber product with `h_T ⟶ Y` is equivalent to `h_T` through the first
projection. -/
lemma of_isEquivalence {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : IsRepresentableBySpaces f := fun T y ↦
  (isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.fst.{u + 1, u} y f)).2
    (isRepresentableBySpace_ofScheme T)

/-- The identity of a pseudofunctor on schemes is representable by algebraic spaces. -/
lemma id (X : SchPseudofunctor.{u}) : IsRepresentableBySpaces (𝟙 X) :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((𝟙 X : X ⟶ X).app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance
  of_isEquivalence _

/-- Representability by algebraic spaces is stable under base change: if `f : X ⟶ Y` is
representable by algebraic spaces, so is the projection `Y' ×_Y X ⟶ Y'` of its 2-fiber product
with any `g : Y' ⟶ Y` (Stacks, Lemma 94.9.7 (0300)). The 2-fiber product of `y : h_T ⟶ Y'` with
the projection is that of `y ≫ g` with `f`, by the pasting law. -/
@[stacks 0300]
lemma baseChange {X Y Y' : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (hf : IsRepresentableBySpaces f) (g : Y' ⟶ Y) :
    IsRepresentableBySpaces (twoFiberProduct.fst.{u + 1, u} g f) := fun _ y ↦
  (isRepresentableBySpace_iff_of_isEquivalence
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f y)).2 (hf (y ≫ g))

end IsRepresentableBySpaces

section Schemes

open Opposite Limits StackInGroupoids

/-- An invertible modification into a discrete-valued pseudofunctor is an equality. -/
private theorem eq_of_iso_of_isDiscrete {C : Type*} [Category C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} [∀ T, IsDiscrete (Q.obj T)]
    {f g : P ⟶ Q} (e : f ≅ g) : f = g := by
  have happ : f.app = g.app := by
    funext T
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext
      (fun x ↦ IsDiscrete.eq_of_hom ((e.hom.as.app T).toNatTrans.app x))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  -- After identifying the component functors, the naturality constraints are unique.
  cases f
  cases g
  cases happ
  congr
  funext T U h
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext
  apply Subsingleton.elim

/-- Every strong transformation between represented stacks comes from a scheme morphism. -/
private theorem exists_ofSheafMap_yoneda_map_eq {T Y : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ (ofScheme Y).toSchPseudofunctor) :
    ∃ t : T ⟶ Y, y = ofSheafMap (Scheme.fppfTopology.yoneda.map t) := by
  let e := yonedaEquiv T (ofScheme Y)
  let t := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y) (op T) (e.functor.obj y)
  have : ∀ U, IsDiscrete ((ofScheme Y).toSchPseudofunctor.obj U) :=
    StackInGroupoids.isDiscrete_ofSheaf_obj _
  refine ⟨t, eq_of_iso_of_isDiscrete (e.fullyFaithfulFunctor.preimageIso (eqToIso ?_))⟩
  apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y) (op T)).injective
  change t = _
  symm
  simp only [e, StackInGroupoids.yonedaEquiv_functor]
  rw [show (Pseudofunctor.yonedaEvaluation (ofScheme Y).toSchPseudofunctor T).obj
        (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) = _ from
    Pseudofunctor.yonedaEvaluation_obj _ _ _]
  rw [ofSheafMap_def]
  exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
    (yoneda.map t) _).trans (congrArg (fun k ↦ k ≫ t) (Equiv.apply_symm_apply _ _)) |>.trans
      (Category.id_comp t)

/-- A morphism of schemes induces a morphism representable by algebraic spaces. Over a
scheme mapping to the target, the representing space is the usual scheme pullback. -/
theorem IsRepresentableBySpaces.ofSchemeHom {X Y : Scheme.{u}}
    (f : (ofScheme X).toSchPseudofunctor ⟶ (ofScheme Y).toSchPseudofunctor) :
    IsRepresentableBySpaces f := by
  obtain ⟨f, rfl⟩ := exists_ofSheafMap_yoneda_map_eq f
  intro T y
  obtain ⟨t, rfl⟩ := exists_ofSheafMap_yoneda_map_eq y
  have hp := IsPullback.of_hasPullback t f
  have w : Scheme.fppfTopology.yoneda.map (pullback.fst t f) ≫
      Scheme.fppfTopology.yoneda.map t = Scheme.fppfTopology.yoneda.map (pullback.snd t f) ≫
        Scheme.fppfTopology.yoneda.map f := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hp.w]
  let e := ofSheafMapCompIsoOfEq w
  let l := twoFiberProduct.lift.{u + 1, u} _ _ _ _ e
  have hl (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (l.app S).toFunctor.IsEquivalence :=
    isEquivalence_lift_ofSheafMap_yoneda_map_app hp e S.as.unop
  exact @IsRepresentableBySpace.of_isEquivalence _ _ l hl
    (isRepresentableBySpace_ofScheme (pullback t f))

end Schemes

end TauCeti.AlgebraicGeometry
