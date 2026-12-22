/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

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
* `TauCeti.AlgebraicGeometry.isRepresentableBySpace_iff_exists_ofPresheaf`: the same condition
  with the discrete pseudofunctor of a presheaf which is an algebraic space.
* `TauCeti.AlgebraicGeometry.isRepresentableBySpace_ofPresheaf_iff`: the discrete pseudofunctor
  of a presheaf on schemes, in particular the stack in setoids of an fppf sheaf, is representable
  by an algebraic space exactly when the presheaf is an algebraic space.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.isThin` and
  `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.isGroupoid`: the fibres of a pseudofunctor
  representable by an algebraic space are setoids.
* `TauCeti.AlgebraicGeometry.isRepresentableBySpace_iff_of_isEquivalence`: being representable by
  an algebraic space is invariant under strong transformations whose components are equivalences.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces`: morphisms representable by algebraic
  spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_isEquivalence`: a morphism whose
  components are equivalences, in particular an identity, is representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.baseChange`: representability by
  algebraic spaces is stable under base change.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.twoFiberProduct_ofSheafMap`: the base change
  of a morphism of algebraic spaces along a morphism from a pseudofunctor representable by an
  algebraic space is representable by an algebraic space, the fibre product of algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.ofSheafMap`: morphisms of algebraic spaces
  are representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.ofScheme`: morphisms of schemes are
  representable by algebraic spaces.

## References

* [Stacks Project, Definition 94.9.1](https://stacks.math.columbia.edu/tag/02ZW)
* [Stacks Project, Lemma 94.9.7](https://stacks.math.columbia.edu/tag/0302)
* [Stacks Project, Lemma 65.7.3](https://stacks.math.columbia.edu/tag/02X2)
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

/-- A pseudofunctor on schemes is representable by an algebraic space exactly when it receives a
strong transformation with equivalence components from the discrete pseudofunctor of an algebraic
space. This is `isRepresentableBySpace_iff` with the stack in setoids of the sheaf replaced by the
discrete pseudofunctor of its underlying presheaf. -/
lemma isRepresentableBySpace_iff_exists_ofPresheaf (P : SchPseudofunctor.{u}) :
    IsRepresentableBySpace P ↔
      ∃ (F : SchemePresheaf.{u}) (φ : Pseudofunctor.ofPresheaf.{u + 1} F ⟶ P),
        Spaces.IsAlgebraicSpace F ∧ ∀ S, (φ.app S).toFunctor.IsEquivalence := by
  refine ⟨fun ⟨F, h⟩ ↦ ⟨F.obj, ?_⟩, fun ⟨F, φ, hF, hφ⟩ ↦ ⟨⟨F, hF.isSheaf⟩, ?_⟩⟩
  · rwa [StackInGroupoids.ofSheaf_toSchPseudofunctor] at h
  · rw [StackInGroupoids.ofSheaf_toSchPseudofunctor]
    exact ⟨φ, hF, hφ⟩

/-- The stack in setoids of an algebraic space is representable by an algebraic space. -/
lemma isRepresentableBySpace_ofSheaf (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (hF : Spaces.IsAlgebraicSpace F.obj) :
    IsRepresentableBySpace (StackInGroupoids.ofSheaf F).toSchPseudofunctor :=
  ⟨F, 𝟙 _, hF, fun _ ↦ by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance⟩

/-- The discrete pseudofunctor of a presheaf on schemes is representable by an algebraic space
exactly when the presheaf is an algebraic space: a strong transformation between discrete
pseudofunctors with equivalence components is induced by an isomorphism of presheaves. For an
fppf sheaf `F`, the stack in setoids `StackInGroupoids.ofSheaf F` is the discrete pseudofunctor
of `F.obj` by definition, so this also characterises when it is representable. -/
theorem isRepresentableBySpace_ofPresheaf_iff (F : SchemePresheaf.{u}) :
    IsRepresentableBySpace (Pseudofunctor.ofPresheaf.{u + 1} F) ↔ Spaces.IsAlgebraicSpace F := by
  refine ⟨fun h ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨G, φ, hG, hφ⟩ := (isRepresentableBySpace_iff_exists_ofPresheaf _).1 h
    obtain ⟨β, rfl⟩ := Pseudofunctor.exists_eq_ofPresheafMap φ
    have : ∀ S, ((Pseudofunctor.ofPresheafMap.{u + 1} β).app S).toFunctor.IsEquivalence := hφ
    have : IsIso β := NatTrans.isIso_of_isEquivalence_ofPresheafMap_app.{u + 1} β
    exact hG.of_iso (asIso β)
  · let G : Sheaf Scheme.fppfTopology (Type u) := ⟨F, hF.isSheaf⟩
    have hG := isRepresentableBySpace_ofSheaf G hF
    rw [StackInGroupoids.ofSheaf_toSchPseudofunctor] at hG
    exact hG

namespace IsRepresentableBySpace

variable {P : SchPseudofunctor.{u}}

/-- The fibres of a pseudofunctor representable by an algebraic space are thin: they are
equivalent to the discrete fibres of the stack in setoids of an algebraic space. -/
lemma isThin (hP : IsRepresentableBySpace P) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    Quiver.IsThin (P.obj a) := by
  obtain ⟨F, φ, -, hφ⟩ := (isRepresentableBySpace_iff P).1 hP
  have := hφ a
  have hff := (φ.app a).toFunctor.asEquivalence.symm.fullyFaithfulFunctor
  exact fun _ _ ↦ ⟨fun _ _ ↦ hff.map_injective (Subsingleton.elim _ _)⟩

/-- The fibres of a pseudofunctor representable by an algebraic space are groupoids: they are
equivalent to the discrete fibres of the stack in setoids of an algebraic space. -/
lemma isGroupoid (hP : IsRepresentableBySpace P) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsGroupoid (P.obj a) := by
  obtain ⟨F, φ, -, hφ⟩ := (isRepresentableBySpace_iff P).1 hP
  have := hφ a
  exact isGroupoid_of_reflects_iso (φ.app a).toFunctor.asEquivalence.inverse

end IsRepresentableBySpace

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
with any `g : Y' ⟶ Y` (Stacks, Lemma 94.9.7 (0302)). The 2-fiber product of `y : h_T ⟶ Y'` with
the projection is that of `y ≫ g` with `f`, by the pasting law. -/
@[stacks 0302]
lemma baseChange {X Y Y' : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (hf : IsRepresentableBySpaces f) (g : Y' ⟶ Y) :
    IsRepresentableBySpaces (twoFiberProduct.fst.{u + 1, u} g f) := fun _ y ↦
  (isRepresentableBySpace_iff_of_isEquivalence
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f y)).2 (hf (y ≫ g))

end IsRepresentableBySpaces

section Schemes

open Opposite Limits StackInGroupoids

/-- **Base change of a morphism of algebraic spaces.** For a morphism `g : G ⟶ H` of algebraic
spaces and a morphism `j : P ⟶ H` from a pseudofunctor `P` representable by an algebraic space,
the 2-fibre product `P ×_H G` is representable by an algebraic space: it is the stack in setoids of
the fibre product `F ×_H G` of algebraic spaces (`Spaces.isAlgebraicSpace_pullback`), for the
algebraic space `F` representing `P`. -/
theorem IsRepresentableBySpace.twoFiberProduct_ofSheafMap {P : SchPseudofunctor.{u}}
    (hP : IsRepresentableBySpace P) {G H : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hG : Spaces.IsAlgebraicSpace G.obj) (hH : Spaces.IsAlgebraicSpace H.obj)
    (j : P ⟶ (ofSheaf H).toSchPseudofunctor) (g : G ⟶ H) :
    IsRepresentableBySpace (twoFiberProduct.{u + 1, u} j (ofSheafMap g)) := by
  obtain ⟨F, φ, hF, hφ⟩ := hP
  -- The 2-fibre product of `ofSheafMap f` and `ofSheafMap g` is the stack of `F ×_H G`.
  obtain ⟨f, hf⟩ := exists_ofSheafMap_eq (φ ≫ j)
  have hfg : IsRepresentableBySpace (twoFiberProduct.{u + 1, u} (ofSheafMap f) (ofSheafMap g)) := by
    have hsq := IsPullback.of_hasPullback f g
    have hlift := (isPullback_iff_isEquivalence_lift_ofSheafMap_app
      (ofSheafMapCompIsoOfEq hsq.w)).1 hsq
    exact @IsRepresentableBySpace.of_isEquivalence _ _ _ (fun S ↦ hlift S.as.unop)
      (isRepresentableBySpace_ofSheaf _
        ((Spaces.isAlgebraicSpace_pullback hF hG hH.isSheaf hH.representableDiagonal f.hom
          g.hom).of_iso (hsq.map (sheafToPresheaf _ _)).isoPullback.symm))
  rw [← hf] at hfg
  -- Base change along the equivalence `φ : ofSheaf F ⟶ P`, by the pasting law.
  exact (isRepresentableBySpace_iff_of_isEquivalence
    (twoFiberProduct.snd.{u + 1, u} φ (twoFiberProduct.fst.{u + 1, u} j (ofSheafMap g)))).1
      ((isRepresentableBySpace_iff_of_isEquivalence
        (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} j (ofSheafMap g) φ)).2 hfg)

/-- A morphism of algebraic spaces induces a morphism representable by algebraic spaces: over a
scheme mapping to the target, the representing space is the fibre product of algebraic
spaces. -/
theorem IsRepresentableBySpaces.ofSheafMap {G H : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hG : Spaces.IsAlgebraicSpace G.obj) (hH : Spaces.IsAlgebraicSpace H.obj) (g : G ⟶ H) :
    IsRepresentableBySpaces (ofSheafMap g) := fun T y ↦
  (isRepresentableBySpace_ofScheme T).twoFiberProduct_ofSheafMap hG hH y g

/-- A morphism of schemes induces a morphism representable by algebraic spaces. -/
theorem IsRepresentableBySpaces.ofScheme {X Y : Scheme.{u}}
    (f : (ofScheme X).toSchPseudofunctor ⟶ (ofScheme Y).toSchPseudofunctor) :
    IsRepresentableBySpaces f := by
  obtain ⟨g, rfl⟩ := exists_ofSheafMap_eq f
  exact ofSheafMap (Spaces.IsAlgebraicSpace.yoneda_obj X) (Spaces.IsAlgebraicSpace.yoneda_obj Y) g

end Schemes

end TauCeti.AlgebraicGeometry
