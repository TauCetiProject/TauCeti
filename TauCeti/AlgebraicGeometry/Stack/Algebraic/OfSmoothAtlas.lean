/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Representable.SchemeProperty
import TauCeti.AlgebraicGeometry.AlgebraicSpace.OfEtaleAtlas
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.QuasiSection
import TauCeti.AlgebraicGeometry.Stack.Representable.Presentation

/-!
# A stack with a smooth atlas is algebraic

The definition of an algebraic stack asks that its diagonal be representable by algebraic spaces and
that it have a smooth atlas. The first condition follows from the second. If a stack in groupoids
`X` over schemes, for the fppf topology, has a morphism `a : h_U ⟶ X` from a scheme which is
representable by algebraic spaces, smooth and surjective, then every morphism `x : h_T ⟶ X` from a
scheme is representable by algebraic spaces
(`TauCeti.AlgebraicGeometry.SmoothAtlas.isRepresentableBySpaces`), so that the diagonal of `X` is,
and `X` is an algebraic stack (`TauCeti.AlgebraicGeometry.IsAlgebraicStack.of_smoothAtlas`).

For the proof, let `y : h_S ⟶ X` be another morphism from a scheme. The 2-fibre product `S ×_X T` is
an fppf sheaf over `S`. A smooth surjective morphism of schemes has a section after an étale
surjective base change, so there is an étale surjective `g : S' ⟶ S` such that `S' ⟶ S ⟶ X` factors
through `U`. Then `S' ×_X T` is the base change to `S'` of the algebraic space `U ×_X T` over `U`,
hence an algebraic space, and being an algebraic space is étale local on `S`.

## Main results

* `TauCeti.AlgebraicGeometry.SmoothAtlas.of_presheaf`: a morphism from a scheme which is
  representable by smooth surjective morphisms of schemes is a smooth atlas.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_etale_lift`: a morphism from a scheme to a stack
  lifts to a smooth atlas étale locally on the scheme.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.isRepresentableBySpaces`: morphisms from schemes to a stack
  with a smooth atlas are representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.of_smoothAtlas`,
  `TauCeti.AlgebraicGeometry.isAlgebraicStack_iff_exists_smoothAtlas`: a stack in groupoids is
  algebraic exactly when it has a smooth atlas.

## References

* [Stacks Project, Definition 94.12.1](https://stacks.math.columbia.edu/tag/026O)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry StackInGroupoids

universe u

/-- A morphism `a : h_U ⟶ X` from a scheme which is representable by smooth surjective morphisms of
schemes is a smooth atlas. -/
theorem SmoothAtlas.of_presheaf {X : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : RepresentableProperty (@Smooth ⊓ @Surjective : MorphismProperty Scheme.{u}).presheaf a) :
    SmoothAtlas a := by
  have : MorphismProperty.IsStableUnderBaseChange (@Smooth.{u} ⊓ @Surjective) := .inf
  refine smoothAtlas_iff_forall_exists.2 fun T y ↦ ?_
  obtain ⟨W, h, φ, hφ, hh, hs, hs'⟩ :=
    (representableProperty_presheaf_iff a).1 ha y
  exact ⟨_, φ, _, W, 𝟙 _, h, .yoneda_obj W, hφ, hh, .of_isIso _, Category.id_comp _, hs, hs'⟩

/-- **Lifting to a smooth atlas.** Let `a : h_U ⟶ X` be a smooth atlas and `y : h_S ⟶ X` a morphism
from a scheme. There are an étale surjective morphism `g : S' ⟶ S` and a morphism of schemes
`t : S' ⟶ U` such that the composites `S' ⟶ S ⟶ X` and `S' ⟶ U ⟶ X` are isomorphic. -/
theorem SmoothAtlas.exists_etale_lift {X : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) {S : Scheme.{u}}
    (y : (ofScheme S).toSchPseudofunctor ⟶ X) :
    ∃ (S' : Scheme.{u}) (g : S' ⟶ S) (t : S' ⟶ U), Etale g ∧ Surjective g ∧
      Nonempty ((ofSheafMap (Scheme.fppfTopology.yoneda.map g) :
          (ofScheme S').toSchPseudofunctor ⟶ (ofScheme S).toSchPseudofunctor) ≫ y ≅
        (ofSheafMap (Scheme.fppfTopology.yoneda.map t) :
          (ofScheme S').toSchPseudofunctor ⟶ (ofScheme U).toSchPseudofunctor) ≫ a) := by
  -- `W` is a scheme, smooth and surjective over `S`, which maps to `S ×_X U`.
  obtain ⟨F, φ, α, W, w, h, -, -, hα, -, hh, _, _⟩ := smoothAtlas_iff_forall_exists.1 ha y
  obtain ⟨S', g, σ, hg, hg', hσ⟩ := Smooth.exists_etale_surjective_comp_eq h
  let s : Scheme.fppfTopology.yoneda.obj S' ⟶ F := ⟨yoneda.map σ ≫ w⟩
  let ψ : (ofScheme S').toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y a :=
    ofSheafMap s ≫ φ
  obtain ⟨t, ht⟩ := exists_ofSheafMap_yoneda_map_eq (ψ ≫ Stack.twoFiberProduct.snd.{u + 1, u} y a)
  have hs : s ≫ α = Scheme.fppfTopology.yoneda.map g :=
    Sheaf.hom_ext (by
      -- By definition, these are the morphisms of presheaves underlying `s` and the image of `g`.
      change (yoneda.map σ ≫ w) ≫ α.hom = yoneda.map g
      rw [Category.assoc, hh, ← Functor.map_comp, hσ])
  -- The first projection of `ψ` is `g`.
  have e : ψ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y a ≅
      ofSheafMap (Scheme.fppfTopology.yoneda.map g) :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (eqToIso hα) ≪≫ (ofSheafMapComp s α).symm ≪≫
      eqToIso (congrArg ofSheafMap hs)
  exact ⟨S', g, t, hg, hg', ⟨whiskerRightIso e.symm y ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso ψ (Stack.twoFiberProduct.iso.{u + 1, u} y a) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (eqToIso ht) a⟩⟩

/-- **Morphisms from schemes to a stack with a smooth atlas.** If a stack in groupoids `X` has a
smooth atlas `a : h_U ⟶ X`, every morphism to `X` from a scheme is representable by algebraic
spaces. -/
theorem SmoothAtlas.isRepresentableBySpaces {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor} (ha : SmoothAtlas a)
    {T : Scheme.{u}} (x : (ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    IsRepresentableBySpaces x := (isRepresentableBySpaces_iff x).2 fun S y ↦ by
  -- The sheaf `F` over `S` presents `S ×_X T`; it is an algebraic space étale locally on `S`.
  obtain ⟨F, φ, α, hφ, hα⟩ := exists_ofSheaf_twoFiberProduct (Y := X) y x
  obtain ⟨S', g, t, hg, hg', ⟨e⟩⟩ := ha.exists_etale_lift y
  obtain ⟨φ', hφ', -⟩ := exists_presentation_pullback φ hφ hα g e
  let γ : (ofScheme S').toSchPseudofunctor ⟶ (ofScheme U).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map t)
  -- `S' ×_X T` is the base change along `t : S' ⟶ U` of the algebraic space `U ×_X T`.
  have h₁ : IsRepresentableBySpace (Stack.twoFiberProduct.{u + 1, u} a x) :=
    (isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} x a)).1
      ((isRepresentableBySpaces_iff a).1 ha.smooth.isRepresentableBySpaces x)
  have h₂ : IsRepresentableBySpace
      (Stack.twoFiberProduct.{u + 1, u} γ (Stack.twoFiberProduct.fst.{u + 1, u} a x)) :=
    (isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} _ γ)).1
      (h₁.twoFiberProduct_ofSheafMap (.yoneda_obj S') (.yoneda_obj U) _ _)
  have h₃ := (isRepresentableBySpace_iff_of_isEquivalence φ').2
    ((isRepresentableBySpace_iff_of_isEquivalence
      (Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a x γ)).1 h₂)
  rw [ofSheaf_toSchPseudofunctor, isRepresentableBySpace_ofPresheaf_iff] at h₃
  exact (isRepresentableBySpace_iff _).2 ⟨F, φ, .of_isPullback_etaleAtlas F.property
    ((Spaces.etaleAtlas_yoneda_map_iff g).2 ⟨hg, hg'⟩)
    ((IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map g) α).map
      (sheafToPresheaf _ _)) h₃, hφ⟩

/-- **A stack with a smooth atlas is algebraic**: the representability of its diagonal by algebraic
spaces is automatic. -/
theorem IsAlgebraicStack.of_smoothAtlas {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) :
    IsAlgebraicStack X :=
  isAlgebraicStack_iff_forall_isRepresentableBySpaces_and_exists_smoothAtlas.2
    ⟨fun _ x ↦ ha.isRepresentableBySpaces x, U, a, ha⟩

/-- A stack in groupoids is algebraic exactly when it has a smooth atlas. -/
theorem isAlgebraicStack_iff_exists_smoothAtlas {X : StackInGroupoids.{u}} :
    IsAlgebraicStack X ↔ ∃ (U : Scheme.{u})
      (a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor), SmoothAtlas a :=
  ⟨fun h ↦ h.atlas, fun ⟨_, _, ha⟩ ↦ .of_smoothAtlas ha⟩

end TauCeti.AlgebraicGeometry
