/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
public import TauCeti.AlgebraicGeometry.Stack.Representable.SchemeProperty
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Descent.FppfCover
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.AlgebraicGeometry.Stack.Representable.Presentation

/-!
# Descent of representable properties of affine morphisms to a stack

Let `f : G ⟶ Y` be a morphism from an fppf sheaf, for instance a scheme or an algebraic space, to a
stack in groupoids over schemes, and let `g : Y' ⟶ Y` be a morphism of stacks which is fppf-locally
essentially surjective. Let `Q` be a property of affine morphisms of schemes which is stable under
base change, local on the target and satisfies fppf descent, such as being affine and smooth. If the
base change `Y' ×_Y G ⟶ Y'` of `f` is representable by morphisms of schemes with `Q`, then so is `f`
(`StackInGroupoids.twoFiberProduct.representableProperty_presheaf_of_fst_of_le_isAffineHom`).

The morphism `f` is not assumed to be representable. For a morphism `T ⟶ Y` from a scheme, the
2-fibre product `T ×_Y G` is an fppf sheaf over `T`, and on the members of an fppf covering of `T`
over which `T ⟶ Y` lifts to `Y'` it is a scheme with `Q` over the base. Affine morphisms satisfy
effective descent for sheaves, so it is a scheme with `Q` over `T`.

The case of properties of separated locally quasi-finite morphisms, for fully faithful `f`, is in
`TauCeti.AlgebraicGeometry.Stack.Representable.Descent`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `nonempty_iso_of_iso_map`: a morphism from a scheme to a stack is determined up to isomorphism by
  its object, and precomposition with a morphism of schemes is pullback of objects.
* `exists_fppfCover_lift`: a morphism from a scheme to `Y` lifts, on the members of an fppf
  covering, along an fppf-locally essentially surjective morphism to `Y`.
* `twoFiberProduct.representableProperty_presheaf_of_fst_of_le_isAffineHom`: the descent statement.

## References

* [Stacks Project, Lemma 35.37.1](https://stacks.math.columbia.edu/tag/0245)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- **Precomposition is pullback under the 2-Yoneda equivalence.** Let `y : h_T ⟶ Y` and
`z : h_U ⟶ Y` be morphisms from schemes to a stack in groupoids and `v : U ⟶ T` a morphism of
schemes. If the object of `z` is isomorphic to the pullback along `v` of the object of `y`, then `z`
is isomorphic to the composite of `v` and `y`. -/
theorem nonempty_iso_of_iso_map {Y : StackInGroupoids.{u}} {T U : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (v : U ⟶ T)
    (z : (ofScheme U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : (Y.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj ((yonedaEquiv T Y).functor.obj y) ≅
      (yonedaEquiv U Y).functor.obj z) :
    Nonempty ((ofSheafMap (Scheme.fppfTopology.yoneda.map v) :
      (ofScheme U).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ y ≅ z) := by
  -- The objects over `U` of `h_T` given by `𝟙 U ≫ v` and `v ≫ 𝟙 T` agree. The stacks of `T` and `U`
  -- are by definition the discrete pseudofunctors of the presheaves `h_T` and `h_U`.
  have h : ((ofSheafMap (Scheme.fppfTopology.yoneda.map v)).app (.mk (op U))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op U)).symm (𝟙 U)) =
      ((ofScheme T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op T)).symm (𝟙 T)) := by
    rw [ofSheafMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op U)).injective ?_
    refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj.{u + 1}
      (yoneda.map v) _).trans (Eq.trans ?_
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1} v.op.toLoc _).symm)
    simp
  exact ⟨(yonedaEquiv U Y).functor.preimageIso
    ((y.app (.mk (op U))).toFunctor.mapIso (eqToIso h) ≪≫
      Pseudofunctor.StrongTrans.naturalityObjIso y v.op.toLoc _ ≪≫ e)⟩

/-- **Lifting on an fppf covering.** Let `g : Y' ⟶ Y` be an fppf-locally essentially surjective
morphism of stacks in groupoids and `y : h_T ⟶ Y` a morphism from a scheme. There is an fppf
covering of `T` on whose members `y` lifts to `Y'`, up to isomorphism. -/
theorem exists_fppfCover_lift {Y Y' : StackInGroupoids.{u}} (g : Hom Y' Y)
    [g.IsLocallyEssSurj Scheme.fppfTopology] {T : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i,
      ∃ t : (ofScheme (𝒰.X i)).toSchPseudofunctor ⟶ Y'.toSchPseudofunctor,
      Nonempty ((ofSheafMap (Scheme.fppfTopology.yoneda.map (𝒰.f i)) :
        (ofScheme (𝒰.X i)).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) ≫ y ≅
          t ≫ g) := by
  obtain ⟨R, hR, hlift⟩ := Pseudofunctor.StrongTrans.IsLocallyEssSurj.exists_covering_lift
    (η := g) (J := Scheme.fppfTopology) ((yonedaEquiv T Y).functor.obj y)
  -- Instance search does not find the stability properties of `P`, so they are supplied by name.
  let P : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation
  have : P.IsStableUnderBaseChange := .inf
  have : P.IsMultiplicative := .inf
  obtain ⟨(𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T), hle⟩ :=
    Scheme.exists_cover_of_mem_grothendieckTopology (P := P) hR
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨z, ⟨e⟩⟩ := hlift (𝒰.f i) (hle _ _ ⟨_⟩)
  exact ⟨(yonedaEquiv (𝒰.X i) Y').inverse.obj z, nonempty_iso_of_iso_map y (𝒰.f i) _
    (e.symm ≪≫ (g.app _).toFunctor.mapIso ((yonedaEquiv (𝒰.X i) Y').counitIso.app z).symm)⟩

namespace twoFiberProduct

/-- **Descent of representable properties of affine morphisms.** Let `Q` be a property of affine
morphisms of schemes which is stable under base change, local on the target and satisfies fppf
descent. Let `g : Y' ⟶ Y` be an fppf-locally essentially surjective morphism of stacks in groupoids
and `f : G ⟶ Y` a morphism from an fppf sheaf. If the projection `Y' ×_Y G ⟶ Y'` has the
representable property `Q.presheaf`, then so does `f`. -/
theorem representableProperty_presheaf_of_fst_of_le_isAffineHom {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hQ : Q ≤ @IsAffineHom)
    {Y Y' : StackInGroupoids.{u}} {G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (g : Hom Y' Y) [g.IsLocallyEssSurj Scheme.fppfTopology] (f : Hom (ofSheaf G) Y)
    (h : RepresentableProperty Q.presheaf (Stack.twoFiberProduct.fst.{u + 1, u} g f)) :
    RepresentableProperty Q.presheaf f := by
  refine (representableProperty_iff_forall_exists _).2 fun T y ↦ ?_
  obtain ⟨F, φ, α, hφ, hα⟩ := exists_ofSheaf_twoFiberProduct (Y := Y) y f
  suffices hF : Q.presheaf α.hom by
    have hY := hF.rep.isPullback (𝟙 (yoneda.obj T))
    have : IsIso (hF.rep.fst (𝟙 (yoneda.obj T))) := hY.isIso_fst_of_isIso
    exact ⟨F, φ, α, (Spaces.IsAlgebraicSpace.yoneda_obj _).of_iso
      (asIso (hF.rep.fst (𝟙 (yoneda.obj T)))), hφ, hα, hF⟩
  obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_lift g y
  refine presheaf_of_isSheaf_of_fppfCover_of_le_isAffineHom hQ F.property α.hom 𝒰 fun i ↦ ?_
  -- Over `𝒰.X i`, the sheaf `F` presents the base change along `t` of the projection to `Y'`.
  obtain ⟨t, ⟨e⟩⟩ := h𝒰 i
  obtain ⟨φ', hφ', hα'⟩ := exists_presentation_pullback φ hφ hα (𝒰.f i) e
  let r := Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f t
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (r.app S).toFunctor.IsEquivalence :=
    Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app g f t S
  let E := r.equivalenceOfIsEquivalence
  have hE (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (E.inv.app S).toFunctor.IsEquivalence :=
    E.isEquivalence_inv_app S
  have hp := ((representableProperty_iff _ _).1 h).2 t (φ' ≫ E.inv) (pullback.fst _ _)
    (fun S ↦ inferInstance) (by
    rw [← hα']
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫ whiskerLeftIso φ'
      (whiskerLeftIso E.inv (Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _)))
  -- The pullback of sheaves is the pullback of presheaves, with the two factors exchanged.
  have hsq : IsPullback (pullback.snd (Scheme.fppfTopology.yoneda.map (𝒰.f i)) α).hom
      (pullback.fst (Scheme.fppfTopology.yoneda.map (𝒰.f i)) α).hom α.hom (yoneda.map (𝒰.f i)) :=
    ((IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map (𝒰.f i)) α).map
    (sheafToPresheaf _ _)).flip
  rw [← hsq.isoPullback_inv_snd]
  exact (Q.presheaf.cancel_left_of_respectsIso _ _).2 hp

end twoFiberProduct

end TauCeti.AlgebraicGeometry.StackInGroupoids
