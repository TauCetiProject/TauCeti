/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp

/-!
# Fpqc descent of representable properties of morphisms of stacks

Let `Q` be a property of morphisms of schemes which is étale local on the source and on the target,
stable under base change and under postcomposition with open immersions, and satisfies fpqc descent,
for instance being smooth, étale or unramified. Let `f : X ⟶ Y` be a morphism of pseudofunctors on
schemes that is representable by algebraic spaces. This file shows that `f` has `Q` if its base
changes to schemes over `Y` do after an fpqc cover
(`TauCeti.AlgebraicGeometry.RepresentableProperty.of_forall_exists_isFpqcCover`). In particular, `f`
has `Q` if its base change along a smooth surjective morphism `g : Y' ⟶ Y`, for instance a smooth
atlas of `Y`, does.

The second statement uses that a morphism from a scheme `T` to `Y` lifts to `Y'` on a smooth cover
of `T`. For a morphism `a : U ⟶ X` from a scheme with a representable property `P`, the lifting is
`TauCeti.AlgebraicGeometry.RepresentableProperty.exists_ofSheafMap_comp_iso`.

## Main results

* `TauCeti.AlgebraicGeometry.RepresentableProperty.exists_ofSheafMap_comp_iso`: morphisms from
  schemes lift to an atlas after a cover.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_forall_exists_isFpqcCover`: fpqc descent.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_fst_of_smoothSpace_inf_surjectiveOnPoints`:
  descent along an atlas.
-/

public section

open CategoryTheory Bicategory MorphismProperty
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-- The first projection of the 2-fibre product `Z ×_Y X` along isomorphic morphisms `z ≅ z'` from
`Z` to `Y` has the representable property `P` for `z` exactly when it has it for `z'`. -/
theorem representableProperty_fst_iff_of_iso {P : MorphismProperty SchemePresheaf.{u}}
    {X Y Z : SchPseudofunctor.{u}} {z z' : Z ⟶ Y} (e : z ≅ z') (f : X ⟶ Y) :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} z f) ↔
      RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} z' f) := by
  -- Through the swaps, this is the change of the right factor by `𝟙 Z` and `e`.
  let m := twoFiberProduct.mapRight.{u + 1, u} f (𝟙 Z) (e ≪≫ (λ_ z').symm)
  let κ := twoFiberProduct.swap.{u + 1, u} z f ≫ m ≫ twoFiberProduct.swap.{u + 1, u} f z'
  refine representableProperty_iff_of_sourceEquiv κ (Iso.symm ?_)
  exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso m (twoFiberProduct.swapCompFst.{u + 1, u} f z') ≪≫
    twoFiberProduct.mapRightCompSnd.{u + 1, u} f (𝟙 Z) _ ≪≫ ρ_ _) ≪≫
      twoFiberProduct.swapCompSnd.{u + 1, u} z f

namespace RepresentableProperty

/-- **Lifting to an atlas after a cover.** Let `P` respect isomorphisms, be stable under
composition, tested on schemes over the target and satisfied by every étale atlas `h_W ⟶ F` of a
presheaf `F`. Let `a : U ⟶ X` be a morphism from a scheme with the representable property `P`, for
instance a smooth atlas. For every morphism `y : T ⟶ X` from a scheme there are morphisms of schemes
`q : W ⟶ T` with `P` and `r : W ⟶ U` such that `q ≫ y ≅ r ≫ a`. -/
theorem exists_ofSheafMap_comp_iso {P : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso]
    [P.IsStableUnderComposition] [Spaces.IsTestedOnSchemes P]
    (hP : ∀ ⦃F : SchemePresheaf.{u}⦄ ⦃W : Scheme.{u}⦄ (w : yoneda.obj W ⟶ F),
      Spaces.EtaleAtlas w → P w)
    {X : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X} (ha : RepresentableProperty P a)
    (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ X) :
    ∃ (W : Scheme.{u}) (q : W ⟶ T) (r : W ⟶ U), P (yoneda.map q) ∧
      Nonempty ((StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q) ≫ y :
        (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ X) ≅
          StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map r) ≫ a) := by
  -- `W` is an étale atlas of the algebraic space `T ×_X U`.
  obtain ⟨F, φ, α, hF, _, hα, hPα⟩ := (representableProperty_iff_forall_exists a).1 ha y
  obtain ⟨W, w, hw⟩ := hF.exists_etaleAtlas
  let w' : Scheme.fppfTopology.yoneda.obj W ⟶ F := ⟨w⟩
  obtain ⟨q, hq⟩ := Scheme.fppfTopology.yoneda.map_surjective (w' ≫ α)
  obtain ⟨r, hr⟩ := StackInGroupoids.exists_ofSheafMap_yoneda_map_eq (T := W) (Y := U)
    (StackInGroupoids.ofSheafMap w' ≫ φ ≫ twoFiberProduct.snd.{u + 1, u} y a)
  refine ⟨W, q, r, ?_, ⟨?_⟩⟩
  · have h : yoneda.map q = w ≫ α.hom := congrArg (fun m ↦ m.hom) hq
    exact h ▸ P.comp_mem _ _ (hP w hw) hPα
  · refine whiskerRightIso (eqToIso (congrArg StackInGroupoids.ofSheafMap hq) ≪≫
      StackInGroupoids.ofSheafMapComp w' α ≪≫ whiskerLeftIso _ (eqToIso hα.symm)) y ≪≫ ?_ ≪≫
      whiskerRightIso (eqToIso hr) a
    exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso φ (twoFiberProduct.iso.{u + 1, u} y a) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm

section Descent

variable {Q : MorphismProperty Scheme.{u}} [Q.IsLocalAtSource Scheme.etalePrecoverage]
  [Q.IsLocalAtTarget Scheme.etalePrecoverage] [Q.RespectsRight @IsOpenImmersion]
  [Q.IsStableUnderBaseChange] [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
  {X Y Y' : SchPseudofunctor.{u}}

/-- **Fpqc descent over a scheme.** Let `g : Z ⟶ T` be a morphism to a scheme that is representable
by algebraic spaces and `q : W ⟶ T` an fpqc cover. If the projection `W ×_T Z ⟶ W` has `Q` étale
locally, then so does `g`. -/
theorem of_fst_ofSheafMap_of_isFpqcCover {W T : Scheme.{u}} (q : W ⟶ T) [IsFpqcCover q]
    {Z : SchPseudofunctor.{u}} {g : Z ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor}
    (hg : IsRepresentableBySpaces g)
    (h : RepresentableProperty (Spaces.EtaleLocal Q) (twoFiberProduct.fst.{u + 1, u}
      (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q)) g)) :
    RepresentableProperty (Spaces.EtaleLocal Q) g := by
  -- In a presentation of `Z` by an algebraic space `F`, the morphism `g` is a morphism `α` of
  -- sheaves.
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1
    (hg.isRepresentableBySpace (isRepresentableBySpace_ofScheme T))
  obtain ⟨α, hα⟩ := StackInGroupoids.exists_ofSheafMap_eq
    (G := Scheme.fppfTopology.yoneda.obj T) (φ ≫ g)
  have hα' : RepresentableProperty (Spaces.EtaleLocal Q) (StackInGroupoids.ofSheafMap α) ↔
      RepresentableProperty (Spaces.EtaleLocal Q) g :=
    representableProperty_iff_of_sourceEquiv φ (eqToIso hα.symm)
  rw [← hα', StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF
    (.yoneda_obj T)]
  -- `W ×_T F ⟶ W` has `Q` étale locally.
  let q' : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶
      (StackInGroupoids.ofScheme T).toSchPseudofunctor :=
    StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q)
  let α' : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶
      (StackInGroupoids.ofScheme T).toSchPseudofunctor := StackInGroupoids.ofSheafMap α
  let i : α' ≅ φ ≫ g := eqToIso hα.symm
  have h' : RepresentableProperty (Spaces.EtaleLocal Q) (twoFiberProduct.fst.{u + 1, u} q' α') :=
    (representableProperty_iff_of_sourceEquiv (twoFiberProduct.mapRight.{u + 1, u} q' φ i)
      (twoFiberProduct.mapRightCompFst.{u + 1, u} q' φ i).symm).2 h
  -- The 2-fibre product is presented by the fibre product of sheaves, so descent for morphisms of
  -- algebraic spaces applies.
  have sq := IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map q) α
  have sq' : IsPullback (Limits.pullback.snd (Scheme.fppfTopology.yoneda.map q) α).hom
      (Limits.pullback.fst (Scheme.fppfTopology.yoneda.map q) α).hom α.hom (yoneda.map q) :=
    (sq.map (sheafToPresheaf Scheme.fppfTopology (Type u))).flip
  let e := StackInGroupoids.ofSheafMapCompIsoOfEq sq.w
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((twoFiberProduct.lift.{u + 1, u} _ _ _ _ e).app S).toFunctor.IsEquivalence :=
    (StackInGroupoids.isPullback_iff_isEquivalence_lift_ofSheafMap_app e).1 sq S.as.unop
  exact .of_isPullback_yoneda_of_fpqc q sq' hF.exists_etaleAtlas
    ((StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace
      (Spaces.isAlgebraicSpace_of_isPullback sq' hF (.yoneda_obj W)
        (Spaces.IsAlgebraicSpace.yoneda_obj T).isSheaf
        (Spaces.IsAlgebraicSpace.yoneda_obj T).representableDiagonal) (.yoneda_obj W) _).1
      ((representableProperty_iff_of_sourceEquiv _
        (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ e).symm).2 h'))

/-- **Fpqc descent.** Let `f : X ⟶ Y` be representable by algebraic spaces. If every morphism
`y : T ⟶ Y` from a scheme has an fpqc cover `q : W ⟶ T` such that the base change `W ×_Y X ⟶ W`
along `q ≫ y` has `Q` étale locally, then `f` has `Q` étale locally. -/
theorem of_forall_exists_isFpqcCover {f : X ⟶ Y} (hf : IsRepresentableBySpaces f)
    (h : ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
      ∃ (W : Scheme.{u}) (q : W ⟶ T), IsFpqcCover q ∧
        RepresentableProperty (Spaces.EtaleLocal Q) (twoFiberProduct.fst.{u + 1, u}
          (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q) ≫ y) f)) :
    RepresentableProperty (Spaces.EtaleLocal Q) f := by
  refine representableProperty_iff_forall_fst.2 fun T y ↦ ?_
  obtain ⟨W, q, _, hq⟩ := h y
  exact of_fst_ofSheafMap_of_isFpqcCover q (hf.baseChange y)
    ((representableProperty_iff_of_sourceEquiv
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} y f _)
      (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm).2 hq)

/-- **Descent along an atlas.** Let `f : X ⟶ Y` be representable by algebraic spaces, and let
`a : V ⟶ Y` be a morphism from a scheme which is representable by algebraic spaces, smooth and
surjective, that is, a smooth atlas. If the base change `V ×_Y X ⟶ V` has `Q` étale locally, then so
does `f`. -/
theorem of_fst_of_smoothSpace_inf_surjectiveOnPoints {f : X ⟶ Y} (hf : IsRepresentableBySpaces f)
    {V : Scheme.{u}} {a : (StackInGroupoids.ofScheme V).toSchPseudofunctor ⟶ Y}
    (ha : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) a)
    (h : RepresentableProperty (Spaces.EtaleLocal Q) (twoFiberProduct.fst.{u + 1, u} a f)) :
    RepresentableProperty (Spaces.EtaleLocal Q) f := by
  refine of_forall_exists_isFpqcCover hf fun T y ↦ ?_
  obtain ⟨W, q, r, ⟨hq, hq'⟩, ⟨e⟩⟩ := ha.exists_ofSheafMap_comp_iso
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) y
  have : Smooth q := Spaces.SmoothSpace.yoneda_map_iff.1 hq
  have : Surjective q := Spaces.SurjectiveOnPoints.yoneda_map_iff.1 hq'
  refine ⟨W, q, inferInstance, (representableProperty_fst_iff_of_iso e f).2 ?_⟩
  exact (representableProperty_iff_of_sourceEquiv
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} a f _)
    (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm).1 (h.baseChange _)

end Descent

end RepresentableProperty

end TauCeti.AlgebraicGeometry
