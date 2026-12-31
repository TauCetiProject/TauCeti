/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Fpqc.Local
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp

/-!
# Fpqc descent of representable properties of morphisms of stacks

Let `P` be a property of morphisms of algebraic spaces which descends along fpqc covers of schemes
(`TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers`), for instance being smooth, étale,
unramified, quasi-compact, separated or proper. Let `f : X ⟶ Y` be a morphism of pseudofunctors on
schemes that is representable by algebraic spaces. This file shows that `f` has `P` if every scheme
over `Y` has an fpqc cover over which the base change of `f` has `P`
(`TauCeti.AlgebraicGeometry.RepresentableProperty.of_forall_exists_isFpqcCover`). In particular, `f`
has `P` if its base change to a smooth atlas `V ⟶ Y` does, because every morphism from a scheme to
`Y` lifts to `V` on a smooth cover
(`TauCeti.AlgebraicGeometry.RepresentableProperty.exists_ofSheafMap_comp_iso`).

## Main results

* `TauCeti.AlgebraicGeometry.RepresentableProperty.exists_ofSheafMap_comp_iso`: morphisms from
  schemes lift to an atlas after a cover.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_forall_exists_isFpqcCover`: fpqc descent.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_fst_of_forall_exists_iso_comp`: descent along
  a morphism to which morphisms from schemes lift after an fpqc cover.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_fst_of_smoothSpace_inf_surjectiveOnPoints`:
  descent along an atlas.
-/

public section

open CategoryTheory Bicategory MorphismProperty
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

namespace RepresentableProperty

/-- **Lifting to an atlas after a cover.** Let `P` be stable under composition and satisfied by
every étale atlas `h_W ⟶ F` of a presheaf `F`. Let `a : U ⟶ X` be a morphism from a scheme with the
representable property `P`, for instance a smooth atlas. For every morphism `y : T ⟶ X` from a
scheme there are morphisms of schemes `q : W ⟶ T` with `P` and `r : W ⟶ U` such that
`q ≫ y ≅ r ≫ a`. Moreover, `r` has every property `Q` of the same kind which `y` has. -/
theorem exists_ofSheafMap_comp_iso {P : MorphismProperty SchemePresheaf.{u}}
    [P.IsStableUnderComposition]
    (hP : ∀ ⦃F : SchemePresheaf.{u}⦄ ⦃W : Scheme.{u}⦄ (w : yoneda.obj W ⟶ F),
      Spaces.EtaleAtlas w → P w)
    {X : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X} (ha : RepresentableProperty P a)
    (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ X) :
    ∃ (W : Scheme.{u}) (q : W ⟶ T) (r : W ⟶ U), P (yoneda.map q) ∧
      (∀ ⦃Q : MorphismProperty SchemePresheaf.{u}⦄ [Q.IsStableUnderComposition],
        (∀ ⦃F : SchemePresheaf.{u}⦄ ⦃W : Scheme.{u}⦄ (w : yoneda.obj W ⟶ F),
          Spaces.EtaleAtlas w → Q w) → RepresentableProperty Q y → Q (yoneda.map r)) ∧
      Nonempty ((StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q) ≫ y :
        (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ X) ≅
          StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map r) ≫ a) := by
  -- `W` is an étale atlas of the algebraic space `T ×_X U`.
  obtain ⟨F, φ, hF, _⟩ := (isRepresentableBySpace_iff _).1
    ((isRepresentableBySpaces_iff a).1 ha.isRepresentableBySpaces y)
  obtain ⟨α, hα⟩ := StackInGroupoids.exists_ofSheafMap_eq (G := Scheme.fppfTopology.yoneda.obj T)
    (φ ≫ twoFiberProduct.fst.{u + 1, u} y a)
  obtain ⟨β, hβ⟩ := StackInGroupoids.exists_ofSheafMap_eq (G := Scheme.fppfTopology.yoneda.obj U)
    (φ ≫ twoFiberProduct.snd.{u + 1, u} y a)
  obtain ⟨W, w, hw⟩ := hF.exists_etaleAtlas
  let w' : Scheme.fppfTopology.yoneda.obj W ⟶ F := ⟨w⟩
  obtain ⟨q, hq⟩ := Scheme.fppfTopology.yoneda.map_surjective (w' ≫ α)
  obtain ⟨r, hr⟩ := Scheme.fppfTopology.yoneda.map_surjective (w' ≫ β)
  -- `(Scheme.fppfTopology.yoneda.map m).hom` is `yoneda.map m` by definition.
  have h {V : Scheme.{u}} {m : W ⟶ V} {δ : F ⟶ Scheme.fppfTopology.yoneda.obj V}
      (hm : Scheme.fppfTopology.yoneda.map m = w' ≫ δ) : yoneda.map m = w ≫ δ.hom :=
    (congrArg (fun m ↦ m.hom) hm).trans (ObjectProperty.FullSubcategory.comp_hom _ w' δ)
  refine ⟨W, q, r, h hq ▸ P.comp_mem _ _ (hP w hw) (ha.prop y φ α hα), fun Q _ hQ hy ↦
    h hr ▸ Q.comp_mem _ _ (hQ w hw)
      (StackInGroupoids.prop_hom_of_representableProperty_ofSheafMap
        ((representableProperty_iff_of_sourceEquiv φ (eqToIso hβ.symm)).2 (hy.baseChange_snd a))),
    ⟨?_⟩⟩
  -- `vcomp` is the composition `≫` of strong transformations by definition.
  refine whiskerRightIso (eqToIso (congrArg StackInGroupoids.ofSheafMap hq) ≪≫
    StackInGroupoids.ofSheafMapComp w' α ≪≫ whiskerLeftIso _ (eqToIso hα.symm)) y ≪≫ ?_ ≪≫
    whiskerRightIso (whiskerLeftIso _ (eqToIso hβ) ≪≫ (StackInGroupoids.ofSheafMapComp w' β).symm ≪≫
      eqToIso (congrArg StackInGroupoids.ofSheafMap hr.symm)) a
  exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso φ (twoFiberProduct.iso.{u + 1, u} y a) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm

section Descent

variable {P : MorphismProperty SchemePresheaf.{u}} [Spaces.DescendsAlongFpqcCovers P]
  {X Y : SchPseudofunctor.{u}}

/-- **Fpqc descent.** Let `f : X ⟶ Y` be representable by algebraic spaces. If every morphism
`y : T ⟶ Y` from a scheme has an fpqc cover `q : W ⟶ T` such that the base change `W ×_Y X ⟶ W`
along `q ≫ y` has `P`, then `f` has `P`. -/
theorem of_forall_exists_isFpqcCover {f : X ⟶ Y} (hf : IsRepresentableBySpaces f)
    (h : ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
      ∃ (W : Scheme.{u}) (q : W ⟶ T), IsFpqcCover q ∧
        RepresentableProperty P (twoFiberProduct.fst.{u + 1, u}
          (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q) ≫ y) f)) :
    RepresentableProperty P f := by
  refine (representableProperty_iff _ _).2 ⟨hf, fun T y F φ α hφ hα ↦ ?_⟩
  obtain ⟨W, q, _, hq⟩ := h y
  have hF : Spaces.IsAlgebraicSpace F.obj := by
    rw [← isRepresentableBySpace_ofPresheaf_iff, ← StackInGroupoids.ofSheaf_toSchPseudofunctor]
    exact (isRepresentableBySpace_iff_of_isEquivalence φ).2 ((isRepresentableBySpaces_iff f).1 hf y)
  have sq := IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map q) α
  -- `(sheafToPresheaf _ _).map β` is `β.hom`, and `(Scheme.fppfTopology.yoneda.map q).hom` is
  -- `yoneda.map q`, by definition.
  have sq' : IsPullback (Limits.pullback.snd (Scheme.fppfTopology.yoneda.map q) α).hom
      (Limits.pullback.fst (Scheme.fppfTopology.yoneda.map q) α).hom α.hom (yoneda.map q) :=
    (sq.map (sheafToPresheaf Scheme.fppfTopology (Type u))).flip
  refine Spaces.DescendsAlongFpqcCovers.of_isPullback q sq' hF
    (StackInGroupoids.prop_hom_of_representableProperty_ofSheafMap ?_)
  -- The fibre product `W ×_T F` of sheaves presents `W ×_T (T ×_Y X)`, which is `W ×_Y X`.
  let q' : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶
      (StackInGroupoids.ofScheme T).toSchPseudofunctor :=
    StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q)
  let α' : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶
      (StackInGroupoids.ofScheme T).toSchPseudofunctor := StackInGroupoids.ofSheafMap α
  let i : α' ≅ φ ≫ twoFiberProduct.fst.{u + 1, u} y f := eqToIso hα.symm
  obtain ⟨ψ, _, hψ, -⟩ := StackInGroupoids.exists_isEquivalence_twoFiberProduct_ofSheafMap sq
  have h₁ : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} q'
      (twoFiberProduct.fst.{u + 1, u} y f)) :=
    (representableProperty_fst_fst_iff q' y f).2 hq
  have h₂ : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} q' α') :=
    (representableProperty_iff_of_sourceEquiv (twoFiberProduct.mapRight.{u + 1, u} q' φ i)
      (twoFiberProduct.mapRightCompFst.{u + 1, u} q' φ i).symm).2 h₁
  exact (representableProperty_iff_of_sourceEquiv ψ (eqToIso hψ.symm)).2 h₂

/-- **Descent along a morphism with local lifts.** Let `f : X ⟶ Y` be representable by algebraic
spaces and let `g : Z ⟶ Y` be a morphism such that every `y : T ⟶ Y` from a scheme lifts to `Z`
after an fpqc cover of `T`. If the base change `Z ×_Y X ⟶ Z` has `P`, then so does `f`. -/
theorem of_fst_of_forall_exists_iso_comp {Z : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (hf : IsRepresentableBySpaces f) {g : Z ⟶ Y}
    (hg : ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
      ∃ (W : Scheme.{u}) (q : W ⟶ T) (r : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ Z),
        IsFpqcCover q ∧
          Nonempty (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map q) ≫ y ≅ r ≫ g))
    (h : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} g f)) :
    RepresentableProperty P f :=
  of_forall_exists_isFpqcCover hf fun _ y ↦
    let ⟨W, q, _, hq, ⟨e⟩⟩ := hg y
    ⟨W, q, hq, h.fst_of_iso_comp e⟩

/-- **Descent along an atlas.** Let `f : X ⟶ Y` be representable by algebraic spaces, and let
`a : V ⟶ Y` be a morphism from a scheme which is representable by algebraic spaces, smooth and
surjective, that is, a smooth atlas. If the base change `V ×_Y X ⟶ V` has `P`, then so does `f`. -/
theorem of_fst_of_smoothSpace_inf_surjectiveOnPoints {f : X ⟶ Y} (hf : IsRepresentableBySpaces f)
    {V : Scheme.{u}} {a : (StackInGroupoids.ofScheme V).toSchPseudofunctor ⟶ Y}
    (ha : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) a)
    (h : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} a f)) :
    RepresentableProperty P f := by
  refine of_fst_of_forall_exists_iso_comp hf (fun T y ↦ ?_) h
  obtain ⟨W, q, r, ⟨hq, hq'⟩, -, ⟨e⟩⟩ := ha.exists_ofSheafMap_comp_iso
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) y
  have : Smooth q := Spaces.SmoothSpace.yoneda_map_iff.1 hq
  have : Surjective q := Spaces.SurjectiveOnPoints.yoneda_map_iff.1 hq'
  exact ⟨W, q, _, inferInstance, ⟨e⟩⟩

end Descent

end RepresentableProperty

end TauCeti.AlgebraicGeometry
