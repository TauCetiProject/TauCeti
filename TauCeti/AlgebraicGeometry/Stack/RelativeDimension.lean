/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import TauCeti.AlgebraicGeometry.Fibers.Dimension.Local
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FiberDimension
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.LeftIso

/-!
# Relative dimension of a morphism of stacks at a point

Let `f : X ⟶ Y` be a morphism of pseudofunctors on schemes, for instance of algebraic stacks, which
is representable by algebraic spaces and locally of finite type. Its *relative dimension* at a point
`p ∈ |X|` is the dimension at `p` of the fibre of `f` through `p`. It is defined by reduction to
schemes: choose a scheme `T` over `Y`, an étale morphism `W ⟶ T ×_Y X` from a scheme, and a point
`w : W` over `p`. The relative dimension is the dimension at `w` of the fibre through `w` of the
composite `h : W ⟶ T`. For a smooth atlas `h_U ⟶ X` of an algebraic stack this is the number
subtracted from the dimension of `U` in the dimension of `X` (Stacks, Lemma 100.12.1 (0AFM)).

The value does not depend on the choices. For a fixed `T`, two étale charts of `T ×_Y X` are
compared on an étale chart of their fibre product, because precomposing with an étale morphism
preserves local fibre dimension. Given two schemes `T₁` and `T₂` over `Y`, some scheme `B` maps to
both base changes of `X`, compatibly with the maps to `X`. As local fibre dimension is stable under
base change of schemes, this gives two sections of base changes of `f` to `B` with isomorphic
composites to `X`, which an equivalence of the base changes identifies
(`TauCeti.Stack.twoFiberProduct.exists_nonempty_comp_mapLeftIso_iso`).

## Main declarations

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.relDimAt`: the relative dimension at a point.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.fiberDimAt_eq_relDimAt`: its computation on any étale
  chart of any base change to a scheme, with `relDimAt_ofSheafMap_yoneda_map` the case of a morphism
  of schemes.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.relDimAt_fst`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.relDimAt_snd`: stability under base change.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.relDimAt_comp`: additivity for the composite of a
  smooth morphism and one locally of finite type.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.relDimAt_eq_zero_of_isEtaleSpace`: étale morphisms
  have relative dimension zero.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.isLocallyConstant_relDimAt`: the relative dimension of
  a smooth morphism is locally constant.

## References

* [Stacks Project, Section 100.12](https://stacks.math.columbia.edu/tag/0AFL)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids hiding twoFiberProduct

universe u

namespace SchPseudofunctor

variable {X Y Z : SchPseudofunctor.{u}} {f : X ⟶ Y} {T W : Scheme.{u}}

private theorem locallyOfFiniteType_of_chart
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f)
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y} {h : W ⟶ T}
    {ψ : (ofScheme W).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f}
    (hψ : RepresentableProperty Spaces.IsEtaleSpace ψ)
    (e : ψ ≫ twoFiberProduct.fst.{u + 1, u} y f =
      ofSheafMap (Scheme.fppfTopology.yoneda.map h)) : LocallyOfFiniteType h :=
  Spaces.LocallyOfFiniteTypeSpace.yoneda_map_iff.1
    (hf.prop_of_isEtaleSpace (fun _ _ _ h ↦ h.locallyOfFiniteTypeSpace) hψ e)

/-- The value `n` is the local fibre dimension, at a point over `r`, of the structure map `W ⟶ T` of
some étale chart `W` of `T ×_Y X`. -/
private def IsRelDimAt {y : (ofScheme T).toSchPseudofunctor ⟶ Y}
    (r : pointSet (twoFiberProduct.{u + 1, u} y f)) (n : WithBot ℕ∞) : Prop :=
  ∃ (W : Scheme.{u}) (h : W ⟶ T)
    (ψ : (ofScheme W).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f) (w : W),
    RepresentableProperty Spaces.IsEtaleSpace ψ ∧
      ψ ≫ twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap (Scheme.fppfTopology.yoneda.map h) ∧
        pointSetOfHom ψ w = r ∧ h.fiberDimAt w = n

private theorem exists_isRelDimAt (hf : IsRepresentableBySpaces f)
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y}
    (r : pointSet (twoFiberProduct.{u + 1, u} y f)) : ∃ n, IsRelDimAt r n := by
  obtain ⟨W, ψ, hψ, hs⟩ := ((isRepresentableBySpaces_iff f).1 hf y).exists_isEtaleSpace
  obtain ⟨h, e⟩ := exists_ofSheafMap_yoneda_map_eq (ψ ≫ twoFiberProduct.fst.{u + 1, u} y f)
  obtain ⟨w, hw⟩ := hs r
  exact ⟨_, W, h, ψ, w, hψ, e, hw, rfl⟩

/-- Points of `W` and of its image under a map of schemes, through the map of stacks. -/
private theorem apply_eq_of_pointSetOfHom_eq {a : W ⟶ T} {w : W} {t : T}
    (h : pointSetOfHom (X := (ofScheme T).toSchPseudofunctor) (U := W)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map a)) w = schemeEquivPointSet T t) : a w = t :=
  (schemeEquivPointSet T).injective ((pointSetOfHom_ofSheafMap_yoneda_map a w).symm.trans h)

/-- Two étale charts of the same base change `T ×_Y X` give the same local fibre dimension at points
with the same image: compare them on an étale chart of their fibre product over `T ×_Y X`. -/
private theorem IsRelDimAt.unique {y : (ofScheme T).toSchPseudofunctor ⟶ Y}
    {r : pointSet (twoFiberProduct.{u + 1, u} y f)}
    {n m : WithBot ℕ∞} (hn : IsRelDimAt r n) (hm : IsRelDimAt r m) : n = m := by
  obtain ⟨W₁, h₁, ψ₁, w₁, hψ₁, e₁, hw₁, rfl⟩ := hn
  obtain ⟨W₂, h₂, ψ₂, w₂, hψ₂, e₂, hw₂, rfl⟩ := hm
  obtain ⟨z, hz₁, hz₂⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq ψ₁ ψ₂
    (p := schemeEquivPointSet W₁ w₁) (q := schemeEquivPointSet W₂ w₂)
    (by rw [pointSetMap_schemeEquivPointSet, pointSetMap_schemeEquivPointSet, hw₁, hw₂])
  obtain ⟨W, ψ, hψ, hs⟩ :=
    ((isRepresentableBySpaces_iff ψ₂).1 hψ₂.isRepresentableBySpaces ψ₁).exists_isEtaleSpace
  obtain ⟨w, rfl⟩ := hs z
  obtain ⟨a₁, ha₁⟩ := exists_ofSheafMap_yoneda_map_eq (ψ ≫ twoFiberProduct.fst.{u + 1, u} ψ₁ ψ₂)
  obtain ⟨a₂, ha₂⟩ := exists_ofSheafMap_yoneda_map_eq (ψ ≫ twoFiberProduct.snd.{u + 1, u} ψ₁ ψ₂)
  have : Etale a₁ := Spaces.IsEtaleSpace.yoneda_map_iff.1 <|
    (representableProperty_ofSheafMap_yoneda_map_iff a₁).1 <|
      ha₁ ▸ hψ.comp (hψ₂.baseChange ψ₁)
  have : Etale a₂ := Spaces.IsEtaleSpace.yoneda_map_iff.1 <|
    (representableProperty_ofSheafMap_yoneda_map_iff a₂).1 <|
      ha₂ ▸ hψ.comp (hψ₁.baseChange_snd ψ₂)
  -- Both composites `W ⟶ T` are the structure map of `W` over `T ×_Y X`.
  have hcomp : a₁ ≫ h₁ = a₂ ≫ h₂ := by
    apply ofSheafMap_yoneda_map_injective
    refine (ofSheafMap_yoneda_map_comp a₁ h₁).trans (.trans ?_
      (ofSheafMap_yoneda_map_comp a₂ h₂).symm)
    refine Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ?_
    exact eqToIso (congrArg₂ (· ≫ ·) ha₁.symm e₁.symm) ≪≫ (α_ _ _ _) ≪≫
      whiskerLeftIso ψ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (twoFiberProduct.iso.{u + 1, u} ψ₁ ψ₂) _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ eqToIso (congrArg₂ (· ≫ ·) ha₂ e₂)
  have hw₁ : a₁ w = w₁ := apply_eq_of_pointSetOfHom_eq (by
    rw [← hz₁, pointSetMap_pointSetOfHom]; exact congrArg (pointSetOfHom · w) ha₁.symm)
  have hw₂ : a₂ w = w₂ := apply_eq_of_pointSetOfHom_eq (by
    rw [← hz₂, pointSetMap_pointSetOfHom]; exact congrArg (pointSetOfHom · w) ha₂.symm)
  rw [← hw₁, ← hw₂, ← a₁.fiberDimAt_comp_of_etale h₁, ← a₂.fiberDimAt_comp_of_etale h₂, hcomp]

/-- Étale charts are transported along equivalences of 2-fibre products over `T`. -/
private theorem IsRelDimAt.map {y y' : (ofScheme T).toSchPseudofunctor ⟶ Y}
    {r : pointSet (twoFiberProduct.{u + 1, u} y f)} {n : WithBot ℕ∞} (hn : IsRelDimAt r n)
    (G : twoFiberProduct.{u + 1, u} y f ⟶ twoFiberProduct.{u + 1, u} y' f)
    [∀ S, (G.app S).toFunctor.IsEquivalence]
    (eG : G ≫ twoFiberProduct.fst.{u + 1, u} y' f ≅ twoFiberProduct.fst.{u + 1, u} y f) :
    IsRelDimAt (pointSetMap G r) n := by
  obtain ⟨W, h, ψ, w, hψ, e, rfl, hn⟩ := hn
  exact ⟨W, h, ψ ≫ G, w, hψ.comp_of_isEquivalence G,
    (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (α_ _ _ _ ≪≫ whiskerLeftIso ψ eG)).trans e, (pointSetMap_pointSetOfHom ψ G w).symm, hn⟩

/-- For `γ : h_B ⟶ h_T`, the 2-fibre product of `T ×_Y X ⟶ T` and `γ` is `B ×_Y X`. -/
private noncomputable abbrev pasting {B : Scheme.{u}} (y : (ofScheme T).toSchPseudofunctor ⟶ Y)
    (f : X ⟶ Y) (γ : (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) :
    twoFiberProduct.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} y f) γ ⟶
      twoFiberProduct.{u + 1, u} (γ ≫ y) f :=
  twoFiberProduct.swap.{u + 1, u} _ γ ≫ twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} y f γ

private noncomputable def pastingCompFst {B : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y) (f : X ⟶ Y)
    (γ : (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) :
    pasting y f γ ≫ twoFiberProduct.fst.{u + 1, u} (γ ≫ y) f ≅
      twoFiberProduct.snd.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} y f) γ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _) ≪≫
    twoFiberProduct.swapCompFst.{u + 1, u} _ γ

private noncomputable def pastingCompSnd {B : Scheme.{u}}
    (y : (ofScheme T).toSchPseudofunctor ⟶ Y) (f : X ⟶ Y)
    (γ : (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor) :
    pasting y f γ ≫ twoFiberProduct.snd.{u + 1, u} (γ ≫ y) f ≅
      twoFiberProduct.fst.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} y f) γ ≫
        twoFiberProduct.snd.{u + 1, u} y f :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} y f γ) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.swapCompSnd.{u + 1, u} _ γ) _

/-- The 2-fibre product of the stacks of two schemes over a third is the stack of a fibre product of
schemes. -/
private theorem exists_scheme_twoFiberProduct {B : Scheme.{u}}
    {η : (ofScheme W).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor} {h : W ⟶ T}
    (hη : η = ofSheafMap (Scheme.fppfTopology.yoneda.map h)) (g : B ⟶ T) :
    ∃ (W' : Scheme.{u}) (a : W' ⟶ W) (h' : W' ⟶ B)
      (L : (ofScheme W').toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} η
        (show (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor from
          ofSheafMap (Scheme.fppfTopology.yoneda.map g))),
      IsPullback a h' h g ∧ (∀ S, (L.app S).toFunctor.IsEquivalence) ∧
        L ≫ twoFiberProduct.fst.{u + 1, u} _ _ = ofSheafMap (Scheme.fppfTopology.yoneda.map a) ∧
          L ≫ twoFiberProduct.snd.{u + 1, u} _ _ =
            ofSheafMap (Scheme.fppfTopology.yoneda.map h') := by
  subst hη
  have H := IsPullback.of_hasPullback h g
  refine ⟨_, _, _, twoFiberProduct.lift.{u + 1, u} _ _ _ _
    (ofSheafMapCompIsoOfEq (H.map Scheme.fppfTopology.yoneda).w), H,
    fun S ↦ isEquivalence_lift_ofSheafMap_yoneda_map_app H _ S.as.unop, ?_, ?_⟩
  · exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _)
  · exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _)

/-- Étale charts are stable under base change along morphisms of schemes `B ⟶ T`. -/
private theorem IsRelDimAt.baseChange
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f) {B : Scheme.{u}}
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y} (g : B ⟶ T) {n : WithBot ℕ∞}
    (r : pointSet (twoFiberProduct.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} y f)
      (show (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor from
        ofSheafMap (Scheme.fppfTopology.yoneda.map g))))
    (hn : IsRelDimAt (pointSetMap (twoFiberProduct.fst.{u + 1, u} _ _) r) n) :
    IsRelDimAt (pointSetMap (pasting y f _) r) n := by
  obtain ⟨W, h, ψ, w, hψ, e, hw, rfl⟩ := hn
  have := locallyOfFiniteType_of_chart hf hψ e
  let π := twoFiberProduct.fst.{u + 1, u} y f
  let γ : (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map g)
  -- The base change of `ψ` to `(T ×_Y X) ×_T B` is `W ×_T B`, a scheme `W'`.
  obtain ⟨W', a, h', L, H, hL, hLa, hLh⟩ := exists_scheme_twoFiberProduct e g
  let E := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π γ ψ
  let E' := E.equivalenceOfIsEquivalence
  have hE' := E'.isEquivalence_inv_app
  let K : (ofScheme W').toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} ψ (twoFiberProduct.fst.{u + 1, u} π γ) := L ≫ E'.inv
  let κ : K ≫ E ≅ L := α_ _ _ _ ≪≫ whiskerLeftIso L E'.counit ≪≫ ρ_ L
  have hK (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (K.app S).toFunctor.IsEquivalence :=
    inferInstance
  have hKfst : K ≫ twoFiberProduct.fst.{u + 1, u} ψ _ =
      ofSheafMap (Scheme.fppfTopology.yoneda.map a) := by
    rw [← hLa]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (whiskerLeftIso K (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso κ _)
  obtain ⟨z, hz₁, hz₂⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq ψ
    (twoFiberProduct.fst.{u + 1, u} π γ) (p := schemeEquivPointSet W w) (q := r)
    ((pointSetMap_schemeEquivPointSet ψ w).trans hw)
  obtain ⟨w', rfl⟩ := pointSetOfHom_surjective_iff.2
    (pointSetMap_bijective_of_isEquivalence K).surjective z
  have hw' : a w' = w := apply_eq_of_pointSetOfHom_eq (by
    rw [← hz₁, pointSetMap_pointSetOfHom]; exact congrArg (pointSetOfHom · w') hKfst.symm)
  have hétale : RepresentableProperty Spaces.IsEtaleSpace
      (K ≫ twoFiberProduct.snd.{u + 1, u} ψ (twoFiberProduct.fst.{u + 1, u} π γ)) :=
    (representableProperty_iff_of_sourceEquiv K (Iso.refl _)).2 (hψ.baseChange_snd _)
  refine ⟨W', h', (K ≫ twoFiberProduct.snd.{u + 1, u} ψ _) ≫ pasting y f γ, w',
    hétale.comp_of_isEquivalence _, ?_, ?_, ?_⟩
  · rw [← hLh]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (pastingCompFst y f γ) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso K (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} π γ ψ).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso κ _)
  · rw [← pointSetMap_pointSetOfHom, ← pointSetMap_pointSetOfHom, hz₂]
  · rw [H.fiberDimAt_eq, hw']

/-- Let `σ : h_B ⟶ T ×_Y X` be a morphism from a scheme. A chart at `σ b` gives one at `s b` for a
section `s` of a base change `B ×_Y X ⟶ B` with the same composite to `X` as `σ`. -/
private theorem IsRelDimAt.exists_section
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f) {B : Scheme.{u}}
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y}
    (σ : (ofScheme B).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f) (b : B)
    {n : WithBot ℕ∞} (hn : IsRelDimAt (pointSetOfHom σ b) n) :
    ∃ (z : (ofScheme B).toSchPseudofunctor ⟶ Y)
      (s : (ofScheme B).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} z f),
      Nonempty (s ≫ twoFiberProduct.fst.{u + 1, u} z f ≅ 𝟙 _) ∧
        Nonempty (s ≫ twoFiberProduct.snd.{u + 1, u} z f ≅ σ ≫ twoFiberProduct.snd.{u + 1, u} y f) ∧
          IsRelDimAt (pointSetOfHom s b) n := by
  obtain ⟨g, hg⟩ := exists_ofSheafMap_yoneda_map_eq (σ ≫ twoFiberProduct.fst.{u + 1, u} y f)
  let γ : (ofScheme B).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map g)
  let L := twoFiberProduct.lift.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} y f) γ σ (𝟙 _)
    (eqToIso hg ≪≫ (λ_ γ).symm)
  let eL₁ : L ≫ twoFiberProduct.fst.{u + 1, u} _ _ ≅ σ :=
    twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _
  let eL₂ : L ≫ twoFiberProduct.snd.{u + 1, u} _ _ ≅ 𝟙 _ :=
    twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _
  refine ⟨γ ≫ y, L ≫ pasting y f γ, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact α_ _ _ _ ≪≫ whiskerLeftIso L (pastingCompFst y f γ) ≪≫ eL₂
  · exact α_ _ _ _ ≪≫ whiskerLeftIso L (pastingCompSnd y f γ) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso eL₁ _
  · rw [← pointSetMap_pointSetOfHom]
    refine IsRelDimAt.baseChange hf g _ ?_
    rwa [pointSetMap_pointSetOfHom, pointSetOfHom_eq_of_iso eL₁]

/-- **Independence of the chart.** Charts of base changes `T₁ ×_Y X` and `T₂ ×_Y X` give the same
local fibre dimension at points with the same image in `X`. -/
private theorem IsRelDimAt.eq_of_snd_eq
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f) {T₁ T₂ : Scheme.{u}}
    {y₁ : (ofScheme T₁).toSchPseudofunctor ⟶ Y} {y₂ : (ofScheme T₂).toSchPseudofunctor ⟶ Y}
    {r₁ : pointSet (twoFiberProduct.{u + 1, u} y₁ f)}
    {r₂ : pointSet (twoFiberProduct.{u + 1, u} y₂ f)} {n₁ n₂ : WithBot ℕ∞}
    (h₁ : IsRelDimAt r₁ n₁) (h₂ : IsRelDimAt r₂ n₂)
    (h : pointSetMap (twoFiberProduct.snd.{u + 1, u} y₁ f) r₁ =
      pointSetMap (twoFiberProduct.snd.{u + 1, u} y₂ f) r₂) : n₁ = n₂ := by
  -- A scheme `B` mapping to both base changes, with isomorphic composites to `X`, and a point `b`
  -- over `r₁` and `r₂`.
  obtain ⟨t, rfl, rfl⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq _ _ h
  obtain ⟨B, σ, b, rfl⟩ := exists_pointSetOfHom_eq t
  rw [pointSetMap_pointSetOfHom] at h₁ h₂
  obtain ⟨z₁, s₁, ⟨a₁⟩, ⟨c₁⟩, hs₁⟩ := h₁.exists_section hf
  obtain ⟨z₂, s₂, ⟨a₂⟩, ⟨c₂⟩, hs₂⟩ := h₂.exists_section hf
  -- An equivalence `B ×_Y X ≃ B ×_Y X` over `B` moves the first section to the second.
  obtain ⟨ε, ⟨eε⟩⟩ := twoFiberProduct.exists_nonempty_comp_mapLeftIso_iso.{u + 1, u} s₁ s₂ a₁ a₂
    (c₁ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso σ (twoFiberProduct.iso.{u + 1, u} _ _) ≪≫
      (α_ _ _ _).symm ≪≫ c₂.symm)
  have hs := hs₁.map (twoFiberProduct.mapLeftIso.{u + 1, u} ε f)
    (twoFiberProduct.mapLeftIsoCompFst.{u + 1, u} ε f)
  rw [pointSetMap_pointSetOfHom, pointSetOfHom_eq_of_iso eε] at hs
  exact hs.unique hs₂

/-! ### The relative dimension -/

/-- The *relative dimension* at a point `p ∈ |X|` of a morphism `f : X ⟶ Y` representable by
algebraic spaces and locally of finite type: the local fibre dimension of `h : W ⟶ T` at `w`, for
any scheme `T` over `Y`, any étale morphism `W ⟶ T ×_Y X` from a scheme with composite `h`, and any
`w : W` over `p`. It does not depend on these choices (`fiberDimAt_eq_relDimAt`). For other
morphisms the definition returns a value without geometric meaning. -/
noncomputable def relDimAt (f : X ⟶ Y) (p : X.pointSet) : ℕ :=
  sInf {n : ℕ | ∃ (T : Scheme.{u}) (y : (ofScheme T).toSchPseudofunctor ⟶ Y)
    (r : pointSet (twoFiberProduct.{u + 1, u} y f)),
      pointSetMap (twoFiberProduct.snd.{u + 1, u} y f) r = p ∧ IsRelDimAt r n}

private theorem IsRelDimAt.eq_relDimAt
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f)
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y} {r : pointSet (twoFiberProduct.{u + 1, u} y f)}
    {n : WithBot ℕ∞} (hn : IsRelDimAt r n) :
    n = relDimAt f (pointSetMap (twoFiberProduct.snd.{u + 1, u} y f) r) := by
  obtain ⟨W, h, ψ, w, hψ, e, -, rfl⟩ := id hn
  have := locallyOfFiniteType_of_chart hf hψ e
  obtain ⟨m, hm⟩ := h.exists_fiberDimAt_eq_natCast w
  rw [hm] at hn ⊢
  have hset : {n : ℕ | ∃ (T' : Scheme.{u}) (y' : (ofScheme T').toSchPseudofunctor ⟶ Y)
      (r' : pointSet (twoFiberProduct.{u + 1, u} y' f)),
        pointSetMap (twoFiberProduct.snd.{u + 1, u} y' f) r' =
          pointSetMap (twoFiberProduct.snd.{u + 1, u} y f) r ∧ IsRelDimAt r' n} = {m} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨T, y, r, rfl, hn⟩, ?_⟩
    rintro n ⟨T', y', r', hr', hn'⟩
    exact_mod_cast hn'.eq_of_snd_eq hf hn hr'
  rw [relDimAt, hset, csInf_singleton]

/-- **Computing the relative dimension on a chart.** Let `f : X ⟶ Y` be representable by algebraic
spaces and locally of finite type, `T` a scheme over `Y`, and `ψ : W ⟶ T ×_Y X` an étale morphism
from a scheme with structure map `h : W ⟶ T`. Then the relative dimension of `f` at the image of
`w : W` is the dimension at `w` of the fibre of `h` through `w`. -/
theorem fiberDimAt_eq_relDimAt (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f)
    {y : (ofScheme T).toSchPseudofunctor ⟶ Y} {h : W ⟶ T}
    {ψ : (ofScheme W).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f}
    (hψ : RepresentableProperty Spaces.IsEtaleSpace ψ)
    (e : ψ ≫ twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap (Scheme.fppfTopology.yoneda.map h))
    (w : W) :
    h.fiberDimAt w =
      relDimAt f (pointSetOfHom (ψ ≫ twoFiberProduct.snd.{u + 1, u} y f) w) := by
  rw [← pointSetMap_pointSetOfHom]
  exact IsRelDimAt.eq_relDimAt hf ⟨W, h, ψ, w, hψ, e, rfl, rfl⟩

/-- Every point of `X` lies on an étale chart of a base change of `f`. -/
theorem exists_isEtaleSpace_twoFiberProduct (hf : IsRepresentableBySpaces f) (p : X.pointSet) :
    ∃ (T : Scheme.{u}) (y : (ofScheme T).toSchPseudofunctor ⟶ Y) (W : Scheme.{u}) (h : W ⟶ T)
      (ψ : (ofScheme W).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f) (w : W),
      RepresentableProperty Spaces.IsEtaleSpace ψ ∧
        ψ ≫ twoFiberProduct.fst.{u + 1, u} y f = ofSheafMap (Scheme.fppfTopology.yoneda.map h) ∧
          pointSetOfHom (ψ ≫ twoFiberProduct.snd.{u + 1, u} y f) w = p := by
  obtain ⟨T, y, t, ht⟩ := exists_pointSetOfHom_eq (pointSetMap f p)
  obtain ⟨r, -, hr⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq y f
    (p := schemeEquivPointSet T t) (q := p) (by rw [pointSetMap_schemeEquivPointSet, ht])
  obtain ⟨-, W, h, ψ, w, hψ, e, hw, -⟩ := exists_isRelDimAt hf r
  exact ⟨T, y, W, h, ψ, w, hψ, e, by rw [← pointSetMap_pointSetOfHom, hw, hr]⟩

/-- 2-isomorphic morphisms have the same relative dimension. -/
theorem relDimAt_eq_of_iso {f f' : X ⟶ Y} (e : f ≅ f') : relDimAt f = relDimAt f' := by
  -- Charts of the base changes of `f` give charts of those of `f'`.
  have key {f f' : X ⟶ Y} (e : f ≅ f') {p : X.pointSet} {n : ℕ} :
      (∃ (T : Scheme.{u}) (y : (ofScheme T).toSchPseudofunctor ⟶ Y)
        (r : pointSet (twoFiberProduct.{u + 1, u} y f)),
          pointSetMap (twoFiberProduct.snd.{u + 1, u} y f) r = p ∧ IsRelDimAt r n) →
      ∃ (T : Scheme.{u}) (y : (ofScheme T).toSchPseudofunctor ⟶ Y)
        (r : pointSet (twoFiberProduct.{u + 1, u} y f')),
          pointSetMap (twoFiberProduct.snd.{u + 1, u} y f') r = p ∧ IsRelDimAt r n := by
    rintro ⟨T, y, r, rfl, W, h, ψ, w, hψ, hfst, rfl, hn⟩
    let G := twoFiberProduct.mapRight.{u + 1, u} y (𝟙 X) (e ≪≫ (λ_ f').symm)
    refine ⟨T, y, pointSetMap G (pointSetOfHom ψ w), ?_, W, h, ψ ≫ G, w,
      hψ.comp_of_isEquivalence G, ?_, (pointSetMap_pointSetOfHom ψ G w).symm, hn⟩
    · exact (congrFun (pointSetMap_comp G _) _).symm.trans (congrFun (pointSetMap_eq_of_iso
        (twoFiberProduct.mapRightCompSnd.{u + 1, u} y (𝟙 X) _ ≪≫ ρ_ _)) _)
    · rw [← hfst]
      exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso ψ (twoFiberProduct.mapRightCompFst.{u + 1, u} y (𝟙 X) _))
  funext p
  exact congrArg sInf (Set.ext fun n ↦ ⟨key e, key e.symm⟩)

/-- **Relative dimension over a scheme.** Let `f : X ⟶ h_T` be a morphism to the stack of a scheme,
representable by algebraic spaces and locally of finite type, and `ψ : W ⟶ X` an étale morphism from
a scheme with composite `h : W ⟶ T`. Then the relative dimension of `f` at the image of `w : W` is
the dimension at `w` of the fibre of `h` through `w`. -/
theorem fiberDimAt_eq_relDimAt_of_comp_eq {f : X ⟶ (ofScheme T).toSchPseudofunctor}
    (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f)
    {ψ : (ofScheme W).toSchPseudofunctor ⟶ X} (hψ : RepresentableProperty Spaces.IsEtaleSpace ψ)
    {h : W ⟶ T} (e : ψ ≫ f = ofSheafMap (Scheme.fppfTopology.yoneda.map h)) (w : W) :
    h.fiberDimAt w = relDimAt f (pointSetOfHom ψ w) := by
  -- `X` is the base change of `f` along the identity of `T`.
  let L : X ⟶ twoFiberProduct.{u + 1, u} (𝟙 _) f :=
    twoFiberProduct.lift.{u + 1, u} (𝟙 _) f f (𝟙 X) (ρ_ f ≪≫ (λ_ f).symm)
  let eL₂ : L ≫ twoFiberProduct.snd.{u + 1, u} (𝟙 _) f ≅ 𝟙 X :=
    twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _
  have hL (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (L.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_app_of_comp_iso L _ eL₂ S
  rw [fiberDimAt_eq_relDimAt hf (hψ.comp_of_isEquivalence L) (h := h) _ w]
  · exact congrArg (fun p ↦ (relDimAt f p : WithBot ℕ∞)) (congrFun
      (pointSetOfHom_eq_of_iso (α_ _ _ _ ≪≫ whiskerLeftIso ψ eL₂ ≪≫ ρ_ ψ)) w)
  · rw [← e]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (α_ _ _ _ ≪≫ whiskerLeftIso ψ (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _))

/-- **Relative dimension of a morphism of schemes.** For `h : W ⟶ T` locally of finite type, the
relative dimension of the morphism of stacks induced by `h` at the point `w : W` is the dimension at
`w` of the fibre of `h` through `w`. -/
theorem relDimAt_ofSheafMap_yoneda_map (h : W ⟶ T) [LocallyOfFiniteType h] (w : W) :
    (relDimAt (X := (ofScheme W).toSchPseudofunctor) (Y := (ofScheme T).toSchPseudofunctor)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map h)) (schemeEquivPointSet W w) : WithBot ℕ∞) =
        h.fiberDimAt w := by
  have hid : RepresentableProperty Spaces.IsEtaleSpace (𝟙 (ofScheme W).toSchPseudofunctor) :=
    .of_isEquivalence_of_respectsIso
      (fun _ ↦ .id ⟨_, 𝟙 _, .of_isIso _⟩) _
  rw [← pointSetOfHom_id]
  exact (fiberDimAt_eq_relDimAt_of_comp_eq
    ((representableProperty_ofSheafMap_yoneda_map_iff h).2
      (Spaces.LocallyOfFiniteTypeSpace.yoneda_map_iff.2 ‹_›)) hid
    (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (λ_ _)) w).symm

/-- **Relative dimension of a base change.** The relative dimension of `Y' ×_Y X ⟶ Y'` at a point is
that of `f : X ⟶ Y` at its image in `X`. -/
theorem relDimAt_fst (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f) (g : Z ⟶ Y)
    (r : pointSet (twoFiberProduct.{u + 1, u} g f)) :
    relDimAt (twoFiberProduct.fst.{u + 1, u} g f) r =
      relDimAt f (pointSetMap (twoFiberProduct.snd.{u + 1, u} g f) r) := by
  have hf' := hf.baseChange g
  obtain ⟨T, z, W, h, ψ, w, hψ, e, rfl⟩ :=
    exists_isEtaleSpace_twoFiberProduct hf'.isRepresentableBySpaces r
  -- `T ×_{Y'} (Y' ×_Y X)` is `T ×_Y X`.
  let Q := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f z
  have hQ : (ψ ≫ Q) ≫ twoFiberProduct.fst.{u + 1, u} (z ≫ g) f =
      ofSheafMap (Scheme.fppfTopology.yoneda.map h) := by
    rw [← e]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
      whiskerLeftIso ψ (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _))
  have h₁ := fiberDimAt_eq_relDimAt hf' hψ e w
  have h₂ := fiberDimAt_eq_relDimAt hf (hψ.comp_of_isEquivalence Q) hQ w
  rw [pointSetMap_pointSetOfHom]
  have h₃ := h₁.symm.trans h₂
  rw [pointSetOfHom_eq_of_iso (α_ _ _ _ ≪≫
    whiskerLeftIso ψ (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g f z) ≪≫
      (α_ _ _ _).symm)] at h₃
  exact_mod_cast h₃

/-- **Relative dimension of a base change**, written as the second projection: the relative
dimension of `X ×_Y Y' ⟶ Y'` at a point is that of `f : X ⟶ Y` at its image in `X`. -/
theorem relDimAt_snd (hf : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f) (g : Z ⟶ Y)
    (r : pointSet (twoFiberProduct.{u + 1, u} f g)) :
    relDimAt (twoFiberProduct.snd.{u + 1, u} f g) r =
      relDimAt f (pointSetMap (twoFiberProduct.fst.{u + 1, u} f g) r) := by
  have hf' := hf.baseChange_snd g
  obtain ⟨T, z, W, h, ψ, w, hψ, e, rfl⟩ :=
    exists_isEtaleSpace_twoFiberProduct hf'.isRepresentableBySpaces r
  -- Replace `X ×_Y Y'` by `Y' ×_Y X`.
  let σ := twoFiberProduct.swap.{u + 1, u} f g
  let G := twoFiberProduct.mapRight.{u + 1, u} z σ (twoFiberProduct.swapCompFst.{u + 1, u} f g).symm
  have hG : (ψ ≫ G) ≫ twoFiberProduct.fst.{u + 1, u} z _ =
      ofSheafMap (Scheme.fppfTopology.yoneda.map h) := by
    rw [← e]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
      whiskerLeftIso ψ (twoFiberProduct.mapRightCompFst.{u + 1, u} z σ _))
  have h₁ := fiberDimAt_eq_relDimAt hf' hψ e w
  have h₂ := fiberDimAt_eq_relDimAt (hf.baseChange g) (hψ.comp_of_isEquivalence G) hG w
  have h₃ := h₁.symm.trans h₂
  rw [relDimAt_fst hf, pointSetMap_pointSetOfHom, pointSetOfHom_eq_of_iso (whiskerRightIso
    (α_ _ _ _ ≪≫ whiskerLeftIso ψ (twoFiberProduct.mapRightCompSnd.{u + 1, u} z σ _)) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso ψ (α_ _ _ _ ≪≫
        whiskerLeftIso _ (twoFiberProduct.swapCompSnd.{u + 1, u} f g)) ≪≫
          (α_ _ _ _).symm)] at h₃
  rw [pointSetMap_pointSetOfHom]
  exact_mod_cast h₃

/-- An étale morphism has relative dimension zero. -/
theorem relDimAt_eq_zero_of_isEtaleSpace (hf : RepresentableProperty Spaces.IsEtaleSpace f)
    (p : X.pointSet) : relDimAt f p = 0 := by
  obtain ⟨T, y, W, h, ψ, w, hψ, e, rfl⟩ :=
    exists_isEtaleSpace_twoFiberProduct hf.isRepresentableBySpaces p
  have : Etale h := Spaces.IsEtaleSpace.yoneda_map_iff.1 (hf.prop_of_isEtaleSpace le_rfl hψ e)
  have h₁ := fiberDimAt_eq_relDimAt (hf.of_le fun _ _ _ h ↦ h.locallyOfFiniteTypeSpace) hψ e w
  rw [Scheme.Hom.fiberDimAt_eq_zero_of_locallyQuasiFinite] at h₁
  exact_mod_cast h₁.symm

/-- For `f : X ⟶ Y`, `g : Y ⟶ Z` and `T` over `Z`, the 2-fibre product of `Y ×_Z T ⟶ Y` and `f` is
`T ×_Z X`. -/
private noncomputable abbrev compPasting (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (ofScheme T).toSchPseudofunctor ⟶ Z) :
    twoFiberProduct.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} g z) f ⟶
      twoFiberProduct.{u + 1, u} z (f ≫ g) :=
  twoFiberProduct.swap.{u + 1, u} _ f ≫
    twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g z f ≫
      twoFiberProduct.swap.{u + 1, u} (f ≫ g) z

private noncomputable def compPastingCompFst (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (ofScheme T).toSchPseudofunctor ⟶ Z) :
    compPasting f g z ≫ twoFiberProduct.fst.{u + 1, u} z (f ≫ g) ≅
      twoFiberProduct.fst.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} g z) f ≫
        twoFiberProduct.snd.{u + 1, u} g z :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso _ (twoFiberProduct.swapCompFst.{u + 1, u} (f ≫ g) z) ≪≫
      twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g z f) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.swapCompSnd.{u + 1, u} _ f) _

private noncomputable def compPastingCompSnd (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (ofScheme T).toSchPseudofunctor ⟶ Z) :
    compPasting f g z ≫ twoFiberProduct.snd.{u + 1, u} z (f ≫ g) ≅
      twoFiberProduct.snd.{u + 1, u} (twoFiberProduct.fst.{u + 1, u} g z) f :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso _ (twoFiberProduct.swapCompSnd.{u + 1, u} (f ≫ g) z) ≪≫
      twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _) ≪≫
        twoFiberProduct.swapCompFst.{u + 1, u} _ f

/-- **Charts of a composite.** Let `T` be a scheme over `Z`, let `V` be an étale chart of `Y ×_Z T`
and `W` one of `V ×_Y X`. Then `W` is an étale chart of `T ×_Z X`, because `V ×_Y X` is étale over
`(Y ×_Z T) ×_Y X`. -/
private theorem exists_chart_comp {g : Y ⟶ Z} {V : Scheme.{u}}
    {z : (ofScheme T).toSchPseudofunctor ⟶ Z}
    {ψ : (ofScheme V).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} g z}
    (hψ : RepresentableProperty Spaces.IsEtaleSpace ψ) {h : V ⟶ T}
    (e : ψ ≫ twoFiberProduct.snd.{u + 1, u} g z = ofSheafMap (Scheme.fppfTopology.yoneda.map h))
    {ψ' : (ofScheme W).toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} (ψ ≫ twoFiberProduct.fst.{u + 1, u} g z) f}
    (hψ' : RepresentableProperty Spaces.IsEtaleSpace ψ') {h' : W ⟶ V}
    (e' : ψ' ≫ twoFiberProduct.fst.{u + 1, u} _ f =
      ofSheafMap (Scheme.fppfTopology.yoneda.map h')) :
    ∃ Ψ : (ofScheme W).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} z (f ≫ g),
      RepresentableProperty Spaces.IsEtaleSpace Ψ ∧
        Ψ ≫ twoFiberProduct.fst.{u + 1, u} z (f ≫ g) =
          ofSheafMap (Scheme.fppfTopology.yoneda.map (h' ≫ h)) ∧
        Nonempty (Ψ ≫ twoFiberProduct.snd.{u + 1, u} z (f ≫ g) ≅
          ψ' ≫ twoFiberProduct.snd.{u + 1, u} _ f) := by
  let q := twoFiberProduct.fst.{u + 1, u} g z
  let E := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} q f ψ
  let E' := E.equivalenceOfIsEquivalence
  have hE' := E'.isEquivalence_inv_app
  let D := ψ' ≫ E'.inv
  let κ : D ≫ E ≅ ψ' := α_ _ _ _ ≪≫ whiskerLeftIso ψ' E'.counit ≪≫ ρ_ ψ'
  let A := compPasting f g z
  refine ⟨(D ≫ twoFiberProduct.snd.{u + 1, u} ψ (twoFiberProduct.fst.{u + 1, u} q f)) ≫ A,
    ((hψ'.comp_of_isEquivalence E'.inv).comp (hψ.baseChange_snd _)).comp_of_isEquivalence A,
    ?_, ⟨?_⟩⟩
  · refine .trans ?_ (ofSheafMap_yoneda_map_comp h' h).symm
    refine Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ?_
    exact α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso D
      (whiskerLeftIso _ (compPastingCompFst f g z) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (twoFiberProduct.iso.{u + 1, u} ψ _).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerRightIso (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm _ ≪≫
            α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ _ ≪≫ (α_ _ _ _).symm ≪≫
              eqToIso (congrArg (· ≫ _) e') ≪≫ whiskerLeftIso _ (eqToIso e)
  · exact α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso D
      (whiskerLeftIso _ (compPastingCompSnd f g z) ≪≫
        (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} q f ψ).symm) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso κ _

/-- **Relative dimension of a composite.** Let `f : X ⟶ Y` be smooth and `g : Y ⟶ Z` locally of
finite type, both representable by algebraic spaces. Then the relative dimension of `f ≫ g` at `p`
is that of `f` at `p` plus that of `g` at the image of `p`. -/
theorem relDimAt_comp (hf : RepresentableProperty Spaces.SmoothSpace f) {g : Y ⟶ Z}
    (hg : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace g) (p : X.pointSet) :
    relDimAt (f ≫ g) p = relDimAt f p + relDimAt g (pointSetMap f p) := by
  have hf' : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f :=
    hf.of_le fun _ _ _ h ↦ h.locallyOfFiniteTypeSpace
  -- A chart `V` of `T ×_Z Y` at the image of `p`, and a chart `W` of `V ×_Y X` at `p`.
  obtain ⟨T, z, V, h, ψ, v, hψ, e, hv⟩ :=
    exists_isEtaleSpace_twoFiberProduct hg.isRepresentableBySpaces (pointSetMap f p)
  let ψ₁ := ψ ≫ twoFiberProduct.swap.{u + 1, u} z g
  have hψ₁ : RepresentableProperty Spaces.IsEtaleSpace ψ₁ := hψ.comp_of_isEquivalence _
  let q := twoFiberProduct.fst.{u + 1, u} g z
  let eq : ψ₁ ≫ q ≅ ψ ≫ twoFiberProduct.snd.{u + 1, u} z g :=
    α_ _ _ _ ≪≫ whiskerLeftIso ψ (twoFiberProduct.swapCompFst.{u + 1, u} z g)
  obtain ⟨r, hr₁, hr₂⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq (ψ₁ ≫ q) f
    (p := schemeEquivPointSet V v) (q := p)
    (by rw [pointSetMap_schemeEquivPointSet, pointSetOfHom_eq_of_iso eq, hv])
  obtain ⟨-, W, h', ψ', w, hψ', e', hw, -⟩ := exists_isRelDimAt hf.isRepresentableBySpaces r
  have : Smooth h' := Spaces.SmoothSpace.yoneda_map_iff.1 <|
    hf.prop_of_isEtaleSpace (fun _ _ _ h ↦ h.smoothSpace) hψ' e'
  have := locallyOfFiniteType_of_chart hg hψ e
  have hwv : h' w = v := apply_eq_of_pointSetOfHom_eq (by
    rw [← hr₁, ← hw, pointSetMap_pointSetOfHom]; exact congrArg (pointSetOfHom · w) e'.symm)
  -- `W` is also a chart of `T ×_Z X`.
  obtain ⟨Ψ, hΨ, hfst, ⟨eΨ⟩⟩ := exists_chart_comp hψ₁ (h := h) (by
    rw [← e]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
      whiskerLeftIso ψ (twoFiberProduct.swapCompSnd.{u + 1, u} z g))) hψ' e'
  have hsnd' : pointSetOfHom (ψ' ≫ twoFiberProduct.snd.{u + 1, u} (ψ₁ ≫ q) f) w = p := by
    rw [← hr₂, ← hw, pointSetMap_pointSetOfHom]
  have hsnd : pointSetOfHom (Ψ ≫ twoFiberProduct.snd.{u + 1, u} z (f ≫ g)) w = p := by
    rw [pointSetOfHom_eq_of_iso eΨ, hsnd']
  have h₁ := fiberDimAt_eq_relDimAt (hf'.comp hg) hΨ hfst w
  have h₂ := fiberDimAt_eq_relDimAt hf' hψ' e' w
  have h₃ := fiberDimAt_eq_relDimAt hg hψ e v
  rw [h'.fiberDimAt_comp_eq_add h, hwv, h₂, h₃, hsnd, hsnd', hv] at h₁
  exact_mod_cast h₁.symm

/-- Precomposing with an étale morphism, for instance an equivalence or an open immersion, preserves
relative dimension. -/
theorem relDimAt_comp_of_isEtaleSpace (hf : RepresentableProperty Spaces.IsEtaleSpace f) {g : Y ⟶ Z}
    (hg : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace g) (p : X.pointSet) :
    relDimAt (f ≫ g) p = relDimAt g (pointSetMap f p) := by
  rw [relDimAt_comp (hf.of_le fun _ _ _ h ↦ h.smoothSpace) hg,
    relDimAt_eq_zero_of_isEtaleSpace hf, zero_add]

/-- The relative dimension of a smooth morphism `f : X ⟶ Y` representable by algebraic spaces is
locally constant on `|X|`. -/
theorem isLocallyConstant_relDimAt (hf : RepresentableProperty Spaces.SmoothSpace f) :
    IsLocallyConstant (relDimAt f) := by
  have hf' : RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f :=
    hf.of_le fun _ _ _ h ↦ h.locallyOfFiniteTypeSpace
  refine fun s ↦ isOpen_pointSet_iff.2 fun U a ↦ ?_
  -- `U` maps to `U ×_Y X`; pull back an étale chart `W` of the latter to a chart `V` of `U`.
  let δ : (ofScheme U).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} (a ≫ f) f :=
    twoFiberProduct.lift.{u + 1, u} (a ≫ f) f (𝟙 _) a (λ_ _)
  obtain ⟨W, ψ, hψ, hψs⟩ := ((isRepresentableBySpaces_iff f).1 hf.isRepresentableBySpaces
    (a ≫ f)).exists_isEtaleSpace
  obtain ⟨h, e⟩ := exists_ofSheafMap_yoneda_map_eq (ψ ≫ twoFiberProduct.fst.{u + 1, u} (a ≫ f) f)
  have : Smooth h := Spaces.SmoothSpace.yoneda_map_iff.1 <|
    hf.prop_of_isEtaleSpace (fun _ _ _ h ↦ h.smoothSpace) hψ e
  obtain ⟨V, χ, hχ, hχs⟩ := ((isRepresentableBySpaces_iff ψ).1 hψ.isRepresentableBySpaces
    δ).exists_isEtaleSpace
  obtain ⟨c, hc⟩ := exists_ofSheafMap_yoneda_map_eq (χ ≫ twoFiberProduct.fst.{u + 1, u} δ ψ)
  obtain ⟨d, hd⟩ := exists_ofSheafMap_yoneda_map_eq (χ ≫ twoFiberProduct.snd.{u + 1, u} δ ψ)
  have : Etale c := Spaces.IsEtaleSpace.yoneda_map_iff.1 <|
    (representableProperty_ofSheafMap_yoneda_map_iff c).1 <| hc ▸ hχ.comp (hψ.baseChange δ)
  have hcs : Function.Surjective c := fun t ↦ by
    obtain ⟨w, hw⟩ := hψs (pointSetOfHom δ t)
    obtain ⟨r, hr, -⟩ := exists_pointSetMap_fst_eq_pointSetMap_snd_eq δ ψ
      (p := schemeEquivPointSet U t) (q := schemeEquivPointSet W w)
      (by rw [pointSetMap_schemeEquivPointSet, pointSetMap_schemeEquivPointSet, hw])
    obtain ⟨v, rfl⟩ := hχs r
    exact ⟨v, apply_eq_of_pointSetOfHom_eq (by
      rw [← hr, pointSetMap_pointSetOfHom]; exact congrArg (pointSetOfHom · v) hc.symm)⟩
  -- On `V` the relative dimension is the local fibre dimension of `h`.
  have key (v : V) : (relDimAt f (pointSetOfHom a (c v)) : WithBot ℕ∞) = h.fiberDimAt (d v) := by
    rw [fiberDimAt_eq_relDimAt hf' hψ e, ← pointSetOfHom_ofSheafMap_yoneda_map_comp,
      ← pointSetOfHom_ofSheafMap_yoneda_map_comp]
    refine congrArg (fun p ↦ (relDimAt f p : WithBot ℕ∞)) (congrFun (pointSetOfHom_eq_of_iso ?_) v)
    exact eqToIso (congrArg (· ≫ a) hc.symm) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso χ
      (whiskerLeftIso _ (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.iso.{u + 1, u} δ ψ) _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ eqToIso (congrArg (· ≫ _) hd)
  have hopen := (h.isLocallyConstant_fiberDimAt ((↑) '' s)).preimage d.continuous
  convert c.isOpenMap _ hopen using 1
  rw [← hcs.image_preimage (pointSetOfHom a ⁻¹' _)]
  congr 1
  ext v
  simp only [Set.mem_preimage, ← key v]
  exact ((Nat.cast_injective (R := WithBot ℕ∞)).mem_set_image).symm

end SchPseudofunctor

end TauCeti.AlgebraicGeometry
