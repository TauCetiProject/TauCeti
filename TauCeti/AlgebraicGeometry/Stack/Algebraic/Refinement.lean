/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf.SchemeMap
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat.Inverse

/-!
# Refinement and base change of smooth atlases

Two smooth atlases `U ⟶ X` and `V ⟶ X` of a stack have a common refinement: an atlas `W` of the
2-fibre product `U ×_X V` is smooth and surjective over both `U` and `V`. More generally, every
morphism from a scheme `U` to `X` factors through a given smooth atlas after passing to a smooth
surjective `W ⟶ U`. For a stack `Z` over a scheme `V` with a smooth atlas `U`, the scheme
`U ×_V V'` is a smooth atlas of `Z ×_V V'`.

## Main results

* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_refinement`: a morphism from a scheme to a stack
  factors through a smooth atlas, up to isomorphism, after precomposition with a smooth surjective
  morphism.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_common_refinement`: two smooth atlases have a common
  refinement.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_baseChange`: base change of an atlas of a stack over
  a scheme.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_smoothAtlas_twoFiberProduct`: a morphism `X ⟶ Y` of
  stacks is presented by a morphism of schemes `U ⟶ V`, for an atlas `V` of `Y` and an atlas `U` of
  `X ×_Y V`.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack
open StackInGroupoids (ofScheme ofSchemeMap exists_ofSheafMap_yoneda_map_eq
  smoothAtlas_ofSheafMap_yoneda_map_iff smoothAtlas_id
  exists_isEquivalence_twoFiberProduct_ofSchemeMap
  representableProperty_ofSheafMap_iff_of_isAlgebraicSpace)
open CategoryTheory.Pseudofunctor.StrongTrans (eq_of_iso_of_isDiscrete invCompCompIso)

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U V V' : Scheme.{u}}

/-- **Refinements.** Let `b : V ⟶ X` be a smooth atlas and `a : U ⟶ X` a morphism from a scheme.
There are a scheme `W`, a smooth surjective morphism `W ⟶ U` and a morphism `W ⟶ V` whose
composites to `X` are isomorphic. If `a` is representable by algebraic spaces and smooth, or
surjective, then `W ⟶ V` is smooth, or surjective, too. -/
theorem SmoothAtlas.exists_refinement {b : (ofScheme V).toSchPseudofunctor ⟶ X}
    (hb : SmoothAtlas b) (a : (ofScheme U).toSchPseudofunctor ⟶ X) :
    ∃ (W : Scheme.{u}) (s : W ⟶ U) (t : W ⟶ V), (Smooth s ∧ Surjective s) ∧
      (RepresentableProperty Spaces.SmoothSpace a → Smooth t) ∧
        (RepresentableProperty Spaces.SurjectiveOnPoints a → Surjective t) ∧
          Nonempty (ofSchemeMap s ≫ a ≅ ofSchemeMap t ≫ b) := by
  have hb' := smoothAtlas_iff_representableProperty.1 hb
  -- `W` is an atlas of the 2-fibre product of `U` and `V` over `X`.
  obtain ⟨W, d, hd⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hb'.baseChange a).isRepresentableBySpaces ⟨U, _, smoothAtlas_id U⟩
  obtain ⟨s, hs⟩ := exists_ofSheafMap_yoneda_map_eq (d ≫ twoFiberProduct.fst.{u + 1, u} a b)
  obtain ⟨t, ht⟩ := exists_ofSheafMap_yoneda_map_eq (d ≫ twoFiberProduct.snd.{u + 1, u} a b)
  refine ⟨W, s, t,
    (smoothAtlas_ofSheafMap_yoneda_map_iff s).1 (hs ▸ hd.comp (hb'.baseChange a)),
    fun ha ↦ Spaces.SmoothSpace.yoneda_map_iff.1
      ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj W) (.yoneda_obj V)
        _).1 (ht ▸ hd.smoothSpace.comp (ha.baseChange_snd b))),
    fun ha ↦ Spaces.SurjectiveOnPoints.yoneda_map_iff.1
      ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj W) (.yoneda_obj V)
        _).1 (ht ▸ hd.surjective.comp (ha.baseChange_snd b))), ⟨?_⟩⟩
  exact eqToIso (by rw [hs]) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso d (twoFiberProduct.iso.{u + 1, u} a b) ≪≫ (α_ _ _ _).symm ≪≫
      eqToIso (by rw [ht])

/-- **Common refinements.** Two smooth atlases `a : U ⟶ X` and `b : V ⟶ X` have a common
refinement: a scheme `W` with smooth surjective morphisms to `U` and to `V` whose composites to `X`
are isomorphic. -/
theorem SmoothAtlas.exists_common_refinement {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    {b : (ofScheme V).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) (hb : SmoothAtlas b) :
    ∃ (W : Scheme.{u}) (s : W ⟶ U) (t : W ⟶ V), (Smooth s ∧ Surjective s) ∧
      (Smooth t ∧ Surjective t) ∧ Nonempty (ofSchemeMap s ≫ a ≅ ofSchemeMap t ≫ b) :=
  let ⟨W, s, t, hs, ht, ht', e⟩ := hb.exists_refinement a
  ⟨W, s, t, hs, ⟨ht ha.smoothSpace, ht' ha.surjective⟩, e⟩

/-- **Base change of an atlas over a scheme.** Let `q : Z ⟶ h_V` be a morphism to a scheme,
`u : U ⟶ Z` a smooth atlas, and `g : U ⟶ V` the composite. For `t : V' ⟶ V`, the scheme `U ×_V V'`
is a smooth atlas of `Z ×_V V'`, compatibly with the projections to `V'`. -/
theorem SmoothAtlas.exists_baseChange {q : Z ⟶ (ofScheme V).toSchPseudofunctor}
    {u : (ofScheme U).toSchPseudofunctor ⟶ Z} {g : U ⟶ V} (hu : SmoothAtlas u)
    (hg : u ≫ q = ofSchemeMap g) (t : V' ⟶ V) :
    ∃ u' : (ofScheme (pullback g t)).toSchPseudofunctor ⟶
        twoFiberProduct.{u + 1, u} q (ofSchemeMap t),
      SmoothAtlas u' ∧ u' ≫ twoFiberProduct.snd.{u + 1, u} q (ofSchemeMap t) =
        ofSchemeMap (pullback.snd g t) := by
  -- `U ×_V V'` presents the 2-fibre product of `u ≫ q` and `t`, which by the pasting law is the
  -- base change of `u` to `Z ×_V V'`.
  have hl : ∃ l : (ofScheme (pullback g t)).toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} (u ≫ q) (ofSchemeMap t),
      (∀ S, (l.app S).toFunctor.IsEquivalence) ∧
        l ≫ twoFiberProduct.snd.{u + 1, u} (u ≫ q) (ofSchemeMap t) =
          ofSchemeMap (pullback.snd g t) := by
    rw [hg]
    obtain ⟨l, hl, -, hl'⟩ :=
      exists_isEquivalence_twoFiberProduct_ofSchemeMap (.of_hasPullback g t)
    exact ⟨l, hl, hl'⟩
  obtain ⟨l, _, hl⟩ := hl
  let π := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} q (ofSchemeMap t) u
  let E := π.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  let κ := l ≫ E.inv
  have hκ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (κ.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_comp_app l E.inv S
  refine ⟨κ ≫ twoFiberProduct.snd.{u + 1, u} u (twoFiberProduct.fst.{u + 1, u} q (ofSchemeMap t)),
    smoothAtlas_iff_representableProperty.2 ((representableProperty_iff_of_sourceEquiv κ
      (Iso.refl _)).2 ((smoothAtlas_iff_representableProperty.1 hu).baseChange_snd _)), ?_⟩
  rw [← hl]
  exact eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
    whiskerLeftIso κ
      (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} q (ofSchemeMap t) u).symm ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso l (invCompCompIso π _))

/-- **Presentation of a morphism by schemes.** Let `f : X ⟶ Y` be a morphism from a stack with a
smooth atlas, and `v : V ⟶ Y` a smooth atlas. Then `X ×_Y V` has a smooth atlas `U`, and the
composite `U ⟶ X ×_Y V ⟶ V` is induced by a morphism of schemes. -/
theorem SmoothAtlas.exists_smoothAtlas_twoFiberProduct
    {v : (ofScheme V).toSchPseudofunctor ⟶ Y} (hv : SmoothAtlas v) (f : X ⟶ Y)
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a) :
    ∃ (U : Scheme.{u}) (u : (ofScheme U).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} f v)
      (g : U ⟶ V), SmoothAtlas u ∧ u ≫ twoFiberProduct.snd.{u + 1, u} f v = ofSchemeMap g := by
  obtain ⟨U, u, hu⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hv.smooth.isRepresentableBySpaces.baseChange f) hX
  obtain ⟨g, hg⟩ := exists_ofSheafMap_yoneda_map_eq (u ≫ twoFiberProduct.snd.{u + 1, u} f v)
  exact ⟨U, u, g, hu, hg⟩

end TauCeti.AlgebraicGeometry
