/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Restrict
public import TauCeti.Geometry.RingedSpace.OpenImmersion

import TauCeti.Topology.Category.TopCat.Opens

/-!
# Open immersions of pre-adic spaces

A morphism `f : X ⟶ Y` of pre-adic spaces is an *open immersion* when its underlying morphism of
presheafed spaces of complete separated topological rings is one: its continuous map is an open
embedding and, over every open of the image, the comparison map of structure presheaves is an
isomorphism. Since `f` is a morphism of `𝒱^pre`, its stalk maps are then isomorphisms compatible
with the stalk valuations, so `f` identifies `X` with the restriction of `Y` to the open image
`f(X)` as an object of `𝒱^pre` (`isoRestrict`): open immersions are the morphisms inducing an
isomorphism onto an open subspace.

The canonical morphism from a restriction is an open immersion, open immersions compose, and
isomorphisms are open immersions. An open immersion `f : X ⟶ Z` has the universal property of
the open subspace it defines: every morphism `g : Y ⟶ Z` whose image lies in the image of `f`
factors uniquely through `f` (`lift`), so two open immersions with the same image have
isomorphic sources (`isoOfRangeEq`). The lifts are those of the underlying presheafed spaces,
promoted to `𝒱^pre` by `TauCeti.PreAdicSpace.Hom.ofFac`.

Pullbacks of open immersions exist in `𝒱^pre`. The pullback of an open immersion `f : X ⟶ Z`
along any `g : Y ⟶ Z` is the restriction of `Y` to the open preimage `g⁻¹(f(X))`
(`pullbackConeOfLeft`): a cone over `cospan f g` factors through it by the universal property of
the open immersion `Y.restrict _ ⟶ Y`, whose image is that preimage. So open immersions are stable
under base change, and the forgetful functor to presheafed spaces preserves these pullbacks, the
image of `pullbackConeOfLeft` being Mathlib's pullback cone of presheafed spaces
(`PresheafedSpace.IsOpenImmersion.pullbackConeOfLeft`). These are the pullbacks required by
`CategoryTheory.GlueData`, whose gluing maps are open immersions with pullbacks along one another,
and the preservation statement is what carries a family of glue data in `𝒱^pre` to glue data of
presheafed spaces (`CategoryTheory.GlueData.mapGlueData`).

## Main definitions

* `TauCeti.PreAdicSpace.IsOpenImmersion`: open immersions of pre-adic spaces.
* `TauCeti.PreAdicSpace.IsOpenImmersion.lift`: the factorisation of a morphism with image inside
  the image of an open immersion.
* `TauCeti.PreAdicSpace.IsOpenImmersion.isoOfRangeEq`: two open immersions with the same image
  have isomorphic sources.
* `TauCeti.PreAdicSpace.IsOpenImmersion.isoRestrict`: an open immersion identifies its source
  with the restriction of its target to its image.
* `TauCeti.PreAdicSpace.IsOpenImmersion.isoRestrictOfRangeEq`: an open immersion with image
  equal to an open `O` identifies its source with the restriction to `O`.
* `TauCeti.PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft`: the pullback of an open immersion
  along a morphism, with `pullbackConeOfLeftIsLimit` proving that it is a pullback.
* `TauCeti.PreAdicSpace.Hom.restrictPreimage`, `TauCeti.PreAdicSpace.Hom.liftRestrict`,
  `TauCeti.PreAdicSpace.Hom.liftToRestrict`: a morphism restricted over an open of its target,
  lifted from an open mapped into it, or lifted into an open containing its image.
* `TauCeti.PreAdicSpace.restrictRestrictIso`: restricting a restriction is restricting to the
  image.
* `TauCeti.PreAdicSpace.pullbackOfRestrictIso`: the pullback of two open restrictions is the
  restriction to their intersection.

## Main results

* `TauCeti.PreAdicSpace.IsOpenImmersion.hasPullback_of_left`: pullbacks of open immersions exist.
* `TauCeti.PreAdicSpace.IsOpenImmersion.pullback_snd_of_left`: open immersions are stable under
  base change.
* `TauCeti.PreAdicSpace.IsOpenImmersion.range_pullback_snd_of_left`: the base change of an open
  immersion `f` along `g` has image `g⁻¹(f(X))`.
* `TauCeti.PreAdicSpace.IsOpenImmersion.forgetToPresheafedSpace_preservesPullback_of_left`: the
  forgetful functor to presheafed spaces preserves pullbacks of open immersions.
* `TauCeti.PreAdicSpace.IsOpenImmersion.isPullback`: a commutative square with an open immersion
  opposite a monomorphism is a pullback once the preimage of the image of the monomorphism lies in
  the image of the open immersion.
* `TauCeti.PreAdicSpace.Hom.isPullback_restrictPreimage`: for any `f : X ⟶ Y` and open `V ⊆ Y`,
  the open subspace `f⁻¹(V)` is the pullback of `V ⟶ Y` along `f`.
* `TauCeti.PreAdicSpace.Hom.prop_restrictPreimage_iff_of_isOpenImmersion`: a morphism that
  becomes the restriction of `f` over `V` after composing with open immersions onto `V` and onto
  `f⁻¹(V)` has the same isomorphism-invariant properties as that restriction.
* `TauCeti.PreAdicSpace.Hom.prop_restrictPreimage_restrictPreimage_iff`: restricting over an open
  and then over an open of it is restricting over the image of the second open.
* `TauCeti.PreAdicSpace.Hom.prop_restrictPreimage_of_forall_exists_le`: a property that descends
  along open covers of the target holds over an open once it holds over a neighbourhood inside it
  of each of its points.
* `TauCeti.PreAdicSpace.mem_propOpens_restrict_iff`: for an isomorphism-closed object property
  `P`, an open of `X|_U` has `P` on its restriction exactly when its image in `X` does.
* `TauCeti.PreAdicSpace.map_base_mem_propOpens_iff`: pulling back an open contained in the
  image of an open immersion preserves and reflects membership in `propOpens P`.
* `TauCeti.PreAdicSpace.isBasis_propOpens`: the opens with an isomorphism-closed property `P` of a
  space covered by them form a basis, if every object with `P` has a basis of such opens.

The design follows `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion`, including its
construction of pullbacks along open immersions. The pullback criterion `IsOpenImmersion.isPullback`
and the restrictions `Hom.restrictPreimage` follow the scheme-level
`AlgebraicGeometry.IsOpenImmersion.isPullback`, `AlgebraicGeometry.isPullback_morphismRestrict`,
`AlgebraicGeometry.morphismRestrict_id` and `AlgebraicGeometry.morphismRestrict_comp`.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §8.2.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace TauCeti

universe u

namespace PreAdicSpace

variable {X Y Z : PreAdicSpace.{u}}

/-- A morphism of pre-adic spaces is an open immersion when its underlying morphism of presheafed
spaces of complete separated topological rings is an open immersion: an open embedding of the
underlying spaces along which the structure presheaf of the target restricts to that of the
source. -/
abbrev IsOpenImmersion (f : X ⟶ Y) : Prop :=
  PresheafedSpace.IsOpenImmersion (X := X.toPresheafedSpace) (Y := Y.toPresheafedSpace) f.toHom

/-- The underlying continuous map of an open immersion is an open embedding. -/
theorem Hom.isOpenEmbedding (f : X ⟶ Y) [H : IsOpenImmersion f] : IsOpenEmbedding f.base :=
  H.base_open

namespace IsOpenImmersion

/-- The canonical morphism from a restriction is an open immersion. -/
instance ofRestrict {U : TopCat.{u}} (X : PreAdicSpace.{u}) {f : U ⟶ X.toTopCat}
    (h : IsOpenEmbedding f) : IsOpenImmersion (X.ofRestrict h) :=
  inferInstanceAs (PresheafedSpace.IsOpenImmersion (X.toPresheafedSpace.ofRestrict h))

/-- The composite of two open immersions is an open immersion. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] :
    IsOpenImmersion (f ≫ g) :=
  inferInstanceAs (PresheafedSpace.IsOpenImmersion
    (f.toHom ≫ g.toHom : X.toPresheafedSpace ⟶ Z.toPresheafedSpace))

/-- An isomorphism of pre-adic spaces is an open immersion. -/
instance (priority := 100) of_isIso (f : X ⟶ Y) [IsIso f] : IsOpenImmersion f :=
  inferInstanceAs (PresheafedSpace.IsOpenImmersion
    (X := X.toPresheafedSpace) (Y := Y.toPresheafedSpace) f.toHom)

/-- An open immersion is a monomorphism, as its underlying morphism of presheafed spaces is. -/
instance mono (f : X ⟶ Y) [IsOpenImmersion f] : Mono f :=
  forgetToPresheafedSpace.mono_of_mono_map (PresheafedSpace.IsOpenImmersion.mono f.toHom)

/-- Forgetting the topology on sections, the underlying morphism of presheafed spaces of rings of
an open immersion is an open immersion. -/
instance toRingPresheafedSpaceHom_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    PresheafedSpace.IsOpenImmersion (toRingPresheafedSpaceHom f.toHom) :=
  PresheafedSpace.IsOpenImmersion.mapPresheaf_map _ f.toHom

/-- The stalk maps of an open immersion are isomorphisms. -/
instance isIso_stalkMap (f : X ⟶ Y) [IsOpenImmersion f] (x : X) : IsIso (f.stalkMap x) :=
  Hom.stalkMap_def f x ▸
    PresheafedSpace.IsOpenImmersion.stalk_iso (toRingPresheafedSpaceHom f.toHom) x

section Lift

variable (f : X ⟶ Z) [IsOpenImmersion f] (g : Y ⟶ Z)

/-- For an open immersion `f : X ⟶ Z` and a morphism `g : Y ⟶ Z` whose image is contained in the
image of `f`, the morphism `Y ⟶ X` through which `g` factors. It is the lift of the underlying
morphisms of presheafed spaces, and is unique (`lift_uniq`). -/
noncomputable def lift (H : Set.range g.base ⊆ Set.range f.base) : Y ⟶ X :=
  Hom.ofFac g f (PresheafedSpace.IsOpenImmersion.lift f.toHom g.toHom H)
    (PresheafedSpace.IsOpenImmersion.lift_fac f.toHom g.toHom H)

@[simp]
theorem lift_toHom (H : Set.range g.base ⊆ Set.range f.base) :
    (lift f g H).toHom = PresheafedSpace.IsOpenImmersion.lift f.toHom g.toHom H :=
  Hom.ofFac_toHom _ _ _ _

@[reassoc (attr := simp)]
theorem lift_fac (H : Set.range g.base ⊆ Set.range f.base) : lift f g H ≫ f = g := by
  apply Hom.ext'
  rw [comp_toHom, lift_toHom]
  exact PresheafedSpace.IsOpenImmersion.lift_fac f.toHom g.toHom H

theorem lift_uniq (H : Set.range g.base ⊆ Set.range f.base) (l : Y ⟶ X) (hl : l ≫ f = g) :
    l = lift f g H := by
  rw [← cancel_mono f, hl, lift_fac]

end Lift

/-- A morphism `f` that is surjective on points is an isomorphism if `f ≫ g` is an open immersion
for some monomorphism `g`. -/
theorem isIso_of_surjective_of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] [IsOpenImmersion (f ≫ g)]
    (hf : Function.Surjective f.base) : IsIso f := by
  have e : Set.range g.base ⊆ Set.range (f ≫ g).base := by
    rw [show ⇑(f ≫ g).base = g.base ∘ f.base from funext (comp_base_apply f g), hf.range_comp]
  exact ⟨lift (f ≫ g) g e, by rw [← cancel_mono (f ≫ g)]; simp, by rw [← cancel_mono g]; simp⟩

section IsoOfRangeEq

variable (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
  (e : Set.range f.base = Set.range g.base)

/-- Two open immersions into `Z` with the same image have isomorphic sources. The isomorphism is
the unique morphism compatible with the two immersions (`isoOfRangeEq_hom_comp`). -/
noncomputable def isoOfRangeEq : X ≅ Y where
  hom := lift g f e.le
  inv := lift f g e.ge
  hom_inv_id := by rw [← cancel_mono f]; simp
  inv_hom_id := by rw [← cancel_mono g]; simp

@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_comp : (isoOfRangeEq f g e).hom ≫ g = f :=
  lift_fac g f e.le

@[reassoc (attr := simp)]
theorem isoOfRangeEq_inv_comp : (isoOfRangeEq f g e).inv ≫ f = g :=
  lift_fac f g e.ge

end IsoOfRangeEq

/-- Restricting the source of an open immersion to an open `U` has the same image as the
inclusion of the image of `U` in the target. -/
theorem range_ofRestrict_comp_base (g : X ⟶ Y) [IsOpenImmersion g] (U : Opens X) :
    Set.range (X.ofRestrict U.isOpenEmbedding ≫ g).base =
      Set.range (Y.ofRestrict
        (g.isOpenEmbedding.isOpenMap.functor.obj U).isOpenEmbedding).base := by
  -- Compare subtype witnesses directly: rewriting the bases under `Set.range` would require
  -- identifying the carrier of a restriction with its defining open at default transparency.
  ext y
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨g.base x, x, hx, rfl⟩, rfl⟩
  · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

section IsoRestrict

variable (f : X ⟶ Y) [IsOpenImmersion f]

/-- An open immersion `f : X ⟶ Y` identifies `X` with the restriction of `Y` to the open image
of `f`: open immersions are the morphisms of `𝒱^pre` inducing an isomorphism onto an open
subspace. -/
noncomputable def isoRestrict : X ≅ Y.restrict f.isOpenEmbedding :=
  isoOfRangeEq f (Y.ofRestrict f.isOpenEmbedding) rfl

@[reassoc (attr := simp)]
theorem isoRestrict_hom_ofRestrict :
    (isoRestrict f).hom ≫ Y.ofRestrict f.isOpenEmbedding = f :=
  isoOfRangeEq_hom_comp _ _ _

@[reassoc (attr := simp)]
theorem isoRestrict_inv_comp : (isoRestrict f).inv ≫ f = Y.ofRestrict f.isOpenEmbedding :=
  isoOfRangeEq_inv_comp _ _ _

end IsoRestrict

section IsoRestrictOfRangeEq

variable {W Z : PreAdicSpace.{u}} (m : W ⟶ Z) [IsOpenImmersion m] {O : Opens Z}
  (hm : Set.range m.base = (O : Set Z))

/-- An open immersion `m : W ⟶ Z` whose image equals an open `O` of `Z` identifies `W` with the
restriction `Z|_O`. -/
noncomputable def isoRestrictOfRangeEq : W ≅ Z.restrict O.isOpenEmbedding :=
  isoOfRangeEq m (Z.ofRestrict O.isOpenEmbedding)
    (hm.trans (Opens.set_range_inclusion' O).symm)

/-- The forward isomorphism of `isoRestrictOfRangeEq` commutes with the inclusion of `O`. -/
@[reassoc (attr := simp)]
theorem isoRestrictOfRangeEq_hom_ofRestrict :
    (isoRestrictOfRangeEq m hm).hom ≫ Z.ofRestrict O.isOpenEmbedding = m :=
  isoOfRangeEq_hom_comp _ _ _

/-- The inverse isomorphism of `isoRestrictOfRangeEq` commutes with `m`. -/
@[reassoc (attr := simp)]
theorem isoRestrictOfRangeEq_inv_comp :
    (isoRestrictOfRangeEq m hm).inv ≫ m = Z.ofRestrict O.isOpenEmbedding :=
  isoOfRangeEq_inv_comp _ _ _

end IsoRestrictOfRangeEq

section Pullback

open Limits

variable (f : X ⟶ Z) [H : IsOpenImmersion f] (g : Y ⟶ Z)

-- The cone is exposed, as `ofRestrict` is: its point must unfold to the restriction of `Y`, so
-- that its second leg is the canonical morphism `Y.ofRestrict _` (`pullbackConeOfLeft_snd`).
@[expose] public section PullbackConeOfLeftDef

/-- The pullback cone of an open immersion `f : X ⟶ Z` along a morphism `g : Y ⟶ Z`: its point is
the restriction of `Y` to the open preimage `g⁻¹(f(X))`, its second leg is the canonical open
immersion of that restriction into `Y`, and its first leg is the factorisation through `f` of the
restriction of `g`. -/
noncomputable def pullbackConeOfLeft : PullbackCone f g :=
  PullbackCone.mk
    (lift f (Y.ofRestrict (TopCat.snd_isOpenEmbedding_of_left H.base_open g.base) ≫ g)
      (by
        rintro _ ⟨p, rfl⟩
        exact ⟨pullback.fst f.base g.base p, CategoryTheory.congr_fun pullback.condition p⟩))
    (Y.ofRestrict (TopCat.snd_isOpenEmbedding_of_left H.base_open g.base))
    (lift_fac _ _ _)

end PullbackConeOfLeftDef

/-- The second leg of `pullbackConeOfLeft` is the canonical open immersion of the restriction of
`Y` to `g⁻¹(f(X))`. -/
@[simp]
theorem pullbackConeOfLeft_snd :
    (pullbackConeOfLeft f g).snd =
      Y.ofRestrict (TopCat.snd_isOpenEmbedding_of_left H.base_open g.base) :=
  rfl

/-- The second leg of `pullbackConeOfLeft` is an open immersion. -/
instance : IsOpenImmersion (pullbackConeOfLeft f g).snd :=
  pullbackConeOfLeft_snd f g ▸ ofRestrict Y _

/-- `pullbackConeOfLeft` is a limit cone: a cone over `cospan f g` factors uniquely through the
open immersion `(pullbackConeOfLeft f g).snd`, whose image is `g⁻¹(f(X))`. -/
noncomputable def pullbackConeOfLeftIsLimit : IsLimit (pullbackConeOfLeft f g) :=
  PullbackCone.isLimitAux' _ fun s =>
    have hs : Set.range s.snd.base ⊆ Set.range (pullbackConeOfLeft f g).snd.base := by
      rintro _ ⟨z, rfl⟩
      exact (TopCat.pullback_snd_range f.base g.base).ge
        ⟨s.fst.base z, congrArg (fun φ : s.pt ⟶ Z => φ.base z) s.condition⟩
    ⟨lift _ s.snd hs,
      by rw [← cancel_mono f, Category.assoc, PullbackCone.condition, lift_fac_assoc,
        s.condition],
      lift_fac _ _ _, fun {m} _ hm => lift_uniq _ _ _ m hm⟩

/-- The first leg of `pullbackConeOfLeft` is the factorisation through `f` of the restriction of
`g` to `g⁻¹(f(X))`. -/
@[simp]
theorem pullbackConeOfLeft_fst :
    (pullbackConeOfLeft f g).fst =
      lift f (Y.ofRestrict (TopCat.snd_isOpenEmbedding_of_left H.base_open g.base) ≫ g)
        (by
          rintro _ ⟨p, rfl⟩
          exact ⟨pullback.fst f.base g.base p, CategoryTheory.congr_fun pullback.condition p⟩) :=
  rfl

/-- The first leg of `pullbackConeOfLeft` is the first leg of Mathlib's pullback cone of presheafed
spaces, both factoring the restriction of `g` through the monomorphism `f`. -/
theorem pullbackConeOfLeft_fst_toHom :
    (pullbackConeOfLeft f g).fst.toHom =
      PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftFst f.toHom g.toHom :=
  -- The ascription below types `(pullbackConeOfLeft f g).fst.toHom` with source Mathlib's
  -- `Y.toPresheafedSpace.restrict _`, the source of `pullbackConeOfLeftFst`: the cone point
  -- `Y.restrict _` has this underlying presheafed space by definition
  -- (`PreAdicSpace.restrict_toPresheafedSpace`, proved by `rfl`).
  have h : ((pullbackConeOfLeft f g).fst.toHom ≫ f.toHom :
      (pullbackConeOfLeft f g).pt.toPresheafedSpace ⟶ Z.toPresheafedSpace) =
        PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftFst f.toHom g.toHom ≫ f.toHom :=
    (congrArg Hom.toHom (pullbackConeOfLeft f g).condition).trans
      (PresheafedSpace.IsOpenImmersion.pullback_cone_of_left_condition f.toHom g.toHom).symm
  (cancel_mono _).1 h

/-- Pre-adic spaces have pullbacks of open immersions. -/
instance hasPullback_of_left : HasPullback f g :=
  ⟨⟨⟨_, pullbackConeOfLeftIsLimit f g⟩⟩⟩

/-- Pre-adic spaces have pullbacks of open immersions. -/
instance hasPullback_of_right : HasPullback g f :=
  hasPullback_symmetry f g

/-- Open immersions of pre-adic spaces are stable under base change. -/
instance pullback_snd_of_left : IsOpenImmersion (pullback.snd f g) := by
  rw [← (IsPullback.of_isLimit (pullbackConeOfLeftIsLimit f g)).isoPullback_inv_snd]
  infer_instance

/-- Open immersions of pre-adic spaces are stable under base change. -/
instance pullback_fst_of_right : IsOpenImmersion (pullback.fst g f) := by
  rw [← pullbackSymmetry_hom_comp_snd]
  infer_instance

/-- The image of the base change of an open immersion `f` along `g` is the preimage under `g` of
the image of `f`. -/
theorem range_pullback_snd_of_left :
    Set.range (pullback.snd f g).base = g.base ⁻¹' Set.range f.base := by
  rw [← (IsPullback.of_isLimit (pullbackConeOfLeftIsLimit f g)).isoPullback_inv_snd, comp_base,
    TopCat.coe_comp, Function.Surjective.range_comp ?_, pullbackConeOfLeft_snd, ofRestrict_base]
  · exact TopCat.pullback_snd_range f.base g.base
  · exact (TopCat.homeoOfIso (forgetToTop.mapIso _).symm).surjective

/-- The image of the base change of an open immersion `f` along `g` is the preimage under `g` of
the image of `f`. -/
theorem range_pullback_fst_of_right :
    Set.range (pullback.fst g f).base = g.base ⁻¹' Set.range f.base := by
  rw [← pullbackSymmetry_hom_comp_snd, comp_base, TopCat.coe_comp,
    Function.Surjective.range_comp ?_, range_pullback_snd_of_left]
  exact (TopCat.homeoOfIso (forgetToTop.mapIso (pullbackSymmetry g f))).surjective

/-- The image in `Z` of the pullback of an open immersion `f` along `g` is the intersection of the
images of `f` and `g`. -/
theorem range_pullback_to_base_of_left :
    Set.range (pullback.fst f g ≫ f).base = Set.range f.base ∩ Set.range g.base := by
  rw [pullback.condition, comp_base, TopCat.coe_comp, Set.range_comp, range_pullback_snd_of_left,
    Set.image_preimage_eq_inter_range]

/-- The map from the pullback of two open immersions to their common target is an open
immersion. -/
instance pullback_to_base_isOpenImmersion [IsOpenImmersion g] :
    IsOpenImmersion (limit.π (cospan f g) WalkingCospan.one) := by
  rw [← limit.w (cospan f g) WalkingCospan.Hom.inl, cospan_map_inl]
  infer_instance

/-- The forgetful functor to presheafed spaces preserves pullbacks of open immersions: the image
of `pullbackConeOfLeft` is Mathlib's pullback cone of presheafed spaces. -/
instance forgetToPresheafedSpace_preservesPullback_of_left :
    PreservesLimit (cospan f g) forgetToPresheafedSpace :=
  -- The point of the image cone is `(Y.restrict _).toPresheafedSpace`, which is by definition
  -- Mathlib's `Y.toPresheafedSpace.restrict _` (`PreAdicSpace.restrict_toPresheafedSpace`, proved
  -- by `rfl`), so the points are identified by `Iso.refl`. The legs of the image cone are
  -- `forgetToPresheafedSpace.map` of the legs of `pullbackConeOfLeft`, which are by definition
  -- their underlying morphisms `Hom.toHom`; the first is `pullbackConeOfLeftFst` by
  -- `pullbackConeOfLeft_fst_toHom` and the second is `Y.toPresheafedSpace.ofRestrict _` by
  -- `PreAdicSpace.ofRestrict_toHom`.
  preservesLimit_of_preserves_limit_cone (pullbackConeOfLeftIsLimit f g) <|
    (isLimitMapConePullbackConeEquiv _ _).symm.toFun
      ((PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit f.toHom g.toHom).ofIsoLimit
        (PullbackCone.ext (s := PresheafedSpace.IsOpenImmersion.pullbackConeOfLeft f.toHom g.toHom)
          (Iso.refl _) ((pullbackConeOfLeft_fst_toHom f g).symm.trans
            (Category.id_comp (forgetToPresheafedSpace.map (pullbackConeOfLeft f g).fst)).symm)
          (Category.id_comp (forgetToPresheafedSpace.map (pullbackConeOfLeft f g).snd)).symm))

/-- The forgetful functor to presheafed spaces preserves pullbacks of open immersions. -/
instance forgetToPresheafedSpace_preservesPullback_of_right :
    PreservesLimit (cospan g f) forgetToPresheafedSpace :=
  preservesPullback_symmetry _ _ _

end Pullback

section IsPullback

open Limits

/-- **Pullback criterion along an open immersion.** A commutative square whose left side `iU` is
an open immersion and whose right side `iV` is a monomorphism is a pullback square as soon as
every point of `X` mapped by `g` into the image of `iV` lies in the image of `iU`. This is the
analogue of `AlgebraicGeometry.IsOpenImmersion.isPullback` for schemes, with `iV` only a
monomorphism and the preimage of its image only contained in the image of `iU`. -/
theorem isPullback {U V X Y : PreAdicSpace.{u}} (f : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y)
    (g : X ⟶ Y) [IsOpenImmersion iU] [Mono iV] (w : f ≫ iV = iU ≫ g)
    (hrange : g.base ⁻¹' Set.range iV.base ⊆ Set.range iU.base) : IsPullback f iU iV g := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) ?_
  refine PullbackCone.isLimitAux' _ fun s ↦ ?_
  have hs : Set.range s.snd.base ⊆ Set.range iU.base := by
    rintro _ ⟨t, rfl⟩
    exact hrange ⟨s.fst.base t, congrArg (fun φ : s.pt ⟶ Y ↦ φ.base t) s.condition⟩
  refine ⟨lift iU s.snd hs, ?_, lift_fac _ _ _, fun {m} _ hm ↦ lift_uniq _ _ _ m hm⟩
  rw [← cancel_mono iV, PullbackCone.mk_fst, Category.assoc, w, lift_fac_assoc, s.condition]

/-- The factorization of an open immersion through another open immersion is an open
immersion. -/
instance isOpenImmersion_lift (f : X ⟶ Z) [IsOpenImmersion f] (g : Y ⟶ Z) [IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) : IsOpenImmersion (lift f g H) := by
  have h : IsPullback (lift f g H) (𝟙 Y) f g :=
    isPullback _ _ _ _ (by simp) (by simp)
  rw [← h.isoPullback_hom_fst]
  infer_instance

end IsPullback

end IsOpenImmersion

section Restrict

variable {U : TopCat.{u}} (X : PreAdicSpace.{u}) {f : U ⟶ X.toTopCat} (h : IsOpenEmbedding f)

/-- Restricting a restriction is restricting to the image: `X` restricted to `U` and then to an
open `V` of `U` is isomorphic in `𝒱^pre` to `X` restricted to the image of `V` in `X`, both being
open subspaces of `X` with the same image. The isomorphism is compatible with the canonical
morphisms to `X` (`restrictRestrictIso_hom_ofRestrict`). -/
noncomputable def restrictRestrictIso (V : Opens (X.restrict h)) :
    (X.restrict h).restrict V.isOpenEmbedding ≅
      X.restrict (h.isOpenMap.functor.obj V).isOpenEmbedding :=
  IsOpenImmersion.isoOfRangeEq ((X.restrict h).ofRestrict V.isOpenEmbedding ≫ X.ofRestrict h)
    (X.ofRestrict (h.isOpenMap.functor.obj V).isOpenEmbedding)
    (IsOpenImmersion.range_ofRestrict_comp_base (X.ofRestrict h) V)

@[reassoc (attr := simp)]
theorem restrictRestrictIso_hom_ofRestrict (V : Opens (X.restrict h)) :
    (restrictRestrictIso X h V).hom ≫ X.ofRestrict (h.isOpenMap.functor.obj V).isOpenEmbedding =
      (X.restrict h).ofRestrict V.isOpenEmbedding ≫ X.ofRestrict h :=
  IsOpenImmersion.isoOfRangeEq_hom_comp _ _ _

/-- The inverse nested-restriction isomorphism commutes with the canonical morphisms to `X`. -/
@[reassoc (attr := simp)]
theorem restrictRestrictIso_inv_ofRestrict (V : Opens (X.restrict h)) :
    (restrictRestrictIso X h V).inv ≫ (X.restrict h).ofRestrict V.isOpenEmbedding ≫
      X.ofRestrict h = X.ofRestrict (h.isOpenMap.functor.obj V).isOpenEmbedding :=
  IsOpenImmersion.isoOfRangeEq_inv_comp _ _ _

end Restrict

/-! ### Opens with a property of a restriction -/

section RestrictPropOpens

variable {U : TopCat.{u}} (X : PreAdicSpace.{u}) {f : U ⟶ X.toTopCat} (h : IsOpenEmbedding f)
  (P : ObjectProperty PreAdicSpace.{u}) [P.IsClosedUnderIsomorphisms]

/-- An open `V` of the restriction of `X` along an open embedding is in the restriction's
`propOpens P` exactly when its image in `X` is in `X.propOpens P`. For `P = isAffinoid`: the open
affinoid subspaces of the restriction are the open affinoid subspaces of `X` inside the image. -/
theorem mem_propOpens_restrict_iff (V : Opens (X.restrict h)) :
    V ∈ (X.restrict h).propOpens P ↔ h.isOpenMap.functor.obj V ∈ X.propOpens P :=
  (mem_propOpens_iff P).trans <|
    (ObjectProperty.prop_iff_of_iso P (restrictRestrictIso X h V)).trans (mem_propOpens_iff P).symm

variable {X} in
/-- For an open inside the image of an open immersion, its preimage has the same
isomorphism-invariant properties as the original open. -/
theorem map_base_mem_propOpens_iff {Y : PreAdicSpace.{u}} (i : X ⟶ Y) [IsOpenImmersion i]
    {V : Opens Y} (hV : (V : Set Y) ⊆ Set.range i.base) :
    (Opens.map i.base).obj V ∈ X.propOpens P ↔ V ∈ Y.propOpens P := by
  let W := (Opens.map i.base).obj V
  have him : i.isOpenEmbedding.isOpenMap.functor.obj W = V :=
    SetLike.coe_injective (Set.image_preimage_eq_of_subset hV)
  have hr := IsOpenImmersion.range_ofRestrict_comp_base i W
  rw [him] at hr
  exact (mem_propOpens_iff P).trans <|
    (ObjectProperty.prop_iff_of_iso P (IsOpenImmersion.isoOfRangeEq _ _ hr)).trans
      (mem_propOpens_iff P).symm

variable {X} in
/-- If `X.propOpens P` is a basis of the topology, the restriction of `X` along an open embedding
is covered by its `propOpens P`: the opens of `X.propOpens P` inside the image cover it. -/
theorem exists_mem_propOpens_restrict (hB : Opens.IsBasis (X.propOpens P)) (x : U) :
    ∃ V ∈ (X.restrict h).propOpens P, x ∈ V := by
  obtain ⟨V, hV, hxV, hVf⟩ := Opens.isBasis_iff_nbhd.mp hB
    (U := h.isOpenMap.functor.obj ⊤) (x := f x) ⟨x, trivial, rfl⟩
  refine ⟨(Opens.map f).obj V, (mem_propOpens_restrict_iff X h P _).mpr ?_, hxV⟩
  rw [Opens.functor_obj_map_obj, inf_eq_right.mpr hVf]
  exact hV

end RestrictPropOpens

/-! ### Bases of opens with a property -/

section IsBasis

variable (P : ObjectProperty PreAdicSpace.{u}) [P.IsClosedUnderIsomorphisms]

/-- A basis of opens with an isomorphism-closed property is carried along an isomorphism
`e : X ≅ Y`: the preimages under `e` of the opens in `Y.propOpens P` form a basis of `X`. -/
theorem isBasis_propOpens_of_iso {X Y : PreAdicSpace.{u}} (e : X ≅ Y)
    (hY : Opens.IsBasis (Y.propOpens P)) : Opens.IsBasis (X.propOpens P) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hxW ↦ ?_
  -- move `x ∈ W` along `e`, and use the basis of `Y`
  have hW := Opens.map_hom_obj_map_inv_obj (forgetToTop.mapIso e) W
  rw [← hW] at hxW
  obtain ⟨V, hV, hxV, hVW⟩ := Opens.isBasis_iff_nbhd.mp hY
    (U := (Opens.map e.inv.base).obj W) (x := e.hom.base x) hxW
  exact ⟨(Opens.map e.hom.base).obj V, (map_hom_base_mem_propOpens_iff P e).mpr hV, hxV,
    ((Opens.map e.hom.base).monotone hVW).trans hW.le⟩

/-- **Opens with a property form a basis of a space covered by them**, provided every object with
the property has a basis of such opens. Every point `x` of an open `W` lies in an open `U` of
`X.propOpens P`, whose restriction has a basis of opens with `P`; one of them between `x` and
`W ∩ U` is carried to an open of `X.propOpens P`. -/
theorem isBasis_propOpens (hP : ∀ Y : PreAdicSpace.{u}, P Y → Opens.IsBasis (Y.propOpens P))
    {X : PreAdicSpace.{u}} (hX : ∀ x : X, ∃ U ∈ X.propOpens P, x ∈ U) :
    Opens.IsBasis (X.propOpens P) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hxW ↦ ?_
  obtain ⟨U, hU, hxU⟩ := hX x
  -- `x` lies in `W ∩ U`, read as an open of `X|_U`
  obtain ⟨V, hV, hxV, hVW⟩ := Opens.isBasis_iff_nbhd.mp (hP _ ((mem_propOpens_iff P).mp hU))
    (U := (Opens.map (X.ofRestrict U.isOpenEmbedding).base).obj W) (x := ⟨x, hxU⟩) hxW
  refine ⟨U.isOpenEmbedding.isOpenMap.functor.obj V,
    (mem_propOpens_restrict_iff X U.isOpenEmbedding P V).mp hV, ⟨⟨x, hxU⟩, hxV, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hVW hz

end IsBasis

namespace Hom

variable (f : X ⟶ Y) (V : Opens Y)

/-- Restrict a morphism over an open of its target: `f⁻¹(V) → V`, with the restricted pre-adic
structures. It is the unique morphism commuting with the inclusions into `X` and `Y`. -/
noncomputable def restrictPreimage :
    X.restrict ((Opens.map f.base).obj V).isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding :=
  IsOpenImmersion.lift (Y.ofRestrict V.isOpenEmbedding)
    (X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding ≫ f)
    (by rintro _ ⟨x, rfl⟩; exact ⟨⟨f.base x.val, Opens.mem_map.mp x.property⟩, rfl⟩)

/-- The restriction of a morphism commutes with the inclusions of the open subspaces. -/
@[reassoc (attr := simp)]
theorem restrictPreimage_ofRestrict :
    f.restrictPreimage V ≫ Y.ofRestrict V.isOpenEmbedding =
      X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding ≫ f := by
  unfold restrictPreimage
  exact IsOpenImmersion.lift_fac _ _ _

/-- Any morphism between the restricted spaces that commutes with their inclusions is the
restriction of the original morphism. -/
theorem restrictPreimage_uniq
    (g : X.restrict ((Opens.map f.base).obj V).isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding)
    (hg : g ≫ Y.ofRestrict V.isOpenEmbedding =
      X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding ≫ f) :
    g = f.restrictPreimage V := by
  unfold restrictPreimage
  exact IsOpenImmersion.lift_uniq _ _ _ g hg

/-- On points, the restricted morphism is the original map with codomain restricted to `V`. -/
@[simp]
theorem restrictPreimage_base_apply
    (x : X.restrict ((Opens.map f.base).obj V).isOpenEmbedding) :
    (f.restrictPreimage V).base x = ⟨f.base x.val, Opens.mem_map.mp x.property⟩ := by
  apply Subtype.ext
  exact congrArg (fun g ↦ g.base x) (f.restrictPreimage_ofRestrict V)

/-- Restricting the identity over an open gives the identity. -/
@[simp]
theorem restrictPreimage_id (U : Opens X) : (𝟙 X : X ⟶ X).restrictPreimage U = 𝟙 _ :=
  (restrictPreimage_uniq _ _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)).symm

/-- Restricting a composite over an open is composing the restrictions. -/
theorem restrictPreimage_comp (g : Y ⟶ Z) (W : Opens Z) :
    (f ≫ g).restrictPreimage W =
      f.restrictPreimage ((Opens.map g.base).obj W) ≫ g.restrictPreimage W :=
  (restrictPreimage_uniq _ _ _ (by simp)).symm

/-- **Pullback along an open subspace.** For a morphism `f : X ⟶ Y` of pre-adic spaces and an open
`V ⊆ Y`, the open subspace `f⁻¹(V)` with the restriction `f⁻¹(V) ⟶ V` and its inclusion into `X` is
the pullback of `V ⟶ Y` along `f`, with no hypothesis on `f`. This is the analogue of
`AlgebraicGeometry.isPullback_morphismRestrict` for schemes. -/
theorem isPullback_restrictPreimage :
    IsPullback (f.restrictPreimage V) (X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding)
      (Y.ofRestrict V.isOpenEmbedding) f :=
  IsOpenImmersion.isPullback _ _ _ _ (f.restrictPreimage_ofRestrict V) <| by
    rintro x ⟨y, hy⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [ofRestrict_base] at hy
    rw [Opens.mem_map, ← hy]
    exact y.property

/-- The restriction of an isomorphism over an open is an isomorphism. -/
instance [IsIso f] : IsIso (f.restrictPreimage V) :=
  (f.isPullback_restrictPreimage V).isIso_fst_of_isIso

/-- The restriction of an open immersion over an open is an open immersion. -/
instance [IsOpenImmersion f] : IsOpenImmersion (f.restrictPreimage V) := by
  rw [← (f.isPullback_restrictPreimage V).isoPullback_hom_fst]
  infer_instance

/-- Lift the restriction of a morphism `f : X ⟶ Y` to `O ≤ f⁻¹(U)` across `Y.ofRestrict U`. -/
noncomputable def liftRestrict {O : Opens X} {U : Opens Y}
    (hOU : O ≤ (Opens.map f.base).obj U) :
    X.restrict O.isOpenEmbedding ⟶ Y.restrict U.isOpenEmbedding :=
  IsOpenImmersion.lift (Y.ofRestrict U.isOpenEmbedding)
    (X.ofRestrict O.isOpenEmbedding ≫ f)
    (by rintro _ ⟨x, rfl⟩; exact ⟨⟨f.base x.val, hOU x.property⟩, rfl⟩)

/-- `liftRestrict` commutes with the open subspace inclusions into `X` and `Y`. -/
@[reassoc (attr := simp)]
theorem liftRestrict_ofRestrict {O : Opens X} {U : Opens Y}
    (hOU : O ≤ (Opens.map f.base).obj U) :
    f.liftRestrict hOU ≫ Y.ofRestrict U.isOpenEmbedding =
      X.ofRestrict O.isOpenEmbedding ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

/-- Uniqueness of `liftRestrict` as the morphism commuting with the open subspace inclusions. -/
theorem liftRestrict_uniq {O : Opens X} {U : Opens Y}
    (hOU : O ≤ (Opens.map f.base).obj U)
    (g : X.restrict O.isOpenEmbedding ⟶ Y.restrict U.isOpenEmbedding)
    (hg : g ≫ Y.ofRestrict U.isOpenEmbedding = X.ofRestrict O.isOpenEmbedding ≫ f) :
    g = f.liftRestrict hOU :=
  IsOpenImmersion.lift_uniq _ _ _ g hg

/-- On points, `liftRestrict` evaluates as `f.base` with codomain restricted to `U`. -/
@[simp]
theorem liftRestrict_base_apply {O : Opens X} {U : Opens Y}
    (hOU : O ≤ (Opens.map f.base).obj U) (x : X.restrict O.isOpenEmbedding) :
    (f.liftRestrict hOU).base x = ⟨f.base x.val, hOU x.property⟩ := by
  apply Subtype.ext
  exact congrArg (fun g ↦ g.base x) (f.liftRestrict_ofRestrict hOU)

/-- Lift a morphism `f : X ⟶ Y` whose image lies in an open `O` of `Y` across
`Y.ofRestrict O.isOpenEmbedding`. -/
noncomputable def liftToRestrict {O : Opens Y} (hf : Set.range f.base ⊆ (O : Set Y)) :
    X ⟶ Y.restrict O.isOpenEmbedding :=
  IsOpenImmersion.lift (Y.ofRestrict O.isOpenEmbedding) f
    (hf.trans (Opens.set_range_inclusion' O).ge)

/-- `liftToRestrict` commutes with the open subspace inclusion into `Y`. -/
@[reassoc (attr := simp)]
theorem liftToRestrict_ofRestrict {O : Opens Y} (hf : Set.range f.base ⊆ (O : Set Y)) :
    f.liftToRestrict hf ≫ Y.ofRestrict O.isOpenEmbedding = f :=
  IsOpenImmersion.lift_fac _ _ _

/-- Uniqueness of `liftToRestrict` as the morphism commuting with
`Y.ofRestrict O.isOpenEmbedding`. -/
theorem liftToRestrict_uniq {O : Opens Y} (hf : Set.range f.base ⊆ (O : Set Y))
    (g : X ⟶ Y.restrict O.isOpenEmbedding)
    (hg : g ≫ Y.ofRestrict O.isOpenEmbedding = f) :
    g = f.liftToRestrict hf :=
  IsOpenImmersion.lift_uniq _ _ _ g hg

/-- On points, `liftToRestrict` evaluates as `f.base` with codomain restricted to `O`. -/
@[simp]
theorem liftToRestrict_base_apply {O : Opens Y} (hf : Set.range f.base ⊆ (O : Set Y))
    (x : X) :
    (f.liftToRestrict hf).base x = ⟨f.base x, hf ⟨x, rfl⟩⟩ := by
  apply Subtype.ext
  exact congrArg (fun g ↦ g.base x) (f.liftToRestrict_ofRestrict hf)

/-- The image of `liftToRestrict` is the preimage in `Y|_O` of the image of `f`. -/
theorem range_liftToRestrict {O : Opens Y} (hf : Set.range f.base ⊆ (O : Set Y)) :
    Set.range (f.liftToRestrict hf).base =
      (Y.ofRestrict O.isOpenEmbedding).base ⁻¹' Set.range f.base := by
  ext y
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨x, (Y.ofRestrict O.isOpenEmbedding).isOpenEmbedding.injective ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [← comp_base_apply, liftToRestrict_ofRestrict]⟩
  · rw [← comp_base_apply, liftToRestrict_ofRestrict, hx]

/-- Composing `liftToRestrict` into `O` with the inclusion `liftRestrict (𝟙 Y) hOO'` for `O ≤ O'`
recovers `liftToRestrict` into `O'`. -/
@[reassoc (attr := simp)]
theorem liftToRestrict_comp_liftRestrict {O O' : Opens Y} (hOO' : O ≤ O')
    (hf : Set.range f.base ⊆ (O : Set Y)) (hf' : Set.range f.base ⊆ (O' : Set Y)) :
    f.liftToRestrict hf ≫ Hom.liftRestrict (𝟙 Y) hOO' = f.liftToRestrict hf' :=
  f.liftToRestrict_uniq hf' _
    ((Category.assoc _ _ _).trans
      ((congrArg (f.liftToRestrict hf ≫ ·)
        ((Hom.liftRestrict_ofRestrict (𝟙 Y) hOO').trans (Category.comp_id _))).trans
        (f.liftToRestrict_ofRestrict hf)))

/-- Lifting an open immersion into an open containing its image gives an open immersion. -/
instance isOpenImmersion_liftToRestrict [IsOpenImmersion f] {O : Opens Y}
    (hf : Set.range f.base ⊆ (O : Set Y)) :
    IsOpenImmersion (f.liftToRestrict hf) :=
  IsOpenImmersion.isOpenImmersion_lift _ _ _


/-- **Restrictions of a morphism can be recognized through open immersions.** Let `f : X ⟶ Y` be
a morphism of pre-adic spaces and `V` an open of `Y`. If open immersions `v : Y' ⟶ Y` and
`u : X' ⟶ X` have images `V` and `f⁻¹(V)`, and `f' : X' ⟶ Y'` satisfies `f' ≫ v = u ≫ f`, then
`f'` is the restriction `f⁻¹(V) → V` of `f` up to the isomorphisms of `X'` and `Y'` with the open
subspaces. So every isomorphism-invariant property holds for one exactly when it holds for the
other. -/
theorem prop_restrictPreimage_iff_of_isOpenImmersion (P : MorphismProperty PreAdicSpace.{u})
    [P.RespectsIso] {X' Y' : PreAdicSpace.{u}} (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    [IsOpenImmersion u] [IsOpenImmersion v] (hv : Set.range v.base = V)
    (hu : Set.range u.base = f.base ⁻¹' V) (w : f' ≫ v = u ≫ f) :
    P (f.restrictPreimage V) ↔ P f' := by
  -- the images are compared pointwise, as the bases of `ofRestrict` are inclusions of opens only
  -- up to unfolding the restricted spaces
  have hV : Set.range v.base = Set.range (Y.ofRestrict V.isOpenEmbedding).base := by
    rw [hv]
    ext y
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hU : Set.range u.base =
      Set.range (X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding).base := by
    rw [hu]
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  let eY := IsOpenImmersion.isoOfRangeEq v (Y.ofRestrict V.isOpenEmbedding) hV
  let eX := IsOpenImmersion.isoOfRangeEq u
    (X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding) hU
  -- `f'` is the restriction of `f`, up to the two identifications
  have hsq : f' ≫ eY.hom = eX.hom ≫ f.restrictPreimage V := by
    rw [← cancel_mono (Y.ofRestrict V.isOpenEmbedding), Category.assoc, Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_comp, restrictPreimage_ofRestrict,
      IsOpenImmersion.isoOfRangeEq_hom_comp_assoc, w]
  rw [← MorphismProperty.cancel_left_of_respectsIso P eX.hom, ← hsq,
    MorphismProperty.cancel_right_of_respectsIso P f' eY.hom]

/-- **Restricting twice is restricting once**: for a morphism `f : X ⟶ Y`, an open `W` of `Y` and
an open `O` of the restriction of `Y` to `W`, an isomorphism-invariant property holds for `f`
restricted over `W` and then over `O` exactly when it holds for `f` restricted over the image of
`O` in `Y`. -/
theorem prop_restrictPreimage_restrictPreimage_iff (P : MorphismProperty PreAdicSpace.{u})
    [P.RespectsIso] (W : Opens Y) (O : Opens (Y.restrict W.isOpenEmbedding)) :
    P ((f.restrictPreimage W).restrictPreimage O) ↔
      P (f.restrictPreimage (W.isOpenEmbedding.isOpenMap.functor.obj O)) := by
  refine (prop_restrictPreimage_iff_of_isOpenImmersion f _ P _
    ((X.restrict ((Opens.map f.base).obj W).isOpenEmbedding).ofRestrict
        ((Opens.map (f.restrictPreimage W).base).obj O).isOpenEmbedding ≫
      X.ofRestrict ((Opens.map f.base).obj W).isOpenEmbedding)
    ((Y.restrict W.isOpenEmbedding).ofRestrict O.isOpenEmbedding ≫ Y.ofRestrict W.isOpenEmbedding)
    ?_ ?_ ?_).symm
  · ext y
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  · ext x
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      refine ⟨(f.restrictPreimage W).base z, hz, ?_⟩
      rw [restrictPreimage_base_apply]
      rfl
    · rintro ⟨z, hz, hzx⟩
      have hxW : f.base x ∈ W := hzx ▸ z.property
      let x' : X.restrict ((Opens.map f.base).obj W).isOpenEmbedding := ⟨x, Opens.mem_map.mpr hxW⟩
      have heq : (f.restrictPreimage W).base x' = z :=
        (f.restrictPreimage_base_apply W x').trans (Subtype.ext hzx.symm)
      exact ⟨⟨x', Opens.mem_map.mpr (heq.symm ▸ hz)⟩, rfl⟩
  · simp

/-- **Restricting over an open covered by good opens**: let `P` be an isomorphism-invariant
property of morphisms that descends along open covers of the target. If every point of an open `W`
of `Y` has an open neighbourhood `V ≤ W` over which the restriction of `f` has `P`, then so does
the restriction `f⁻¹(W) → W`. -/
theorem prop_restrictPreimage_of_forall_exists_le (P : MorphismProperty PreAdicSpace.{u})
    [P.RespectsIso]
    (hP : ∀ {X' Y' : PreAdicSpace.{u}} (g : X' ⟶ Y') {ι : Type u} (V : ι → Opens Y'),
      iSup V = ⊤ → (∀ i, P (g.restrictPreimage (V i))) → P g)
    (W : Opens Y) (h : ∀ y : W, ∃ V : Opens Y, y.val ∈ V ∧ V ≤ W ∧ P (f.restrictPreimage V)) :
    P (f.restrictPreimage W) := by
  choose V hyV hVW hV using h
  -- the opens `V y`, read as opens of `Y|_W`, cover it
  refine hP _ (fun y ↦ (Opens.map (Y.ofRestrict W.isOpenEmbedding).base).obj (V y))
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, Opens.mem_map.mpr (hyV y)⟩) fun y ↦ ?_
  have hO : W.isOpenEmbedding.isOpenMap.functor.obj
      ((Opens.map (Y.ofRestrict W.isOpenEmbedding).base).obj (V y)) = V y :=
    (Opens.functor_obj_map_obj W.isOpenEmbedding.isOpenMap (V y)).trans
      (by rw [Opens.isOpenEmbedding_obj_top, inf_eq_right.mpr (hVW y)])
  rw [prop_restrictPreimage_restrictPreimage_iff f P, hO]
  exact hV y

end Hom

/-- The chart square: restricting `q` over `R` and mapping into `Y` through the chart `v`
agrees with mapping the restricted source chart `u` through `f`. -/
theorem restrictPreimage_comp_eq_of_chart {f : X ⟶ Y} {U : Opens X} {V : Opens Y}
    {XA YA : PreAdicSpace.{u}} (eU : X.restrict U.isOpenEmbedding ≅ XA)
    (eV : Y.restrict V.isOpenEmbedding ≅ YA) {q : XA ⟶ YA}
    (hfac : X.ofRestrict U.isOpenEmbedding ≫ f =
      eU.hom ≫ q ≫ eV.inv ≫ Y.ofRestrict V.isOpenEmbedding) (R : Opens YA) :
    q.restrictPreimage R ≫ YA.ofRestrict R.isOpenEmbedding ≫ eV.inv ≫
        Y.ofRestrict V.isOpenEmbedding =
      (XA.ofRestrict ((Opens.map q.base).obj R).isOpenEmbedding ≫ eU.inv ≫
        X.ofRestrict U.isOpenEmbedding) ≫ f := by
  rw [Hom.restrictPreimage_ofRestrict_assoc]
  simp only [hfac, Category.assoc, Iso.inv_hom_id_assoc]

/-- **Restricting a morphism that factors through an isomorphism over an open.** Let
`f : X ⟶ Y`, let `V ⊆ Y` be open, and suppose `f` restricts over `V` to `q : Z' ⟶ Z`, up to the
isomorphisms `eU : f⁻¹(V) ≅ Z'` and `eV : V ≅ Z`. For an open `R ⊆ Z`, let `v : R ⟶ Y` and
`u : q⁻¹(R) ⟶ X` be the open immersions induced by the isomorphisms. Then the image of `u`
is the preimage under `f` of the image of `v`. -/
theorem range_restrictPreimage_comp_eq_preimage_range {f : X ⟶ Y} {V : Opens Y}
    {Z Z' : PreAdicSpace.{u}} {eV : Y.restrict V.isOpenEmbedding ≅ Z}
    {eU : X.restrict ((Opens.map f.base).obj V).isOpenEmbedding ≅ Z'} {q : Z' ⟶ Z}
    (hfac : X.ofRestrict _ ≫ f = eU.hom ≫ q ≫ eV.inv ≫ Y.ofRestrict V.isOpenEmbedding)
    (R : Opens Z) :
    let v := Z.ofRestrict R.isOpenEmbedding ≫ eV.inv ≫ Y.ofRestrict V.isOpenEmbedding
    let u := Z'.ofRestrict ((Opens.map q.base).obj R).isOpenEmbedding ≫ eU.inv ≫
      X.ofRestrict ((Opens.map f.base).obj V).isOpenEmbedding
    Set.range u.base = f.base ⁻¹' Set.range v.base := by
  intro v u
  have w : q.restrictPreimage R ≫ v = u ≫ f := restrictPreimage_comp_eq_of_chart eU eV hfac R
  have : IsOpenImmersion eV.inv := @IsOpenImmersion.of_isIso _ _ eV.inv eV.isIso_inv
  have hinj := (eV.inv ≫ Y.ofRestrict V.isOpenEmbedding).isOpenEmbedding.injective
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(q.restrictPreimage R).base z, congrArg (fun g ↦ g.base z) w⟩
  · rintro ⟨r, hr⟩
    -- `f x` lies in `V`; the point of `Z'` over `x` maps to the point `r` of `R`
    have hxV : f.base x ∈ V := Eq.mpr (congrArg (· ∈ V) hr.symm) (eV.inv.base r.val).property
    let x' : X.restrict ((Opens.map f.base).obj V).isOpenEmbedding := ⟨x, Opens.mem_map.mpr hxV⟩
    have hfx : (eV.inv ≫ Y.ofRestrict V.isOpenEmbedding).base (q.base (eU.hom.base x')) =
        (eV.inv ≫ Y.ofRestrict V.isOpenEmbedding).base r.val :=
      (congrArg (fun g ↦ g.base x') hfac).symm.trans hr.symm
    have hzR : eU.hom.base x' ∈ (Opens.map q.base).obj R :=
      Opens.mem_map.mpr (Eq.mpr (congrArg (· ∈ R) (hinj hfx)) r.property)
    exact ⟨⟨eU.hom.base x', hzR⟩, congrArg (fun g ↦ (g.base x').val) eU.hom_inv_id⟩

/-- The open of `Y` cut out by `W` inside the chart `V` has the same image as the chart
restricted over the pullback of `W`. -/
theorem range_restrict_chart_target_eq {V W : Opens Y} {YA : PreAdicSpace.{u}}
    (eV : Y.restrict V.isOpenEmbedding ≅ YA) :
    Set.range (((Y.restrict W.isOpenEmbedding).ofRestrict
        ((Opens.map (Y.ofRestrict W.isOpenEmbedding).base).obj V).isOpenEmbedding ≫
        Y.ofRestrict W.isOpenEmbedding).base) =
      Set.range ((YA.ofRestrict ((Opens.map eV.inv.base).obj
        ((Opens.map (Y.ofRestrict V.isOpenEmbedding).base).obj W)).isOpenEmbedding ≫
        eV.inv ≫ Y.ofRestrict V.isOpenEmbedding).base) := by
  ext y
  constructor
  · rintro ⟨⟨⟨y, hyW⟩, hyV⟩, rfl⟩
    have hi := congrArg (fun g ↦ g.base ⟨y, hyV⟩) eV.hom_inv_id
    refine ⟨⟨eV.hom.base ⟨y, hyV⟩, ?_⟩, ?_⟩
    · exact Opens.mem_map.mpr (Opens.mem_map.mpr (hi.symm ▸ hyW))
    · exact congrArg Subtype.val hi
  · rintro ⟨r, rfl⟩
    exact ⟨⟨⟨_, Opens.mem_map.mp (Opens.mem_map.mp r.property)⟩, (eV.inv.base r.val).property⟩, rfl⟩

/-- The source analogue of `range_restrict_chart_target_eq`, for a chart square `hfac`. -/
theorem range_restrict_chart_source_eq {f : X ⟶ Y} {W : Opens Y} {U : Opens X}
    {V : Opens Y} {XA YA : PreAdicSpace.{u}} (eU : X.restrict U.isOpenEmbedding ≅ XA)
    (eV : Y.restrict V.isOpenEmbedding ≅ YA) {q : XA ⟶ YA}
    (hfac : X.ofRestrict U.isOpenEmbedding ≫ f =
      eU.hom ≫ q ≫ eV.inv ≫ Y.ofRestrict V.isOpenEmbedding) :
    Set.range (((X.restrict ((Opens.map f.base).obj W).isOpenEmbedding).ofRestrict
        ((Opens.map (X.ofRestrict ((Opens.map f.base).obj W).isOpenEmbedding).base).obj
          U).isOpenEmbedding ≫ X.ofRestrict ((Opens.map f.base).obj W).isOpenEmbedding).base) =
      Set.range ((XA.ofRestrict ((Opens.map q.base).obj ((Opens.map eV.inv.base).obj
        ((Opens.map (Y.ofRestrict V.isOpenEmbedding).base).obj W))).isOpenEmbedding ≫
        eU.inv ≫ X.ofRestrict U.isOpenEmbedding).base) := by
  have w := restrictPreimage_comp_eq_of_chart eU eV hfac
    ((Opens.map eV.inv.base).obj ((Opens.map (Y.ofRestrict V.isOpenEmbedding).base).obj W))
  ext z
  constructor
  · rintro ⟨⟨⟨z, hzW⟩, hzU⟩, rfl⟩
    let z' : X.restrict U.isOpenEmbedding := ⟨z, hzU⟩
    have hz : eU.hom.base z' ∈ (Opens.map q.base).obj ((Opens.map eV.inv.base).obj
        ((Opens.map (Y.ofRestrict V.isOpenEmbedding).base).obj W)) := by
      have hw := congrArg (fun g ↦ g.base z') hfac
      exact Opens.mem_map.mpr (Opens.mem_map.mpr (Opens.mem_map.mpr (hw ▸ hzW)))
    exact ⟨⟨eU.hom.base z', hz⟩, congrArg (fun g ↦ (g.base z').val) eU.hom_inv_id⟩
  · rintro ⟨r, rfl⟩
    have hw := congrArg (fun g ↦ g.base r) w
    exact ⟨⟨⟨_, Opens.mem_map.mpr (hw ▸ Opens.mem_map.mp (Opens.mem_map.mp
      ((q.restrictPreimage _).base r).property))⟩, (eU.inv.base r.val).property⟩, rfl⟩

section PullbackOfRestrict

open Limits

/-- The pullback of the restrictions of a pre-adic space `X` to two opens `U` and `V` is
isomorphic to the restriction of `X` to their intersection `U ⊓ V`. -/
noncomputable def pullbackOfRestrictIso (X : PreAdicSpace.{u}) (U V : Opens X) :
    pullback (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) ≅
      X.restrict (U ⊓ V).isOpenEmbedding :=
  IsOpenImmersion.isoOfRangeEq
    (pullback.fst (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) ≫
      X.ofRestrict U.isOpenEmbedding)
    (X.ofRestrict (U ⊓ V).isOpenEmbedding)
    ((IsOpenImmersion.range_pullback_to_base_of_left _ _).trans
      ((congrArg₂ (· ∩ ·) (Opens.set_range_inclusion' U) (Opens.set_range_inclusion' V)).trans
        (Opens.set_range_inclusion' (U ⊓ V)).symm))

/-- `pullbackOfRestrictIso` commutes with the canonical open immersions into `X`. -/
@[reassoc (attr := simp)]
theorem pullbackOfRestrictIso_hom_ofRestrict (X : PreAdicSpace.{u}) (U V : Opens X) :
    (X.pullbackOfRestrictIso U V).hom ≫ X.ofRestrict (U ⊓ V).isOpenEmbedding =
      pullback.fst (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) ≫
        X.ofRestrict U.isOpenEmbedding :=
  IsOpenImmersion.isoOfRangeEq_hom_comp _ _ _

/-- The inverse of `pullbackOfRestrictIso` commutes with the canonical open immersions into `X`. -/
@[reassoc]
theorem pullbackOfRestrictIso_inv_ofRestrict (X : PreAdicSpace.{u}) (U V : Opens X) :
    (X.pullbackOfRestrictIso U V).inv ≫
        pullback.fst (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) ≫
        X.ofRestrict U.isOpenEmbedding =
      X.ofRestrict (U ⊓ V).isOpenEmbedding :=
  IsOpenImmersion.isoOfRangeEq_inv_comp _ _ _

/-- The first projection under `(pullbackOfRestrictIso X U V).inv` is the restriction inclusion
`X|_{U ⊓ V} ⟶ X|_U`. -/
@[reassoc (attr := simp)]
theorem pullbackOfRestrictIso_inv_fst (X : PreAdicSpace.{u}) (U V : Opens X) :
    (X.pullbackOfRestrictIso U V).inv ≫
        pullback.fst (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) =
      Hom.liftRestrict (𝟙 X) (inf_le_left : U ⊓ V ≤ U) :=
  Hom.liftRestrict_uniq (𝟙 X) (inf_le_left : U ⊓ V ≤ U) _
    (by rw [Category.assoc, pullbackOfRestrictIso_inv_ofRestrict, Category.comp_id])

/-- The second projection under `(pullbackOfRestrictIso X U V).inv` is the restriction inclusion
`X|_{U ⊓ V} ⟶ X|_V`. -/
@[reassoc (attr := simp)]
theorem pullbackOfRestrictIso_inv_snd (X : PreAdicSpace.{u}) (U V : Opens X) :
    (X.pullbackOfRestrictIso U V).inv ≫
        pullback.snd (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) =
      Hom.liftRestrict (𝟙 X) (inf_le_right : U ⊓ V ≤ V) :=
  Hom.liftRestrict_uniq (𝟙 X) (inf_le_right : U ⊓ V ≤ V) _
    (by rw [Category.assoc, ← pullback.condition, pullbackOfRestrictIso_inv_ofRestrict,
      Category.comp_id])

end PullbackOfRestrict

end PreAdicSpace

end TauCeti

end
