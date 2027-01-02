/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Restricting local properties of scheme morphisms

For a morphism of schemes `f : X ⟶ Y` and an open `U` of `Y`, Mathlib's `f ∣_ U` is the
restriction `f ⁻¹ᵁ U ⟶ U`. A property local on the target passes from this restriction to
every smaller open, and from the restrictions over a family of opens to their union. A property
local on the source holds for a morphism that has it on an open neighbourhood of every point of
its source, and for a morphism out of a binary coproduct that has it on both summands.
The same local test applies after pulling a small coproduct back along `s : R ⟶ U` and
composing the projection to `R` with `t : R ⟶ V`.
An open immersion restricts to an isomorphism over opens in its range.
Restricting the source to an open equal to the full preimage gives a pullback square, which
transfers properties stable under base change to `Scheme.Hom.resLE`. Between affine opens, a
property attached to a ring-hom property holds for `Scheme.Hom.resLE` iff the ring-hom property
holds for `Scheme.Hom.appLE`. Dually, in a pullback square of the inclusion of an open `U` along
`f`, pullback of functions along the top morphism identifies the functions on `f ⁻¹ᵁ U` with the
global functions of the base change.

For a source open contained in the preimage of a base open, `Scheme.Hom.resLEPullbackMap`
identifies the base-changed source inclusion as an open immersion. A slice object whose
structure map lands in an open lifts to the slice over that open, and morphisms to objects
over the open lift along the same inclusion.

For a universally closed morphism, the largest target open pulling back to a given source open is
the complement of the image of the omitted closed subset. For a morphism injective on points,
the square over this open is cartesian. This construction is adapted from
[HodgeConjecture, SourceOpen.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/ClosedImmersion/SourceOpen.lean).

## Main results

* `AlgebraicGeometry.morphismRestrictRestrictOfLE`: for opens `V ≤ U`, restricting `f` over `U`
  and then over the preimage of `V` is isomorphic to restricting `f` over `V`.
* `AlgebraicGeometry.IsZariskiLocalAtTarget.morphismRestrict_of_isPullback`: a target-local
  property of a pullback along an open immersion holds over the image of the immersion.
* `AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_isPullback_of_isPullback`: a target-local
  property holds for `f` if and only if it holds for its base changes along two open immersions
  which cover `Y`.
* `AlgebraicGeometry.IsZariskiLocalAtTarget.restrict_of_le`: a property local on the target
  passes from `f ∣_ U` to `f ∣_ V` when `V ≤ U`.
* `AlgebraicGeometry.IsZariskiLocalAtTarget.restrict_iSup`: a property local on the target passes
  from `f ∣_ U i` for every `i` to `f ∣_ ⨆ i, U i`.
* `AlgebraicGeometry.IsZariskiLocalAtSource.of_forall_exists_ι_comp`: a property local on the
  source holds for `f` if every point of `X` has an open neighbourhood `U` with `P (U.ι ≫ f)`.
* `AlgebraicGeometry.IsZariskiLocalAtSource.coprodDesc`: a property local on the source holds for
  `coprod.desc f g` when it holds for `f` and for `g`.
* `AlgebraicGeometry.IsZariskiLocalAtSource.pullback_snd_sigmaDesc_comp`: the property passes
  from each `pullback.snd (g i) s ≫ t` to `pullback.snd (Sigma.desc g) s ≫ t`.
* `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_of_le_opensRange`: an open immersion
  restricts to an isomorphism over every open contained in its range.
* `AlgebraicGeometry.Scheme.Hom.opensRange_preimage_ι_comp_of_le`: the inverse image under an
  open immersion of an open `W` in its range maps onto `W`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_resLE_of_eq`: the restriction of `f` to an open `U`
  of the target and an open `V` of the source equal to `f ⁻¹ᵁ U` is a pullback of `f`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_resLEPullbackMap`: the comparison map for a
  base-changed restriction is a pullback of the source open inclusion.
* `AlgebraicGeometry.Scheme.Hom.range_resLEPullbackMap`: the range of the comparison map is the
  preimage of the source open under the ambient pullback projection.
* `AlgebraicGeometry.Scheme.Hom.isPullback_resLEPullbackMap_naturality`: the comparison maps
  form a pullback square along each morphism of test schemes over the base open.
* `CategoryTheory.Over.liftToOpenIso`: the lift of a slice object through an open inclusion
  maps back to an object isomorphic to the original one.
* `CategoryTheory.Over.liftToOpenHom`: a morphism to an object over the open induces a
  canonical morphism in the slice over the open.
* `AlgebraicGeometry.Scheme.Hom.range_pullbackFst_resLE`: the base change of `r : T ⟶ U` along the
  restriction `f ⁻¹ᵁ U ⟶ U` of `f` has image the part of `T` over the range of `f`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_morphismRestrict_homOfLE`: for opens `V ≤ U`, `f ∣_ V`
  is the pullback of `f ∣_ U` along the inclusion `V ⟶ U`.
* `AlgebraicGeometry.IsAffineOpen.isPullback_morphismRestrict_isoSpec`: over an affine open `U`,
  the restriction of `f` to `f ⁻¹ᵁ U`, as a morphism to `Spec Γ(Y, U)`, is the base change of `f`
  along `Spec Γ(Y, U) ⟶ Y`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_pullback_fst_preimage`: the preimage of an open `U` of
  the source of `f` under `X ×_Y T ⟶ X` is the base change of `U` along `T ⟶ Y`.
* `AlgebraicGeometry.Scheme.Hom.exists_dense_open_of_comp_iso`: a property respecting isomorphisms
  that holds for the restriction of `f ≫ e.hom` over a dense open, for an isomorphism `e`, holds for
  the restriction of `f` over a dense open.
* `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_of_isIso_comp`: if an open immersion `ι`
  contains `f ⁻¹ᵁ V` in its range and `(ι ≫ f) ∣_ V` is an isomorphism, so is `f ∣_ V`.
* `AlgebraicGeometry.Scheme.Hom.isIso_pullbackFst_morphismRestrict`: being an isomorphism over an
  open is preserved by base change.
* `CategoryTheory.IsPullback.isIso_morphismRestrict_iff_isIso_pullbackMap`: a base change is an
  isomorphism over the inverse image of an open exactly when the base change of the restriction
  to that open is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.isIso_pullbackFst_of_preimage_eq_top`: if `f⁻¹(U)` is all of `X`
  and `φ` is an isomorphism over `U`, the base change `X ×_Y S' ⟶ X` is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict`: if `f` restricts
  to an isomorphism over `U`, every point of `U` has a unique preimage under `f`.
* `AlgebraicGeometry.HasRingHomProperty.resLE_iff`: for affine opens `V ⊆ f ⁻¹ᵁ U`, a property
  attached to a ring-hom property `Q` holds for `f.resLE U V` iff `Q` holds for `f.appLE U V`.
* `CategoryTheory.CommSq.appLE_app_topIso_hom`: in a commutative square over the inclusion of an
  open `U`, the two ways of pulling a function on `U` back to the source of the square agree.
* `CategoryTheory.IsPullback.isIso_appLE`: in a pullback square of the inclusion of an open `U`
  along `f`, pullback along the top morphism identifies the functions on `f ⁻¹ᵁ U` with the
  global functions of the base change.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse-image open maps by an open immersion when the restriction over the
target open is an isomorphism. -/
instance Scheme.Hom.isOpenImmersion_preimage_ι_comp (U : Y.Opens)
    [IsIso (f ∣_ U)] : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
  rw [← morphismRestrict_ι]
  infer_instance

/-- If the restriction over an open is an isomorphism, the image of its inverse-image open
is the whole open. -/
theorem Scheme.Hom.opensRange_preimage_ι_comp (U : Y.Opens)
    [IsIso (f ∣_ U)] :
    ((f ⁻¹ᵁ U).ι ≫ f).opensRange = U := by
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_opensRange, ← morphismRestrict_ι, ← Scheme.Hom.coe_opensRange,
    Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- For an open immersion `j` and an open `W` inside its range, the inclusion of the inverse image
of `W` followed by `j` has image `W`. -/
theorem Scheme.Hom.opensRange_preimage_ι_comp_of_le {T : Scheme.{u}} (j : T ⟶ Y)
    [IsOpenImmersion j] {W : Y.Opens} (h : W ≤ j.opensRange) :
    ((j ⁻¹ᵁ W).ι ≫ j).opensRange = W := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr h]

/-- Over an open `U` where `f` is an isomorphism, the part of a source open `D`
lying over `U` is the full preimage of some open contained in `U`. -/
theorem Scheme.Hom.exists_le_and_preimage_eq_inf_of_isIso_morphismRestrict
    (U : Y.Opens) (D : X.Opens) [IsIso (f ∣_ U)] :
    ∃ V : Y.Opens, V ≤ U ∧ f ⁻¹ᵁ V = (f ⁻¹ᵁ U) ⊓ D := by
  let a := (f ⁻¹ᵁ U).ι
  let V := (a ≫ f) ''ᵁ (a ⁻¹ᵁ D)
  have hVU : V ≤ U :=
    ((a ≫ f).image_le_opensRange _).trans (f.opensRange_preimage_ι_comp U).le
  refine ⟨V, hVU, ?_⟩
  -- Both preimages lie in the range of the inverse-image open's inclusion.
  calc
    f ⁻¹ᵁ V = a ''ᵁ (a ⁻¹ᵁ f ⁻¹ᵁ V) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (f.preimage_mono hVU)]
    _ = a ''ᵁ (a ⁻¹ᵁ D) := by
      rw [← Scheme.Hom.comp_preimage]
      dsimp only [V]
      rw [Scheme.Hom.preimage_image_eq]
    _ = _ := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-- For opens `V ≤ U` of the target, restricting `f` over `U` and then over the preimage of `V`
is isomorphic to restricting `f` over `V`. -/
noncomputable def morphismRestrictRestrictOfLE {U V : Y.Opens} (hVU : V ≤ U) :
    Arrow.mk (f ∣_ U ∣_ U.ι ⁻¹ᵁ V) ≅ Arrow.mk (f ∣_ V) :=
  morphismRestrictRestrict f _ _ ≪≫ morphismRestrictEq f (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVU)

/-- A property local at the target holds over the image of an open immersion if it holds
on the pullback along that immersion. -/
theorem IsZariskiLocalAtTarget.morphismRestrict_of_isPullback
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    {U V : Scheme.{u}} {q : V ⟶ X} {c : V ⟶ U} {f : X ⟶ Y} {b : U ⟶ Y}
    [IsOpenImmersion b] (hbc : IsPullback q c f b) (hc : P c) :
    P (f ∣_ b.opensRange) := by
  refine (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictOpensRange _ b)).mpr ?_
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk hbc.isoPullback (Iso.refl _) ?_)).mp hc
  rw [Iso.refl_hom, Category.comp_id]
  exact hbc.isoPullback_hom_snd

/-- Let `V₁` and `V₂` be open subschemes covering `Y`. A property local on the target holds for
`f : X ⟶ Y` if and only if it holds for its base changes `U₁ ⟶ V₁` and `U₂ ⟶ V₂`. -/
theorem IsZariskiLocalAtTarget.iff_of_isPullback_of_isPullback
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P] {U₁ U₂ V₁ V₂ : Scheme.{u}}
    {f : X ⟶ Y} {f₁ : U₁ ⟶ V₁} {f₂ : U₂ ⟶ V₂} {a₁ : U₁ ⟶ X} {a₂ : U₂ ⟶ X} {j₁ : V₁ ⟶ Y}
    {j₂ : V₂ ⟶ Y} [IsOpenImmersion j₁] [IsOpenImmersion j₂] (h₁ : IsPullback a₁ f₁ f j₁)
    (h₂ : IsPullback a₂ f₂ f j₂) (hcover : j₁.opensRange ⊔ j₂.opensRange = ⊤) :
    P f ↔ P f₁ ∧ P f₂ := by
  refine ⟨fun hf ↦ ⟨of_isPullback h₁ hf, of_isPullback h₂ hf⟩, fun ⟨hf₁, hf₂⟩ ↦
    of_iSup_eq_top (P := P) (fun b ↦ cond b j₁.opensRange j₂.opensRange)
      (by rwa [iSup_bool_eq]) fun b ↦ ?_⟩
  cases b
  · exact morphismRestrict_of_isPullback h₂ hf₂
  · exact morphismRestrict_of_isPullback h₁ hf₁

/-- A property local on the target passes from the restriction over `U` to the restriction
over every open `V ≤ U`. -/
theorem IsZariskiLocalAtTarget.restrict_of_le (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {f : X ⟶ Y} {U V : Y.Opens} (h : P (f ∣_ U)) (hVU : V ≤ U) :
    P (f ∣_ V) :=
  (P.arrow_mk_iso_iff (morphismRestrictRestrictOfLE f hVU)).mp
    (IsZariskiLocalAtTarget.restrict h _)

/-- A property local on the target that holds for the restrictions of `f` over a family of opens
holds for the restriction of `f` over their union. -/
theorem IsZariskiLocalAtTarget.restrict_iSup (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {f : X ⟶ Y} {ι : Sort*} {U : ι → Y.Opens}
    (h : ∀ i, P (f ∣_ U i)) : P (f ∣_ ⨆ i, U i) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  exact ⟨_, hi, (P.arrow_mk_iso_iff (morphismRestrictRestrictOfLE f (le_iSup U i))).mpr (h i)⟩

/-- A property local on the source passes from an open to any smaller open. -/
theorem IsZariskiLocalAtSource.ι_comp_of_le {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {f : X ⟶ Y} {U V : X.Opens} (h : P (U.ι ≫ f)) (hVU : V ≤ U) :
    P (V.ι ≫ f) := by
  rw [← X.homOfLE_ι hVU, Category.assoc]
  exact IsZariskiLocalAtSource.comp h _

/-- A property local on the source holds for a morphism if every point of its source has an
open neighbourhood on which it holds. -/
theorem IsZariskiLocalAtSource.of_forall_exists_ι_comp {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {f : X ⟶ Y} (H : ∀ x, ∃ U : X.Opens, x ∈ U ∧ P (U.ι ≫ f)) :
    P f := by
  choose U hxU hU using H
  exact of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) hU

/-- A property local on the source holds for a morphism out of a binary coproduct when it holds
for its restrictions to both summands. -/
theorem IsZariskiLocalAtSource.coprodDesc {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {A B : Scheme.{u}} {f : A ⟶ Y} {g : B ⟶ Y} (hf : P f) (hg : P g) :
    P (Limits.coprod.desc f g) :=
  of_openCover (coprodOpenCover.{u, u} A B) fun i ↦ by
    rcases i with ⟨⟩ | ⟨⟩ <;> simpa [coprodOpenCover]

section

open CategoryTheory.Limits

universe v

variable {R U V : Scheme.{u}} (t : R ⟶ V) (s : R ⟶ U) {σ : Type v} [Small.{u} σ]
  (W : σ → Scheme.{u})
  (g : ∀ i, W i ⟶ U)

/-- If a property local on the source holds for every `pullback.snd (g i) s ≫ t`, it holds for
`pullback.snd (Sigma.desc g) s ≫ t`, the map to `V` from the pullback of the coproduct along `s`.

Adapted from Claude’s `EtaleSliceScheme.lean` (Apache-2.0) in Paul-Lez/GromovWitten at
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`. -/
theorem IsZariskiLocalAtSource.pullback_snd_sigmaDesc_comp (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] (h : ∀ i, P (pullback.snd (g i) s ≫ t)) :
    P (pullback.snd (Sigma.desc g) s ≫ t) := by
  refine IsZariskiLocalAtSource.of_openCover
    ((sigmaOpenCover W).pullback₁ (pullback.fst (Sigma.desc g) s)) fun (i : σ) ↦ ?_
  -- The pulled-back cover retains the index type σ by definition. Its component map
  -- is the first projection over Sigma.ι. Rewriting the dependent cover projections
  -- separately fails because their index types agree only after unfolding the cover.
  change P (pullback.fst (pullback.fst (Sigma.desc g) s) (Sigma.ι W i) ≫
    pullback.snd (Sigma.desc g) s ≫ t)
  have hi : IsPullback (pullback.snd (pullback.fst (Sigma.desc g) s) (Sigma.ι W i))
      (pullback.fst (pullback.fst (Sigma.desc g) s) (Sigma.ι W i) ≫
        pullback.snd (Sigma.desc g) s) (g i) s := by
    have h := (IsPullback.of_hasPullback (pullback.fst (Sigma.desc g) s)
      (Sigma.ι W i)).flip.paste_vert (IsPullback.of_hasPullback (Sigma.desc g) s)
    rwa [Sigma.ι_comp_desc] at h
  have key := hi.isoPullback_hom_snd
  rw [← Category.assoc, ← key, Category.assoc]
  exact (P.cancel_left_of_respectsIso _ _).2 (h i)

end

/-- Restricting a morphism to an open contained in its image gives a surjective morphism. -/
theorem Scheme.Hom.surjective_morphismRestrict_of_subset_range {V : Y.Opens}
    (hV : (V : Set Y) ⊆ Set.range f) : Surjective (f ∣_ V) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hV y.property
  exact ⟨⟨z, (Scheme.Hom.mem_preimage _).mpr (hz ▸ y.property)⟩,
    Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hz)⟩

/-- An open immersion `f` restricts to an isomorphism over every open `V` contained in its
range. -/
theorem Scheme.Hom.isIso_morphismRestrict_of_le_opensRange [IsOpenImmersion f] {V : Y.Opens}
    (hV : V ≤ f.opensRange) : IsIso (f ∣_ V) :=
  (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨inferInstance, f.surjective_morphismRestrict_of_subset_range hV⟩

/-- Restricting `f` over an open `U` of the target, with source the open `V = f ⁻¹ᵁ U` (up to a
propositional equality), gives a pullback of `f` along the inclusion of `U`. -/
theorem Scheme.Hom.isPullback_resLE_of_eq (U : Y.Opens) {V : X.Opens} (h : V = f ⁻¹ᵁ U) :
    IsPullback (f.resLE U V h.le) V.ι U.ι f := by
  subst h
  simpa [Scheme.Hom.resLE_eq_morphismRestrict] using isPullback_morphismRestrict f U


/-- Restricting a universally closed morphism that is injective on points to an open of
its source gives a cartesian square over the fibre-containment open. -/
theorem Scheme.Hom.isPullback_resLE_fiberSubsetOpen [UniversallyClosed f]
    (hf : Function.Injective f) (V : X.Opens) :
    IsPullback (f.resLE (f.fiberSubsetOpen V) V
      (f.preimage_fiberSubsetOpen_of_injective hf V).ge)
      V.ι (f.fiberSubsetOpen V).ι f :=
  f.isPullback_resLE_of_eq _ (f.preimage_fiberSubsetOpen_of_injective hf V).symm

/-- The restriction of a closed immersion to the fibre-containment open is a closed immersion. -/
instance Scheme.Hom.isClosedImmersion_resLE_fiberSubsetOpen [IsClosedImmersion f] (V : X.Opens) :
    IsClosedImmersion (f.resLE (f.fiberSubsetOpen V) V
      (f.preimage_fiberSubsetOpen_of_injective f.isClosedEmbedding.injective V).ge) :=
  MorphismProperty.of_isPullback
    (f.isPullback_resLE_fiberSubsetOpen f.isClosedEmbedding.injective V).flip inferInstance

/-- Restricting the source of a commutative square to an open and its preimage gives
another commutative square. -/
theorem _root_.CategoryTheory.CommSq.restrictSource
    {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}
    {g' : X' ⟶ X} (H : CommSq g' f' f g) (V : X.Opens) :
    CommSq (g'.resLE V (g' ⁻¹ᵁ V) le_rfl) ((g' ⁻¹ᵁ V).ι ≫ f') (V.ι ≫ f) g :=
  (g'.isPullback_resLE_of_eq V rfl).toCommSq.vert_comp H

/-- A Cartesian square remains Cartesian after restricting its source to an open and
its preimage. -/
theorem _root_.CategoryTheory.IsPullback.restrictSource
    {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}
    {g' : X' ⟶ X} (H : IsPullback g' f' f g) (V : X.Opens) :
    IsPullback (g'.resLE V (g' ⁻¹ᵁ V) le_rfl) ((g' ⁻¹ᵁ V).ι ≫ f') (V.ι ≫ f) g :=
  (g'.isPullback_resLE_of_eq V rfl).paste_vert H

/-- Let `U` be an open of the target of `f : X ⟶ Y` and `r : T ⟶ U` a morphism. The base change
of `r` along the restriction `f ⁻¹ᵁ U ⟶ U` of `f` maps into `T` with image the part of `T` over
the range of `f`. -/
theorem Scheme.Hom.range_pullbackFst_resLE {T : Scheme.{u}} (U : Y.Opens) (r : T ⟶ U.toScheme) :
    Set.range (Limits.pullback.fst r (f.resLE U (f ⁻¹ᵁ U) le_rfl)) =
      (r ≫ U.ι) ⁻¹' Set.range f := by
  set g := f.resLE U (f ⁻¹ᵁ U) le_rfl
  have hg (o : (f ⁻¹ᵁ U).toScheme) : U.ι (g o) = f ((f ⁻¹ᵁ U).ι o) := by
    rw [← Scheme.Hom.comp_apply, f.resLE_comp_ι, Scheme.Hom.comp_apply]
  ext v
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, Set.mem_preimage, Scheme.Hom.comp_apply]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨o, ho⟩
    rw [← ho, hg]
    exact ⟨_, rfl⟩
  · obtain ⟨x, hx⟩ := hv
    have hxO : x ∈ f ⁻¹ᵁ U := by
      rw [Scheme.Hom.mem_preimage, hx]
      exact (r v).property
    exact ⟨(⟨x, hxO⟩ : (f ⁻¹ᵁ U).toScheme), U.ι.isOpenEmbedding.injective ((hg _).trans hx)⟩

/-- For opens `V ≤ U` of the target, restricting `f` over `V` is the pullback of restricting it
over `U` along the inclusion `V ⟶ U`. -/
theorem Scheme.Hom.isPullback_morphismRestrict_homOfLE {U V : Y.Opens} (hVU : V ≤ U) :
    IsPullback (X.homOfLE (f.preimage_mono hVU)) (f ∣_ V) (f ∣_ U) (Y.homOfLE hVU) := by
  -- Paste onto the pullback square of `f ∣_ U` over `U.ι`.
  refine (IsPullback.of_bot ?_ (morphismRestrict_homOfLE f V U hVU)
    (isPullback_morphismRestrict f U)).flip
  rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  exact isPullback_morphismRestrict f V

/-- Over an affine open `U` of the target, the restriction of `f` to `f ⁻¹ᵁ U`, viewed as a
morphism to `Spec Γ(Y, U)` through `hU.isoSpec`, is the base change of `f` along
`hU.fromSpec : Spec Γ(Y, U) ⟶ Y`. -/
theorem IsAffineOpen.isPullback_morphismRestrict_isoSpec {U : Y.Opens} (hU : IsAffineOpen U) :
    IsPullback (f ⁻¹ᵁ U).ι (f ∣_ U ≫ hU.isoSpec.hom) f hU.fromSpec := by
  have H := (isPullback_morphismRestrict f U).flip.paste_vert
    (IsPullback.of_vert_isIso (fst := U.ι) (snd := hU.isoSpec.hom) (f := 𝟙 Y)
      (g := hU.fromSpec) ⟨by simp [hU.isoSpec_hom_fromSpec]⟩)
  rwa [Category.comp_id] at H

/-- The preimage of an open `U` of `X` under the first projection `pr : X ×_Y T ⟶ X` is the base
change of `U` along `t : T ⟶ Y`: the square with `pr ∣_ U`, the inclusion of `pr⁻¹(U)` followed by
the second projection, the inclusion of `U` followed by `f`, and `t` is a pullback square. -/
theorem Scheme.Hom.isPullback_pullback_fst_preimage (U : X.Opens) {T : Scheme.{u}}
    (t : T ⟶ Y) :
    IsPullback (Limits.pullback.fst f t ∣_ U)
      ((Limits.pullback.fst f t ⁻¹ᵁ U).ι ≫ Limits.pullback.snd f t) (U.ι ≫ f) t :=
  (isPullback_morphismRestrict _ U).paste_vert (.of_hasPullback f t)

/-- A property respecting isomorphisms that holds for the restriction of `f ≫ e.hom` over a
dense open, for an isomorphism of targets `e`, holds for the restriction of `f` over the preimage
of that open, which is dense. -/
theorem Scheme.Hom.exists_dense_open_of_comp_iso (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {Z : Scheme.{u}} (e : Y ≅ Z)
    (h : ∃ U : Z.Opens, Dense (U : Set Z) ∧ P ((f ≫ e.hom) ∣_ U)) :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ P (f ∣_ U) := by
  obtain ⟨U, hU, hP⟩ := h
  refine ⟨e.hom ⁻¹ᵁ U, hU.preimage e.hom.homeomorph.isOpenMap, ?_⟩
  rw [morphismRestrict_comp] at hP
  exact (P.cancel_right_of_respectsIso _ _).mp hP

/-- If the range of an open immersion `ι` contains `f ⁻¹ᵁ V` and `(ι ≫ f) ∣_ V` is an
isomorphism, then so is `f ∣_ V`: over `V`, the morphism `f` is `ι ≫ f` up to an isomorphism. -/
theorem Scheme.Hom.isIso_morphismRestrict_of_isIso_comp {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IsOpenImmersion ι] {V : Y.Opens} (hV : f ⁻¹ᵁ V ≤ ι.opensRange)
    (h : IsIso ((ι ≫ f) ∣_ V)) : IsIso (f ∣_ V) := by
  have : IsIso (ι ∣_ f ⁻¹ᵁ V) := ι.isIso_morphismRestrict_of_le_opensRange hV
  rw [morphismRestrict_comp] at h
  -- `h` is passed explicitly: the source of the composite in its type is written
  -- `(ι ≫ f) ⁻¹ᵁ V` rather than `ι ⁻¹ᵁ f ⁻¹ᵁ V`, which instance search does not unfold.
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (ι ∣_ f ⁻¹ᵁ V) (f ∣_ V) _ h

/-- If `φ : S' ⟶ Y` is an isomorphism over `U`, then the projection `X ×_Y S' ⟶ X` is an
isomorphism over `f⁻¹(U)`: it is the base change of `φ⁻¹(U) ≅ U` along `f⁻¹(U) ⟶ U`. -/
theorem Scheme.Hom.isIso_pullbackFst_morphismRestrict {S' : Scheme.{u}} (φ : S' ⟶ Y)
    {U : Y.Opens} (hU : IsIso (φ ∣_ U)) : IsIso (Limits.pullback.fst f φ ∣_ (f ⁻¹ᵁ U)) :=
  ((IsPullback.of_hasPullback f φ).flip.restrictTarget (le_refl (f ⁻¹ᵁ U))).isIso_snd_of_isIso hU

/-- **Isomorphisms over an open along a base change.** Let `g : Y ⟶ T` be the base change of
`p : Y₀ ⟶ B` along `t : T ⟶ B`, and let `W` be an open of `B`. Then `g` is an isomorphism over
`t⁻¹ W` exactly when the base change along `t` of the restriction `p ∣_ W : p⁻¹ W ⟶ W` is an
isomorphism. This is the form in which isomorphisms over an open descend along limits
(`CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap`). -/
theorem _root_.CategoryTheory.IsPullback.isIso_morphismRestrict_iff_isIso_pullbackMap
    {Y Y₀ T B : Scheme.{u}} {a : Y ⟶ Y₀} {g : Y ⟶ T} {p : Y₀ ⟶ B} {t : T ⟶ B}
    (h : IsPullback a g p t) (W : B.Opens) :
    IsIso (g ∣_ t ⁻¹ᵁ W) ↔ IsIso (Limits.pullback.map t ((p ⁻¹ᵁ W).ι ≫ p) t W.ι (𝟙 _) (p ∣_ W)
      (𝟙 _) (by simp) (by simp)) := by
  -- Both are base changes of `p ∣_ W`: the first along `t ∣_ W : t⁻¹ W ⟶ W`, the second along
  -- `T ×_B W ⟶ W`, and the two bases are identified over `W` by `pullbackRestrictIsoRestrict`.
  have h₁ := h.restrictTarget (le_refl (t ⁻¹ᵁ W))
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at h₁
  have h₂ := (Limits.isPullback_mapSnd_snd (p ∣_ W) W.ι (morphismRestrict_ι p W) t).flip
  rw [Limits.pullback.mapSnd_def] at h₂
  constructor
  · intro
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict t W] at h₂
    exact (h₂.of_right' h₁).isIso_snd_of_isIso
  · intro
    -- `t ∣_ W` is by definition this composite.
    rw [show t ∣_ W = (pullbackRestrictIsoRestrict t W).inv ≫ Limits.pullback.snd t W.ι from rfl]
      at h₁
    exact (h₁.of_right' h₂).isIso_snd_of_isIso

/-- If `f⁻¹(U)` is all of `X` and `φ : S' ⟶ Y` is an isomorphism over `U`, then the projection
`X ×_Y S' ⟶ X` is an isomorphism. -/
theorem Scheme.Hom.isIso_pullbackFst_of_preimage_eq_top {S' : Scheme.{u}} (φ : S' ⟶ Y)
    {U : Y.Opens} (h : f ⁻¹ᵁ U = ⊤) (hU : IsIso (φ ∣_ U)) : IsIso (Limits.pullback.fst f φ) := by
  have := f.isIso_pullbackFst_morphismRestrict φ hU
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun _ : Unit ↦ f ⁻¹ᵁ U) (by simp [h]) fun _ ↦ this

/-- If the restriction of `f` over `U` is an isomorphism, every point in `U` has a
unique preimage in the whole source of `f`. -/
theorem Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict (U : Y.Opens)
    [IsIso (f ∣_ U)] {x : Y} (hx : x ∈ U) : ∃! y : X, f y = x := by
  have hf : Function.Bijective (f ∣_ U) := by
    simpa only [Scheme.coe_homeoOfIso, asIso_hom] using
      (Scheme.homeoOfIso (asIso (f ∣_ U))).bijective
  obtain ⟨y, hy, huniq⟩ := hf.existsUnique ⟨x, hx⟩
  refine ⟨y.val, (morphismRestrict_base_coe f U y).symm.trans (congrArg Subtype.val hy),
    fun z hz ↦ ?_⟩
  have hzU : z ∈ f ⁻¹ᵁ U := (Scheme.Hom.mem_preimage f).mpr (hz.symm ▸ hx)
  have hz' : (f ∣_ U) ⟨z, hzU⟩ = ⟨x, hx⟩ :=
    Subtype.ext ((morphismRestrict_base_coe f U ⟨z, hzU⟩).trans hz)
  exact congrArg Subtype.val (huniq ⟨z, hzU⟩ hz')

/-- Let `V ⊆ f⁻¹ U` with `U` and `V` affine, and let `P` be a morphism property attached to the
ring-hom property `Q`. Then `P` holds for the restriction `V ⟶ U` of `f` iff `Q` holds for
`f.appLE U V : Γ(Y, U) ⟶ Γ(X, V)`. -/
theorem HasRingHomProperty.resLE_iff (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    {f : X ⟶ Y} {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) : P (f.resLE U V hVU) ↔ Q (f.appLE U V hVU).hom := by
  have : IsAffine U := hU
  have : IsAffine V := hV
  rw [HasRingHomProperty.iff_of_isAffine (P := P)]
  exact (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso f U V hVU)

/-- A square of open immersions identifying the source with the full inverse image
of the target open identifies its top arrow with the restriction of the bottom arrow. -/
noncomputable def Scheme.Hom.morphismRestrictArrowIso {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) {i : U ⟶ X} {j : V ⟶ Y} (g : U ⟶ V)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (he : f ⁻¹ᵁ j.opensRange = i.opensRange) :
    Arrow.mk (f ∣_ j.opensRange) ≅ Arrow.mk g := by
  have hi : Set.range (f ⁻¹ᵁ j.opensRange).ι = Set.range i := by
    rw [Scheme.Opens.range_ι, he]
    rfl
  have hj : Set.range j.opensRange.ι = Set.range j := by
    rw [Scheme.Opens.range_ι]
    rfl
  refine Arrow.isoMk' (f ∣_ j.opensRange) g
    (IsOpenImmersion.isoOfRangeEq (f ⁻¹ᵁ j.opensRange).ι i hi)
    (IsOpenImmersion.isoOfRangeEq j.opensRange.ι j hj) ?_
  rw [← cancel_mono j, Category.assoc, Category.assoc, ← h,
    IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι]


/-- The source isomorphism identifying a restriction with an open square respects its inclusion. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.morphismRestrictArrowIso_hom_left_comp {U V : Scheme.{u}}
    {i : U ⟶ X} {j : V ⟶ Y} (g : U ⟶ V) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (he : f ⁻¹ᵁ j.opensRange = i.opensRange) :
    (f.morphismRestrictArrowIso g h he).hom.left ≫ i = (f ⁻¹ᵁ j.opensRange).ι := by
  simp [morphismRestrictArrowIso, Arrow.isoMk']

/-- The target isomorphism identifying a restriction with an open square respects its inclusion. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.morphismRestrictArrowIso_hom_right_comp {U V : Scheme.{u}}
    {i : U ⟶ X} {j : V ⟶ Y} (g : U ⟶ V) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (he : f ⁻¹ᵁ j.opensRange = i.opensRange) :
    (f.morphismRestrictArrowIso g h he).hom.right ≫ j = j.opensRange.ι := by
  simp [morphismRestrictArrowIso, Arrow.isoMk']

/-- The inverse image of an affine open is a scheme over the spectrum of its base ring. -/
@[instance_reducible]
noncomputable def Scheme.Hom.preimageOverAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) :=
  ⟨(f ∣_ U) ≫ hU.isoSpec.hom⟩

/-- The affine-coordinate structure map expressed through `resLE` on the full inverse image. -/
lemma Scheme.Hom.preimageOverAffineOpen_over_eq_resLE_comp_isoSpec_hom {X S : Scheme.{u}}
    (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) :
    letI := f.preimageOverAffineOpen hU
    (f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom := by
  rw [f.resLE_eq_morphismRestrict]
  rfl

/-- The structure map of the inverse image of an affine open in affine coordinates. -/
@[simp]
lemma Scheme.Hom.preimageOverAffineOpen_over {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) :
    letI := f.preimageOverAffineOpen hU
    (f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)) =
      (f ∣_ U) ≫ hU.isoSpec.hom := (rfl)

/-- The affine-coordinate structure morphism inherits every isomorphism-invariant morphism
property of the restriction to the affine open. -/
theorem Scheme.Hom.property_preimageOverAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (h : P (f ∣_ U)) :
    letI := f.preimageOverAffineOpen hU
    P ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) := by
  rw [f.preimageOverAffineOpen_over hU, P.cancel_right_of_respectsIso]
  exact h


end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Limits

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V)

/-- The inclusion of the restricted source into the ambient source after base change. -/
noncomputable def resLEPullbackMap (W : Over V.toScheme) :
    pullback W.hom (f.resLE V U h) ⟶ pullback (W.hom ≫ V.ι) f :=
  pullback.map _ _ _ _ (𝟙 _) U.ι V.ι (by simp) (by simp [Scheme.Hom.resLE_comp_ι])

/-- The base change of the restriction preserves the projection to the test scheme. -/
@[simp, reassoc (attr := simp)]
lemma resLEPullbackMap_fst (W : Over V.toScheme) :
    resLEPullbackMap f h W ≫ pullback.fst (W.hom ≫ V.ι) f =
      pullback.fst W.hom (f.resLE V U h) := by
  simp [resLEPullbackMap, pullback.map]

/-- The projection to the ambient source factors through the chosen open. -/
@[simp, reassoc (attr := simp)]
lemma resLEPullbackMap_snd (W : Over V.toScheme) :
    resLEPullbackMap f h W ≫ pullback.snd (W.hom ≫ V.ι) f =
      pullback.snd W.hom (f.resLE V U h) ≫ U.ι := by
  simp [resLEPullbackMap, pullback.map]

/-- The comparison map is the pullback of the inclusion of the source open. -/
lemma isPullback_resLEPullbackMap (W : Over V.toScheme) :
    IsPullback (pullback.snd W.hom (f.resLE V U h)) (resLEPullbackMap f h W) U.ι
      (pullback.snd ((Over.map V.ι).obj W).hom f) := by
  have H : IsPullback (pullback.fst W.hom (f.resLE V U h))
      (pullback.snd W.hom (f.resLE V U h)) (W.hom ≫ V.ι) (U.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι f h, ← Category.comp_id (pullback.fst W.hom _)]
    exact (IsPullback.of_hasPullback W.hom (f.resLE V U h)).paste_horiz
      (IsPullback.of_horiz_isIso_mono ⟨by simp⟩)
  rw [← resLEPullbackMap_fst f h W] at H
  exact (IsPullback.of_right H (resLEPullbackMap_snd f h W)
    (IsPullback.of_hasPullback (W.hom ≫ V.ι) f)).flip

/-- Base change makes the inclusion of the restricted source an open immersion. -/
instance (W : Over V.toScheme) : IsOpenImmersion (resLEPullbackMap f h W) :=
  MorphismProperty.of_isPullback (isPullback_resLEPullbackMap f h W) inferInstance

/-- The base-changed inclusion has image the inverse image of the chosen open of the source. -/
lemma range_resLEPullbackMap (W : Over V.toScheme) :
    Set.range (resLEPullbackMap f h W) =
      pullback.snd (W.hom ≫ V.ι) f ⁻¹' (U : Set X) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, resLEPullbackMap_snd,
      Scheme.Hom.comp_apply, ← Scheme.Opens.range_ι U]
    exact ⟨_, rfl⟩
  · intro hz
    rw [Set.mem_preimage, ← Scheme.Opens.range_ι U] at hz
    obtain ⟨u, hu⟩ := hz
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_resLEPullbackMap f h W) u z hu
    exact ⟨y, hy⟩

/-- The comparison maps form a pullback square under change of the test scheme. -/
lemma isPullback_resLEPullbackMap_naturality {W W' : Over V.toScheme} (a : W' ⟶ W) :
    IsPullback ((Over.pullback (f.resLE V U h)).map a).left (resLEPullbackMap f h W')
      (resLEPullbackMap f h W) ((Over.pullback f).map ((Over.map V.ι).map a)).left := by
  refine (IsPullback.of_bot ?_ ?_ (isPullback_resLEPullbackMap f h W).flip).flip
  · simpa only [Over.pullback_map_left, pullback.lift_snd] using
      (isPullback_resLEPullbackMap f h W').flip
  · apply pullback.hom_ext <;> simp [resLEPullbackMap, Over.pullback_map_left, pullback.map]

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over

open AlgebraicGeometry

variable {S : Scheme.{u}} {V : S.Opens}

/-- A slice object whose structure map lands in an open lifts to the slice over that open. -/
noncomputable def liftToOpen (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    Over V.toScheme :=
  Over.mk (IsOpenImmersion.lift V.ι W.hom (by simpa only [Scheme.Opens.range_ι] using hW))

/-- Lifting a slice object to an open leaves its underlying scheme unchanged. -/
@[simp]
lemma liftToOpen_left (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpen hW).left = W.left := by
  simp [liftToOpen]

/-- The lifted structure map factors the original structure map through the open. -/
@[reassoc (attr := simp)]
lemma liftToOpen_hom_ι (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpen hW).hom ≫ V.ι = eqToHom (W.liftToOpen_left hW) ≫ W.hom := by
  -- Unfold the lift so that the equality of underlying schemes is reflexive.
  change IsOpenImmersion.lift V.ι W.hom _ ≫ V.ι = 𝟙 W.left ≫ W.hom
  rw [IsOpenImmersion.lift_fac, Category.id_comp]

/-- Composing the lifted structure map with the open inclusion recovers the slice object. -/
noncomputable def liftToOpenIso (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (Over.map V.ι).obj (W.liftToOpen hW) ≅ W :=
  Over.isoMk (eqToIso (W.liftToOpen_left hW)) (by simp)

/-- The lift isomorphism is the identity on the underlying scheme. -/
@[simp]
lemma liftToOpenIso_hom_left (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpenIso hW).hom.left = eqToHom (W.liftToOpen_left hW) := by
  unfold liftToOpenIso
  exact (Over.isoMk_hom_left _ _).trans (eqToIso.hom _)

/-- The inverse lift isomorphism also fixes the underlying scheme. -/
@[simp]
lemma liftToOpenIso_inv_left (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpenIso hW).inv.left = eqToHom (W.liftToOpen_left hW).symm := by
  unfold liftToOpenIso
  exact (Over.isoMk_inv_left _ _).trans (eqToIso.inv _)

/-- An arrow into an object over the open lifts through the open on the same underlying map. -/
noncomputable def liftToOpenHom {W : Over S} (hW : Set.range W.hom ⊆ (V : Set S))
    {Y : Over V.toScheme} (b : W ⟶ (Over.map V.ι).obj Y) : W.liftToOpen hW ⟶ Y :=
  Over.homMk (eqToHom (W.liftToOpen_left hW) ≫ b.left) (by
    rw [← cancel_mono V.ι, liftToOpen_hom_ι]
    simp only [Category.assoc, ← Over.map_obj_hom, Over.w])

/-- The canonical lift preserves the underlying morphism of schemes. -/
@[simp]
lemma liftToOpenHom_left {W : Over S} (hW : Set.range W.hom ⊆ (V : Set S))
    {Y : Over V.toScheme} (b : W ⟶ (Over.map V.ι).obj Y) :
    (liftToOpenHom hW b).left = eqToHom (W.liftToOpen_left hW) ≫ b.left := by
  simp [liftToOpenHom]

/-- The canonical lift agrees with the original arrow after composing with the open inclusion. -/
lemma map_liftToOpenHom {W : Over S} (hW : Set.range W.hom ⊆ (V : Set S))
    {Y : Over V.toScheme} (b : W ⟶ (Over.map V.ι).obj Y) :
    (Over.map V.ι).map (liftToOpenHom hW b) = (W.liftToOpenIso hW).hom ≫ b := by
  apply Over.OverMorphism.ext
  simp

/-- The structure map of any object mapping to a slice object over the open lands in that open. -/
lemma range_hom_subset_of_hom_map_open {W : Over S} {Y : Over V.toScheme}
    (b : W ⟶ (Over.map V.ι).obj Y) : Set.range W.hom ⊆ (V : Set S) := by
  rw [← Over.w b, Over.map_obj_hom, ← Scheme.Opens.range_ι, ← Category.assoc]
  rintro _ ⟨w, rfl⟩
  exact ⟨(b.left ≫ Y.hom) w, (Scheme.Hom.comp_apply _ _ _).symm⟩

end CategoryTheory.Over

namespace CategoryTheory

open AlgebraicGeometry

variable {Z Y T : Scheme.{u}} {U : T.Opens} {j : Z ⟶ Y} {g : Z ⟶ U} {f : Y ⟶ T}

/-- In a commutative square over the inclusion of an open `U`, the top morphism `j` maps all of
its source into `f ⁻¹ᵁ U`. -/
theorem CommSq.top_le_preimage_preimage (h : CommSq j g f U.ι) : ⊤ ≤ j ⁻¹ᵁ f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact (Scheme.Hom.preimage_top g).ge

/-- In a commutative square over the inclusion of an open `U`, pulling a function on `U` back to
the source along `g` is pulling it back along `f` to `f ⁻¹ᵁ U` and then along `j`. -/
theorem CommSq.appLE_app_topIso_hom (h : CommSq j g f U.ι) (r : Γ(U, ⊤)) :
    j.appLE (f ⁻¹ᵁ U) ⊤ h.top_le_preimage_preimage (f.app U (U.topIso.hom r)) = g.appTop r := by
  have hι : U.ι.appLE U ⊤ U.ι_preimage_self.ge (U.topIso.hom r) = r := by
    rw [← CommRingCat.comp_apply]
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    exact congr($((T.presheaf.map_comp _ _).symm.trans (T.presheaf.map_id _)) r)
  rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.congr_appLE _ h.w _ _ _
      (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; exact le_rfl),
    ← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ U.ι_preimage_self.ge (Scheme.Hom.preimage_top _).ge,
    CommRingCat.comp_apply, hι]
  exact congr($((Scheme.Hom.app_eq_appLE _).symm) r)

/-- In a pullback square of the inclusion of an open `U` along `f`, pullback of functions along
the top morphism `j` is an isomorphism `Γ(Y, f ⁻¹ᵁ U) ≅ Γ(Z, ⊤)`. -/
theorem IsPullback.isIso_appLE (h : IsPullback j g f U.ι) :
    IsIso (j.appLE (f ⁻¹ᵁ U) ⊤ h.toCommSq.top_le_preimage_preimage) := by
  -- Through the pullback square of `f ∣_ U`, `j` is an isomorphism onto `f ⁻¹ᵁ U` followed by
  -- the inclusion of this open, on whose sections over `f ⁻¹ᵁ U` pullback is an isomorphism.
  let e := h.isoIsPullback _ _ (isPullback_morphismRestrict f U).flip
  have he : e.hom ≫ (f ⁻¹ᵁ U).ι = j := h.isoIsPullback_hom_fst _ _ _
  have h2 := Scheme.Hom.appLE_comp_appLE e.hom (f ⁻¹ᵁ U).ι (f ⁻¹ᵁ U) ⊤ ⊤
    (f ⁻¹ᵁ U).ι_preimage_self.ge le_top
  simp only [he] at h2
  rw [← h2]
  have : IsIso (e.hom.appLE ⊤ ⊤ le_top) :=
    (Scheme.Hom.appLE_congr _ le_rfl rfl e.hom.preimage_top fun φ ↦ IsIso φ).mp
      (by rw [Scheme.Hom.appLE_eq_app]; infer_instance)
  infer_instance

end CategoryTheory
