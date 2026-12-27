/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Functoriality of the relative normalization

For quasi-compact quasi-separated morphisms `f : Y ⟶ J` and `g : Y' ⟶ J`, a morphism
`φ : Y ⟶ Y'` over `J` induces a morphism
`f.normalizationMap g φ hφ : f.normalization ⟶ g.normalization` of relative normalizations over
`J`, compatible with the canonical morphisms from `Y` and `Y'`.

When `f` is an open immersion, the normalization of `J` in `Y` does not change `Y`: since
normalization commutes with smooth base change (Mathlib's `Scheme.Hom.normalizationPullback`), the
part of `f.normalization` over the open image of `f` is the normalization of `Y` in itself, which is
`Y`. This is how normalizing a scheme in a dense open subscheme leaves that open alone.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.normalizationMap`: the morphism of relative normalizations
  induced by a morphism of sources over a common target.

## Main results

* `AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization`: the induced morphism lies
  over `J`.
* `AlgebraicGeometry.Scheme.Hom.toNormalization_normalizationMap`: the induced morphism is
  compatible with the canonical morphisms from the sources.
* `AlgebraicGeometry.Scheme.Hom.normalizationMap_id` and
  `AlgebraicGeometry.Scheme.Hom.normalizationMap_comp`: the construction preserves identities and
  composition.
* `AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_fromNormalization`: relative
  normalization of a scheme-theoretically dominant morphism is scheme-theoretically dominant.
* `AlgebraicGeometry.Scheme.Hom.surjectiveOnStalks_toNormalization`: if `f` is surjective on
  stalks, then so is the canonical morphism from its source to the relative normalization.
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_isIso`: relative normalization along an
  isomorphism is trivial.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_toNormalization_comp_eq`: the universal property of the
  relative normalization for morphisms to schemes integral over a base `P` of `J`.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isIso_fromNormalization`: if `J` is its own
  normalization in `Y`, morphisms from `Y` over `P` to a scheme integral over `P` extend uniquely
  to `J`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_toNormalization`: over the image of an open immersion
  `f : Y ⟶ J`, the normalization of `J` in `Y` is `Y`.
* `AlgebraicGeometry.Scheme.Hom.isIso_pullbackSnd_fromNormalization_of_isIso`: when relative
  normalization after flat base change is trivial, so is the pullback of the normalization.
* `AlgebraicGeometry.Scheme.Hom.canonicallyOverNormalization`: the relative normalization of
  `f : Y ⟶ J` lies canonically over `J` through `f.fromNormalization`.
* `AlgebraicGeometry.Scheme.Hom.isDominant_fromNormalization`: relative normalization of a dominant
  morphism is dominant, hence surjective.

## References

* The Stacks Project, Tag 035H (relative normalization) and Lemma 29.53.5 (03GV) (normalization
  commutes with smooth base change).
-/

public section

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Limits

universe u

variable {Y Y' J : Scheme.{u}} (f : Y ⟶ J) [QuasiCompact f] [QuasiSeparated f]
  (g : Y' ⟶ J) [QuasiCompact g] [QuasiSeparated g]

/-- A morphism `φ : Y ⟶ Y'` over `J` induces a morphism `f.normalization ⟶ g.normalization` of
relative normalizations over `J`. -/
@[stacks 035J "existence, over a common base"]
noncomputable def normalizationMap (φ : Y ⟶ Y') (hφ : φ ≫ g = f) :
    f.normalization ⟶ g.normalization :=
  f.normalizationDesc (φ ≫ g.toNormalization) g.fromNormalization (by simp [hφ])
  deriving IsIntegralHom

/-- The morphism of relative normalizations induced by `φ` lies over `J`. -/
@[reassoc (attr := simp)]
theorem normalizationMap_fromNormalization (φ : Y ⟶ Y') (hφ : φ ≫ g = f) :
    f.normalizationMap g φ hφ ≫ g.fromNormalization = f.fromNormalization := by
  simp [normalizationMap]

/-- The morphism of relative normalizations induced by `φ` is compatible with the canonical
morphisms from `Y` and `Y'`. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationMap (φ : Y ⟶ Y') (hφ : φ ≫ g = f) :
    f.toNormalization ≫ f.normalizationMap g φ hφ = φ ≫ g.toNormalization := by
  simp [normalizationMap]

/-- The identity of `Y` induces the identity of `f.normalization`. -/
@[simp]
theorem normalizationMap_id : f.normalizationMap f (𝟙 Y) (Category.id_comp f) = 𝟙 _ :=
  normalization.hom_ext f _ _ f.fromNormalization (by simp) (by simp) (by simp)

/-- The morphisms of relative normalizations induced by `φ` and then `ψ` compose to the one
induced by `φ ≫ ψ`. -/
@[reassoc (attr := simp)]
theorem normalizationMap_comp {Y'' : Scheme.{u}} (h : Y'' ⟶ J) [QuasiCompact h] [QuasiSeparated h]
    (φ : Y ⟶ Y') (hφ : φ ≫ g = f) (ψ : Y' ⟶ Y'') (hψ : ψ ≫ h = g) :
    f.normalizationMap g φ hφ ≫ g.normalizationMap h ψ hψ =
      f.normalizationMap h (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) :=
  normalization.hom_ext f _ _ h.fromNormalization (by simp) (by simp) (by simp)

/-- The relative normalization of `f : Y ⟶ J` lies canonically over `J` through
`f.fromNormalization`, hence over every `S` that `J` lies over. -/
@[simps! over]
noncomputable instance canonicallyOverNormalization : f.normalization.CanonicallyOver J where
  hom := f.fromNormalization

/-- The normalization morphism lies over the target. -/
instance isOver_fromNormalization : f.fromNormalization.IsOver J where
  comp_over := Category.comp_id _

/-- The morphism of relative normalizations induced by `φ` lies over `J`. -/
instance isOver_normalizationMap (φ : Y ⟶ Y') (hφ : φ ≫ g = f) :
    (f.normalizationMap g φ hφ).IsOver J where
  comp_over := f.normalizationMap_fromNormalization g φ hφ

/-- The canonical morphism from `Y` to its relative normalization is scheme-theoretically
dominant. -/
instance isSchemeTheoreticallyDominant_toNormalization :
    IsSchemeTheoreticallyDominant f.toNormalization :=
  ⟨f.ker_toNormalization⟩

/-- If `f : Y ⟶ J` is surjective on stalks, then so is the canonical morphism from `Y` to the
relative normalization of `J` in `Y`. -/
instance surjectiveOnStalks_toNormalization [SurjectiveOnStalks f] :
    SurjectiveOnStalks f.toNormalization := by
  have : SurjectiveOnStalks (f.toNormalization ≫ f.fromNormalization) := by
    rwa [toNormalization_fromNormalization]
  exact .of_comp _ f.fromNormalization

/-- The relative normalization of `J` along an isomorphism `f : Y ⟶ J` is `J` itself. -/
instance isIso_fromNormalization_of_isIso [IsIso f] : IsIso f.fromNormalization := by
  have : IsIso (f.toNormalization ≫ f.fromNormalization) := by
    rw [toNormalization_fromNormalization]
    infer_instance
  exact IsIso.of_isIso_comp_left f.toNormalization f.fromNormalization

/-- **Universal property of the relative normalization over a varying base.** Let `f : Y ⟶ J`, let
`t : T ⟶ P` be integral and `q : J ⟶ P` any morphism. A morphism `τ : Y ⟶ T` over `P` factors
uniquely through `f.toNormalization` by a morphism `f.normalization ⟶ T` over `P`. For `q = 𝟙 J`
the factorization is `f.normalizationDesc`. -/
theorem existsUnique_toNormalization_comp_eq {T P : Scheme.{u}} (t : T ⟶ P) [IsIntegralHom t]
    (q : J ⟶ P) (τ : Y ⟶ T) (hτ : τ ≫ t = f ≫ q) :
    ∃! β : f.normalization ⟶ T, β ≫ t = f.fromNormalization ≫ q ∧ f.toNormalization ≫ β = τ := by
  let e := f.normalizationDesc (pullback.lift τ f hτ) (pullback.snd t q)
    (pullback.lift_snd _ _ _).symm
  have he : e ≫ pullback.snd _ _ = f.fromNormalization := f.normalizationDesc_comp _ _ _
  refine ⟨e ≫ pullback.fst _ _, ⟨?_, by simp [e]⟩, fun β ⟨hβ, hβ'⟩ ↦ ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% he]
  · have key : pullback.lift β f.fromNormalization hβ = e := by
      refine normalization.hom_ext f _ _ (pullback.snd t q) ?_ (by simp) he
      apply pullback.hom_ext <;> simp [e, hβ']
    rw [← key, pullback.lift_fst]

/-- **Extension of morphisms to schemes integral over the base.** Let `f : Y ⟶ J` be such that `J`
is its own normalization in `Y`. Then a morphism from `Y` to a scheme `T` integral over `P`, lying
over a morphism `q : J ⟶ P`, extends uniquely to a morphism `J ⟶ T` over `q`. -/
theorem existsUnique_comp_eq_of_isIso_fromNormalization [IsIso f.fromNormalization]
    {T P : Scheme.{u}} (t : T ⟶ P) [IsIntegralHom t] (q : J ⟶ P) (τ : Y ⟶ T)
    (hτ : τ ≫ t = f ≫ q) : ∃! β : J ⟶ T, β ≫ t = q ∧ f ≫ β = τ := by
  obtain ⟨β, ⟨hβ, hβ'⟩, huniq⟩ := f.existsUnique_toNormalization_comp_eq t q τ hτ
  refine ⟨inv f.fromNormalization ≫ β, ⟨by simp [hβ], ?_⟩, fun γ ⟨hγ, hγ'⟩ ↦ ?_⟩
  · rw [← hβ', ← f.toNormalization_fromNormalization_assoc, IsIso.hom_inv_id_assoc]
  · rw [IsIso.eq_inv_comp]
    exact huniq _ ⟨by rw [Category.assoc, hγ], by simp [hγ']⟩

/-- Over the image of an open immersion `f : Y ⟶ J`, the relative normalization of `J` in `Y` is
`Y` itself: the square formed by `f.toNormalization`, `f.fromNormalization` and `f` is a pullback.
This is normalization commuting with the smooth base change along `f`, together with the fact that
the normalization of `Y` in itself, along the isomorphism `pullback.snd f f`, is trivial. -/
theorem isPullback_toNormalization [IsOpenImmersion f] :
    IsPullback f.toNormalization (𝟙 Y) f.fromNormalization f := by
  -- `f.normalizationPullback f` identifies `pullback f.fromNormalization f` with the normalization
  -- of `Y` along the isomorphism `pullback.snd f f`, which is an isomorphism onto `Y`.
  have : IsIso (f.normalizationPullback f ≫ pullback.snd f.fromNormalization f) := by
    rw [normalizationPullback_snd]
    infer_instance
  have := IsIso.of_isIso_comp_left (f.normalizationPullback f) (pullback.snd f.fromNormalization f)
  have h : inv (pullback.snd f.fromNormalization f) =
      pullback.lift f.toNormalization (𝟙 Y) (by simp) :=
    IsIso.inv_eq_of_inv_hom_id (pullback.lift_snd _ _ _)
  refine (IsPullback.of_hasPullback f.fromNormalization f).of_iso
    (asIso (pullback.snd f.fromNormalization f)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ (by simp) (by simp) (by simp)
  rw [asIso_hom, Iso.refl_hom, Category.comp_id, ← cancel_epi (inv (pullback.snd _ _)),
    IsIso.inv_hom_id_assoc, h, pullback.lift_fst]

/-- If the relative normalization after a flat base change is trivial, then the pullback of
the original normalization is trivial as well. -/
theorem isIso_pullbackSnd_fromNormalization_of_isIso {X Y S : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (g : S ⟶ Y) [Flat g]
    [IsIso (pullback.snd f g).fromNormalization] :
    IsIso (pullback.snd f.fromNormalization g) := by
  let m := (pullback.snd f g).toNormalization ≫ f.normalizationPullback g
  have sq : IsPullback (pullback.fst f g) m f.toNormalization
      (pullback.fst f.fromNormalization g) := by
    refine IsPullback.of_bot ?_ (by simp [m]) (IsPullback.of_hasPullback f.fromNormalization g)
    simpa [m] using IsPullback.of_hasPullback f g
  have : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback sq
  have := IsSchemeTheoreticallyDominant.of_comp (pullback.snd f g).toNormalization
    (f.normalizationPullback g)
  have : IsIso (f.normalizationPullback g ≫ pullback.snd f.fromNormalization g) := by
    rw [Hom.normalizationPullback_snd]
    infer_instance
  have := IsClosedImmersion.of_comp (f.normalizationPullback g) (pullback.snd f.fromNormalization g)
  have : IsIso (f.normalizationPullback g) :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (f.normalizationPullback g).ker_eq_bot
  exact IsIso.of_isIso_comp_left (f.normalizationPullback g) _

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti

open CategoryTheory AlgebraicGeometry

universe u

/-- Relative normalization of a scheme-theoretically dominant morphism is
scheme-theoretically dominant over the target. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_fromNormalization
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsSchemeTheoreticallyDominant f] : IsSchemeTheoreticallyDominant f.fromNormalization := by
  have : IsSchemeTheoreticallyDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [f.toNormalization_fromNormalization]
    infer_instance
  exact IsSchemeTheoreticallyDominant.of_comp f.toNormalization f.fromNormalization

/-- Relative normalization of a dominant morphism is dominant over the target. Being integral,
hence universally closed, the normalization morphism is then surjective. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isDominant_fromNormalization {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [IsDominant f] :
    IsDominant f.fromNormalization := by
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [f.toNormalization_fromNormalization]
    infer_instance
  exact IsDominant.of_comp f.toNormalization f.fromNormalization

end TauCeti
