/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Normalization.IsIso
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.Localization.AlgHom
import TauCeti.RingTheory.Localization.Integral
import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Localization
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Normalization commutes with localization

Let `f : X ⟶ S` be quasi-compact and quasi-separated, and let `g : Y ⟶ S` be a morphism that is
Zariski locally a localization: `Y` is covered by affine opens `V` lying over affine opens `U` of
`S` such that `Γ(S, U) ⟶ Γ(Y, V)` is a localization at a submonoid of `Γ(S, U)`. Then the relative
normalization of `Y` in `X ×_S Y` is the base change of the relative normalization of `S` in `X`:
Mathlib's comparison morphism `f.normalizationPullback g` is an isomorphism
(`AlgebraicGeometry.Scheme.Hom.isIso_normalizationPullback_of_forall_isLocalization`). Mathlib
proves this for smooth `g`. It fails for an arbitrary base change, for instance along a closed
immersion (`TauCeti.NormalizationExample.not_isIso_normalizationPullback_punctured_origin`).

The main examples are `Spec 𝒪_{S,s} ⟶ S` for a point `s` of `S`
(`AlgebraicGeometry.Scheme.Hom.isIso_normalizationPullback_fromSpecStalk`; over an affine open
`U ∋ s` the map `Γ(S, U) ⟶ 𝒪_{S,s}` is a localization by
`AlgebraicGeometry.IsAffineOpen.isLocalization_appLE_fromSpecStalk`) and its base changes
`S ×_{S'} Spec 𝒪_{S',s} ⟶ S` along any `h : S ⟶ S'`
(`AlgebraicGeometry.Scheme.Hom.isIso_normalizationPullback_pullbackFst_fromSpecStalk`). The second
is the form needed to compare normalized blowups of a scheme with those of its local rings: the
normalization of a blowup `S` of `S'` commutes with restricting `S'` to `Spec 𝒪_{S',s}`.

## Proof

The argument adapts Mathlib's proof of the smooth case (the `[Smooth g]` instance of
`IsIso (f.normalizationPullback g)`, Stacks Tag 03GV): the same Zariski-local reduction to affine
opens `V ⊆ g⁻¹ U` and the same flat base change of sections
(`AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`). The step where
Mathlib uses that integral closure commutes with smooth base change is replaced by a localization
step. When `Γ(Y, V) = M⁻¹ Γ(S, U)`, flat base change identifies the sections of `X ×_S Y` and of the
base change of the normalization with the localizations at `M` of `Γ(X, f⁻¹ U)` and of its integral
closure `Γ(normalization, ·)` over `Γ(S, U)`
(`AlgebraicGeometry.Scheme.Hom.isLocalization_appLE_pullbackFst`). Localization preserves
injectivity (`TauCeti.IsLocalization.injective_of_apply_algebraMap_eq`) and commutes with integral
closure (`TauCeti.IsLocalization.mem_of_isIntegral`), so the criterion
`AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_normalizationDesc_iff` applies.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_normalizationPullback_of_forall_isLocalization`:
  normalization commutes with base change along morphisms that are locally localizations.
* `AlgebraicGeometry.Scheme.Hom.isIso_normalizationPullback_fromSpecStalk`: normalization commutes
  with base change to the local ring at a point.
* `AlgebraicGeometry.Scheme.Hom.isIso_normalizationPullback_pullbackFst_fromSpecStalk`:
  normalization commutes with base change along `S ×_{S'} Spec 𝒪_{S',s} ⟶ S`.

## References

* The Stacks Project, Lemma 54.6.5 (0BFZ): its proof compares normalized blowups of a scheme with
  those of its local rings, using that normalization commutes with this base change.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ S)

/-- Over an affine open `V ⊆ g⁻¹ U` with `Γ(Y, V)` a localization of `Γ(S, U)`, the comparison
morphism `f.normalizationPullback g` is an isomorphism. -/
private lemma isIso_morphismRestrict_normalizationPullback_of_isLocalization [Flat g] {U : S.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (M : Submonoid Γ(S, U))
    (hM : letI := (g.appLE U V hVU).hom.toAlgebra; IsLocalization M Γ(Y, V)) :
    IsIso (f.normalizationPullback g ∣_ pullback.snd f.fromNormalization g ⁻¹ᵁ V) := by
  have h₁ : pullback.snd f.fromNormalization g ⁻¹ᵁ V ≤
      pullback.fst f.fromNormalization g ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ hVU
  have h₂ : f ⁻¹ᵁ U ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U := by
    simp [← Scheme.Hom.comp_preimage]
  have h₃ : pullback.snd f g ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ f ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ hVU
  set f₁ := pullback.map f g f.fromNormalization g f.toNormalization (𝟙 Y) (𝟙 S) (by simp)
    (by simp)
  have hm₂ : f₁ ≫ pullback.snd f.fromNormalization g = pullback.snd f g :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have h₄ : pullback.snd f g ⁻¹ᵁ V ≤ f₁ ⁻¹ᵁ pullback.snd f.fromNormalization g ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hm₂]
  -- The map `F` on sections is compatible with the maps from `Γ(normalization, ·)` and `Γ(Y, V)`.
  set F := f₁.appLE _ _ h₄
  have R₁ (c) : F ((pullback.fst f.fromNormalization g).appLE _ _ h₁ c) =
      (pullback.fst f g).appLE _ _ h₃ (f.toNormalization.appLE _ _ h₂ c) := by
    simp only [F, f₁, ← CommRingCat.comp_apply, appLE_comp_appLE, pullback.lift_fst]
  have R₂ (b) : F ((pullback.snd f.fromNormalization g).app V b) = (pullback.snd f g).app V b := by
    simp only [F, ← CommRingCat.comp_apply, app_eq_appLE, appLE_comp_appLE, hm₂]
  have R₃ (a) : f.toNormalization.appLE _ _ h₂ (f.fromNormalization.app U a) = f.app U a := by
    simp [← CommRingCat.comp_apply, app_eq_appLE, appLE_comp_appLE]
  -- The sections of the normalization over `U` are the integral closure of `Γ(S, U)`.
  have hN := f.normalizationObjIso_hom_val hU
  have hNinj : Function.Injective (f.toNormalization.appLE _ _ h₂) := by
    rw [← hN]
    exact Subtype.val_injective.comp
      (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).hom).1
  refine ((pullback.snd f g).isIso_morphismRestrict_normalizationDesc_iff _ _ _ hV).mpr
    ⟨?_, fun s hs ↦ ?_⟩
  · algebraize [(f.fromNormalization.app U).hom, (f.app U).hom,
      ((pullback.fst f.fromNormalization g).appLE _ _ h₁).hom,
      ((pullback.fst f g).appLE _ _ h₃).hom]
    have := f.fromNormalization.isLocalization_appLE_pullbackFst g hU hV hVU M hM h₁
    have := f.isLocalization_appLE_pullbackFst g hU hV hVU M hM h₃
    exact TauCeti.IsLocalization.injective_of_apply_algebraMap_eq M
      (φ := { (f.toNormalization.appLE _ _ h₂).hom with commutes' := R₃ }) hNinj R₁
  · algebraize [(g.appLE U V hVU).hom, (f.app U).hom, ((pullback.fst f g).appLE _ _ h₃).hom,
      ((pullback.snd f g).app V).hom, ((pullback.fst f g).appLE _ _ h₃).hom.comp (f.app U).hom]
    have : IsScalarTower Γ(S, U) Γ(Y, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
      .of_algebraMap_eq' (by simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
        app_eq_appLE, appLE_comp_appLE, pullback.condition])
    have := f.isLocalization_appLE_pullbackFst g hU hV hVU M hM h₃
    refine TauCeti.IsLocalization.mem_of_isIntegral (S := Γ(X, f ⁻¹ᵁ U)) M (T := F.hom.range)
      (fun b ↦ ⟨_, R₂ b⟩) (fun x hx ↦ ⟨(pullback.fst f.fromNormalization g).appLE _ _ h₁
        ((f.normalizationObjIso hU).inv ⟨x, hx⟩), ?_⟩) hs
    rw [R₁, ← hN, RingHom.algebraMap_toAlgebra]
    simp

/-- **Normalization commutes with base change along localizations.** Let `g : Y ⟶ S` be Zariski
locally a localization: every point of `Y` lies in an affine open `V` over an affine open `U` of
`S` such that `Γ(S, U) ⟶ Γ(Y, V)` is a localization at a submonoid `M` of `Γ(S, U)`. Then the
relative normalization of `Y` in `X ×_S Y` is the base change of the relative normalization of `S`
in `X`. -/
theorem isIso_normalizationPullback_of_forall_isLocalization
    (H : ∀ y : Y, ∃ (U : S.affineOpens) (V : Y.affineOpens) (_ : y ∈ V.val)
      (e : V.val ≤ g ⁻¹ᵁ U.val) (M : Submonoid Γ(S, U)),
        letI := (g.appLE U V e).hom.toAlgebra; IsLocalization M Γ(Y, V)) :
    IsIso (f.normalizationPullback g) := by
  have : Flat g := by
    rw [HasRingHomProperty.iff_exists_appLE (P := @Flat) (Q := RingHom.Flat)
      (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.Flat.holdsForLocalizationAway).1]
    intro y
    obtain ⟨U, V, hy, e, M, hM⟩ := H y
    let := (g.appLE U V e).hom.toAlgebra
    exact ⟨U, V, hy, e, IsLocalization.flat _ M⟩
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
    fun x ↦ ?_
  obtain ⟨U, V, hy, e, M, hM⟩ := H (pullback.snd f.fromNormalization g x)
  exact ⟨_, hy, f.isIso_morphismRestrict_normalizationPullback_of_isLocalization g U.property
    V.property e M hM⟩

/-- **Normalization commutes with base change to a local ring.** For a point `s` of `S`, the
relative normalization of `Spec 𝒪_{S,s}` in `X ×_S Spec 𝒪_{S,s}` is the base change of the
relative normalization of `S` in `X`. -/
instance isIso_normalizationPullback_fromSpecStalk (s : S) :
    IsIso (f.normalizationPullback (S.fromSpecStalk s)) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ s) isOpen_univ
  exact f.isIso_normalizationPullback_of_forall_isLocalization _ fun _ ↦
    ⟨⟨U, hU⟩, ⟨⊤, isAffineOpen_top _⟩, trivial,
      (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hsU).ge,
      (hU.primeIdealOf ⟨s, hsU⟩).asIdeal.primeCompl, hU.isLocalization_appLE_fromSpecStalk hsU⟩

/-- **Normalization commutes with base change along a base change of `Spec 𝒪_{S',s} ⟶ S'`.** For a
morphism `h : S ⟶ S'` and a point `s` of `S'`, let `T = S ×_{S'} Spec 𝒪_{S',s}`. The relative
normalization of `T` in `X ×_S T` is the base change of the relative normalization of `S` in `X`.

For a model over a discrete valuation ring and the blowup `h` of its total space, this compares
normalized blowups of the model with those of the spectrum of a local ring of its total space. -/
instance isIso_normalizationPullback_pullbackFst_fromSpecStalk {S' : Scheme.{u}} (h : S ⟶ S')
    (s : S') : IsIso (f.normalizationPullback (pullback.fst h (S'.fromSpecStalk s))) := by
  refine f.isIso_normalizationPullback_of_forall_isLocalization _ fun y ↦ ?_
  -- Over an affine open `W ∋ s` of `S'` and an affine open `V ⊆ h⁻¹ W` of `S`, the sections of `T`
  -- over the preimage of `V` are a localization of `Γ(S, V)`, since `Γ(W) ⟶ 𝒪_{S',s}` is one.
  obtain ⟨_, ⟨W, hW, rfl⟩, hsW, -⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ s) isOpen_univ
  have hW' := (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hsW).ge
  have hyW : pullback.fst h (S'.fromSpecStalk s) y ∈ h ⁻¹ᵁ W := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply]
    exact hW' trivial
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hyW
    (h ⁻¹ᵁ W).isOpen
  have H := IsPullback.of_hasPullback h (S'.fromSpecStalk s)
  have hP := (isIso_pushoutSection_iff H hW' hVW rfl).mp
    (isIso_pushoutSection_of_isAffineOpen H hW' hVW rfl hW (isAffineOpen_top _) hV)
  exact ⟨⟨V, hV⟩, ⟨_, H.isAffineOpen_preimage_inf_preimage hW hV (isAffineOpen_top _) hVW hW'⟩,
    ⟨hyV, trivial⟩, inf_le_left, _, CommRingCat.isLocalization_of_isPushout hP _
      (hW.isLocalization_appLE_fromSpecStalk hsW)⟩

end AlgebraicGeometry.Scheme.Hom
