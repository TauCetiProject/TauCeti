/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Affine morphisms and base-changed projection composites

Affineness of an over-morphism after base change is compared with affineness of its
composite with the projection to the original target. The base change `Over.pullback p` of an
object affine over the base is affine over the new base
(`AlgebraicGeometry.isAffineHom_pullback_obj_hom`). For an affine morphism, restriction to
an affine subopen of an affine open gives a pushout square on sections
(`AlgebraicGeometry.Scheme.Hom.isPushout_app_restrict`). The preimage of an open with
affine inclusion is affine when contained in an affine open of the source
(`AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_of_le`).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

/-- If a base change of an over-morphism is affine and the base map is affine,
its composite with the projection to the original target is affine. -/
theorem snd_comp_of_overPullbackMap
    {S T : Scheme.{u}} (a : T ⟶ S) [IsAffineHom a]
    (X Y : Over S) (f : X ⟶ Y)
    (hf : IsAffineHom (((Over.pullback a).map f).left)) :
    IsAffineHom (pullback.snd a X.hom ≫ f.left) := by
  have : IsAffineHom (pullback.fst Y.hom a) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback Y.hom a).flip inferInstance
  have : IsAffineHom (((Over.pullback a).map f).left) := hf
  have hcomp : IsAffineHom (pullback.fst X.hom a ≫ f.left) := by
    have eq : ((Over.pullback a).map f).left ≫ pullback.fst Y.hom a =
        pullback.fst X.hom a ≫ f.left := by simp [Over.pullback_map_left]
    rw [← eq]
    infer_instance
  have eq : pullback.snd a X.hom ≫ f.left =
      (pullbackSymmetry a X.hom).hom ≫ (pullback.fst X.hom a ≫ f.left) := by simp
  rw [eq]
  infer_instance

/-- A base-changed over-morphism is affine if its composite with the projection
to the original target is affine. No separatedness assumption on the base map is needed. -/
theorem overPullbackMap_of_snd_comp
    {S T : Scheme.{u}} (a : T ⟶ S) (X Y : Over S) (f : X ⟶ Y)
    (hf : IsAffineHom (pullback.snd a X.hom ≫ f.left)) :
    IsAffineHom (((Over.pullback a).map f).left) := by
  have : IsAffineHom (pullback.snd a X.hom ≫ f.left) := hf
  have : IsAffineHom (pullback.fst X.hom a ≫ f.left) := by
    have eq : pullback.fst X.hom a ≫ f.left =
        (pullbackSymmetry X.hom a).hom ≫ (pullback.snd a X.hom ≫ f.left) := by simp
    rw [eq]
    infer_instance
  let g := pullback.fst X.hom a ≫ f.left
  let b := pullback.fst Y.hom a
  let f' := ((Over.pullback a).map f).left
  let r : pullback g b ⟶ pullback X.hom a :=
    pullback.lift (pullback.fst g b ≫ pullback.fst X.hom a)
      (pullback.snd g b ≫ pullback.snd Y.hom a) (by
        simp only [Category.assoc, ← Over.w f]
        rw [← pullback.condition]
        simpa only [g, b, Category.assoc] using
          congrArg (fun k ↦ k ≫ Y.hom) (pullback.condition (f := g) (g := b)))
  let s : pullback X.hom a ⟶ pullback g b :=
    pullback.lift (𝟙 _) f' (by simp [g, b, f', Over.pullback_map_left])
  have hrs : s ≫ r = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [s, r, f', Over.pullback_map_left]
  have hr : r ≫ f' = pullback.snd g b := by
    apply pullback.hom_ext
    · simpa [r, f', Over.pullback_map_left, g, b] using
        (pullback.condition (f := g) (g := b))
    · simp [r, f', Over.pullback_map_left]
  have : IsAffineHom g := inferInstanceAs
    (IsAffineHom (pullback.fst X.hom a ≫ f.left))
  have : IsAffineHom (pullback.snd g b) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback g b) inferInstance
  have : IsSeparated (r ≫ f') := by rw [hr]; infer_instance
  have : IsSeparated r := IsSeparated.of_comp r f'
  have : IsClosedImmersion (s ≫ r) := by rw [hrs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s r
  have eq : f' = s ≫ pullback.snd g b := by simp [s]
  have : IsAffineHom f' := by rw [eq]; infer_instance
  exact this

/-- For an affine morphism, the restriction maps on sections over nested affine opens and their
preimages form a pushout square. -/
theorem isPushout_app_restrict {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    IsPushout (X.presheaf.map (homOfLE hVU).op) (f.app U) (f.app V)
      (Y.presheaf.map (homOfLE (f.preimage_mono hVU)).op) := by
  have hIntersection : f ⁻¹ᵁ V = f ⁻¹ᵁ V ⊓ (𝟙 Y) ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [Scheme.Hom.id_preimage, inf_eq_left.mpr (f.preimage_mono hVU)]
  have hPullback : IsPullback f (𝟙 Y) (𝟙 X) f := IsPullback.of_id_snd
  have h := (isIso_pushoutSection_iff hPullback le_rfl hVU hIntersection).mp
    (isIso_pushoutSection_of_isAffineOpen hPullback le_rfl hVU hIntersection
      hU (hU.preimage f) hV)
  simpa only [Scheme.Hom.appLE_eq_app, Scheme.id_appLE hVU,
    Scheme.id_appLE (f.preimage_mono hVU)] using h

/-- A preimage under a scheme morphism is affine if the inclusion of the target open is
affine and the preimage is contained in an affine open of the source. -/
theorem isAffineOpen_preimage_of_le {X Y : Scheme.{u}} (f : Y ⟶ X)
    {U : Y.Opens} {W : X.Opens} (hU : IsAffineOpen U)
    (hle : f ⁻¹ᵁ W ≤ U) [IsAffineHom W.ι] : IsAffineOpen (f ⁻¹ᵁ W) := by
  let V := f ⁻¹ᵁ W
  have : IsAffineHom V.ι :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_morphismRestrict f W)
      inferInstance
  have htop : V.ι ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro x _
    rw [Scheme.Hom.mem_preimage]
    exact (Scheme.Opens.ι_apply V x).symm ▸ hle x.property
  have hA := hU.preimage V.ι
  rw [htop] at hA
  have : IsAffine (⊤ : V.toScheme.Opens).toScheme := by
    simpa only [IsAffineOpen] using hA
  exact IsAffine.of_isIso V.toScheme.topIso.inv

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- Restricting an open to an open subscheme preserves affineness exactly when their
intersection in the original scheme is affine. -/
theorem Scheme.Opens.isAffineOpen_preimage_ι_iff {X : Scheme.{u}} (W V : X.Opens) :
    IsAffineOpen (W.ι ⁻¹ᵁ V) ↔ IsAffineOpen (W ⊓ V) := by
  calc
    IsAffineOpen (W.ι ⁻¹ᵁ V) ↔ IsAffineOpen (W.ι ''ᵁ W.ι ⁻¹ᵁ V) :=
      (W.ι.isAffineOpen_iff_of_isOpenImmersion).symm
    _ ↔ IsAffineOpen (W ⊓ V) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-- The base change of a scheme affine over `S` along `p : S' ⟶ S` is affine over `S'`. -/
instance isAffineHom_pullback_obj_hom {S S' : Scheme.{u}} (p : S' ⟶ S) (X : Over S)
    [IsAffineHom X.hom] : IsAffineHom ((Over.pullback p).obj X).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›

end AlgebraicGeometry
