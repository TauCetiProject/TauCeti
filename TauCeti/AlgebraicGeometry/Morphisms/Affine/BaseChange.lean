/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Module.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.IsTensorProduct.Pushout

/-!
# Affine morphisms and base-changed projection composites

Affineness of an over-morphism after base change is compared with affineness of its
composite with the projection to the original target. The base change `Over.pullback p` of an
object affine over the base is affine over the new base
(`AlgebraicGeometry.isAffineHom_pullback_obj_hom`). For an affine morphism, restriction to
an affine subopen of an affine open gives a pushout square on sections
(`AlgebraicGeometry.Scheme.Hom.isPushout_app_restrict`).
The underlying transition maps of diagrams in the slice remain affine after forgetting
the structure morphisms or after base change and forgetting the structure morphisms.

Over an affine base, an affine morphism whose global sections are projective has
projective sections over each affine open after any base change
(`CategoryTheory.IsPullback.projective_app`).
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
  simpa only [Scheme.Hom.appLE_eq_app, id_appLE X hVU,
    id_appLE Y (f.preimage_mono hVU)] using h

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- Pulling back a map of test schemes over a common base preserves affineness. -/
instance isAffineHom_over_pullback_map_left {S S' : Scheme.{u}} (f : S' ⟶ S)
    {X Y : Over S} (g : X ⟶ Y) [IsAffineHom g.left] :
    IsAffineHom ((Over.pullback f).map g).left :=
  MorphismProperty.overPullbackMap (P := @IsAffineHom) f g inferInstance

/-- The base change of a scheme affine over `S` along `p : S' ⟶ S` is affine over `S'`. -/
instance isAffineHom_pullback_obj_hom {S S' : Scheme.{u}} (p : S' ⟶ S) (X : Over S)
    [IsAffineHom X.hom] : IsAffineHom ((Over.pullback p).obj X).hom :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- Forgetting the structure maps of a slice diagram preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_forget_map {I : Type*} [Category I] {S : Scheme.{u}}
    (D : I ⥤ Over S) {i j : I} (g : i ⟶ j) [IsAffineHom (D.map g).left] :
    IsAffineHom ((D ⋙ Over.forget S).map g) :=
  inferInstanceAs (IsAffineHom (D.map g).left)

/-- Base change followed by forgetting the structure maps preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_pullback_forget_map {I : Type*} [Category I]
    {S X : Scheme.{u}} (f : X ⟶ S) (D : I ⥤ Over S) {i j : I} (g : i ⟶ j)
    [IsAffineHom (D.map g).left] : IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map g) :=
  inferInstanceAs (IsAffineHom ((Over.pullback f).map (D.map g)).left)

end TauCeti.AlgebraicGeometry

open AlgebraicGeometry

namespace CategoryTheory.IsPullback

variable {X Y S P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- A base change of an affine morphism with projective global sections over an
affine base has projective sections over every affine open. -/
theorem projective_app [IsAffine S] [IsAffineHom g]
    (H : IsPullback p q f g)
    (hg : letI := (g.app ⊤).hom.toAlgebra
          Module.Projective Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤))
    (V : X.affineOpens) :
    letI := (p.app V).hom.toAlgebra
    Module.Projective Γ(X, V) Γ(P, p ⁻¹ᵁ V) := by
  have hV : V.val ≤ f ⁻¹ᵁ ⊤ := by simp
  have hw : p ⁻¹ᵁ V.val = q ⁻¹ᵁ (g ⁻¹ᵁ ⊤) ⊓ p ⁻¹ᵁ V.val := by simp
  have hpush := (isIso_pushoutSection_iff H.flip hV le_rfl hw).mp
    (isIso_pushoutSection_of_isAffineOpen H.flip hV le_rfl hw (isAffineOpen_top S)
      V.property ((isAffineOpen_top S).preimage g))
  simp only [Scheme.Hom.appLE_eq_app] at hpush
  algebraize [(g.app ⊤).hom, (f.appLE ⊤ V hV).hom,
    (q.appLE (g ⁻¹ᵁ ⊤) (p ⁻¹ᵁ V) (hw ▸ inf_le_left)).hom, (p.app V).hom,
    (p.app V).hom.comp (f.appLE ⊤ V hV).hom]
  have : IsScalarTower Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Γ(P, p ⁻¹ᵁ V) :=
    .of_algebraMap_eq' congr($(hpush.w).hom).symm
  have : Algebra.IsPushout Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, V) Γ(P, p ⁻¹ᵁ V) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush
  exact Module.Projective.of_isPushout Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Γ(X, V) Γ(P, p ⁻¹ᵁ V)

end CategoryTheory.IsPullback
