/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.Uniqueness
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CompleteLinearSystem.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Local

/-!
# Points of a relative complete linear system

For a family preserving regular functions, a point of the complete linear system is
determined by its evaluated Cartier divisor whenever the sections comparison is
injective. With invertible section comparisons, this identifies the points with the
Cartier divisors in the given fppf Picard class. The statements apply on arbitrary test
schemes.

See S. L. Kleiman, *The Picard scheme*, Theorem 3.13 and Exercise 3.14.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

section PicardFibre

variable {S X : Scheme.{u}} (E : FiniteLocallyFreeSheaf S)
  (f : X ⟶ S) (L : InvertibleSheaf X) (e : E.obj ≅ (pushforward f).obj L.obj) (T : Over S)

local notation "π" => projectiveBundle.projection S (ObjectProperty.FullSubcategory.obj (dual E))
local notation "q" => pullback.fst (Over.hom T) f
local notation "p" => pullback.snd (Over.hom T) f
local notation "L'" => Functor.obj (InvertibleSheaf.pullback p) L
local notation "I" => completeLinearSystemZeroIdealSheaf E f L e
local notation "w" =>
  IsPullback.toCommSq (IsPullback.flip (IsPullback.of_hasPullback (Over.hom T) f))

private theorem sectionsHypotheses
    (hΓ : ∀ {Y : Scheme.{u}} (b : Y ⟶ T.left),
      Function.Bijective (pullback.fst (b ≫ T.hom) f).appTop) :
    (∀ U, IsIso ((q).app U)) ∧ (∀ t, Nonempty ((q).fiber t)) := by
  have hbc {Y : Scheme.{u}} (b : Y ⟶ T.left) : IsIso (pullback.snd q b).appTop := by
    have : IsIso (pullback.fst (b ≫ T.hom) f).appTop :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hΓ b)
    have h : IsIso (pullback.fst b q).appTop := by
      rw [← pullbackRightPullbackFstIso_hom_fst, Scheme.Hom.comp_appTop]
      exact this.comp_isIso' (inferInstanceAs
        (IsIso (Scheme.Γ.map (pullbackRightPullbackFstIso T.hom f b).hom.op)))
    rw [← pullbackSymmetry_hom_comp_fst, Scheme.Hom.comp_appTop]
    exact h.comp_isIso' (inferInstanceAs (IsIso (Scheme.Γ.map (pullbackSymmetry q b).hom.op)))
  constructor
  · intro U
    have h' : IsIso (q ∣_ U).appTop := by
      rw [morphismRestrict, Scheme.Hom.comp_appTop]
      exact (hbc U.ι).comp_isIso' (inferInstanceAs
        (IsIso (Scheme.Γ.map (pullbackRestrictIsoRestrict q U).inv.op)))
    rw [morphismRestrict_appTop] at h'
    have hu := (isIso_comp_right_iff ((q).app (U.ι ''ᵁ ⊤))
      ((pullback T.hom f).presheaf.map (eqToHom (image_morphismRestrict_preimage q U ⊤)).op)).mp h'
    rwa [U.ι_image_top] at hu
  · have : GeometricallyConnected q :=
      GeometricallyConnected.of_forall_isIso_appTop_pullback_snd (fun _ _ _ y ↦ hbc y)
    exact fun _ ↦ inferInstance

/-- A relative effective Cartier divisor is evaluated at a unique point of the complete linear
system exactly when it represents the fixed line bundle in the relative Picard fppf sheaf.
No section of `f` is required, and the test scheme need not be reduced. The result assumes
that the indicated base changes preserve global functions and that the sections base-change
map is an isomorphism. -/
theorem abelMap_app_eq_iff_existsUnique_comap_completeLinearSystemZeroIdealSheaf_eq
    (hΓ : ∀ {Y : Scheme.{u}} (b : Y ⟶ T.left),
      Function.Bijective (pullback.fst (b ≫ T.hom) f).appTop)
    [IsIso ((pushforwardBaseChange w).app L.obj)]
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) :
    (relativePicardToFppfSheafOfMul f).app (op T) ((abelMap f).app (op T) (ULift.up D)) =
      (relativePicardToFppfSheafOfMul f).app (op T) (QuotientGroup.mk (LineBundleClass.mk L')) ↔
    ∃! g : {g : T.left ⟶ projectiveBundle S (dual E).obj // g ≫ π = T.hom},
      (I).comap (completeLinearSystemFamilyMap E f T.hom g.val g.property) = D.val := by
  constructor
  · intro h
    obtain ⟨hq, hnonempty⟩ := sectionsHypotheses f T hΓ
    rw [abelMap_app_apply, relativePicardToFppfSheafOfMul_app_mk,
      relativePicardToFppfSheafOfMul_app_mk] at h
    have hD := (relativePicardAddPresheafMk_eq_iff f (op T) _ _).mp
      (relativePicardToFppfSheaf_app_injective_of_bijective_appTop f hΓ h)
    rw [← abelMap_app_apply] at hD
    obtain ⟨g, i, hg, hq', hp', hI⟩ :=
      exists_comap_completeLinearSystemZeroIdealSheaf_eq_of_abelMap_app_eq_mk
        E f L e T hnonempty D hD
    have hi : i = completeLinearSystemFamilyMap E f T.hom g hg := by
      apply pullback.hom_ext
      · rw [hp', completeLinearSystemFamilyMap_fst]
      · rw [hq', completeLinearSystemFamilyMap_snd]
    subst i
    refine ⟨⟨g, hg⟩, hI, fun g' hI' ↦ Subtype.ext ?_⟩
    exact eq_of_comap_completeLinearSystemZeroIdealSheaf_eq E f L e T.hom hq g'.property hg
      (hI'.symm ▸
        ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property).isEffectiveCartier)
      (hI'.trans hI.symm)
  · rintro ⟨g, hI, -⟩
    apply congrArg ((relativePicardToFppfSheafOfMul f).app (op T))
    exact abelMap_app_eq_of_val_eq_comap_completeLinearSystemZeroIdealSheaf E f L e T g.val
      (completeLinearSystemFamilyMap E f T.hom g.val g.property)
      (completeLinearSystemFamilyMap_snd E f T.hom g.val g.property)
      (completeLinearSystemFamilyMap_fst E f T.hom g.val g.property) D hI.symm

end PicardFibre

end TauCeti.AlgebraicGeometry
