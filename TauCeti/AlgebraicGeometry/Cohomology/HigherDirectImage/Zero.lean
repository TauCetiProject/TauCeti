/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Presheaf
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

/-!
# Sections of degree-zero higher direct images

The isomorphism from the zeroth higher direct image to ordinary pushforward
sends the image of a degree-zero cohomology class to its associated section.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open HomologicalComplex

open AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- In degree zero the module cohomology presheaf is the underlying presheaf of
the ordinary pushforward. -/
def higherDirectImagePresheafZeroIso :
    f.higherDirectImagePresheaf 0 ≅
      Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y :=
  letI := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
  (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y).rightDerivedZeroIsoSelf

variable (M : X.Modules)

/-- The inverse presheaf comparison is the canonical map to the zeroth right derived functor. -/
theorem higherDirectImagePresheafZeroIso_inv_app :
    let F := Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y
    letI := F.additive_of_preserves_binary_products
    f.higherDirectImagePresheafZeroIso.inv.app M = F.toRightDerivedZero.app M := by
  dsimp only
  rw [higherDirectImagePresheafZeroIso, Functor.rightDerivedZeroIsoSelf_inv]

/-- Composing the sheafification map with the degree-zero direct image comparison recovers
the presheaf comparison. -/
@[reassoc]
theorem higherDirectImagePresheafToSheaf_zero_app_comp_higherDirectImageZeroIso_hom :
    (f.higherDirectImagePresheafToSheaf 0).app M ≫
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map
        (f.higherDirectImageZeroIso.hom.app M) =
    f.higherDirectImagePresheafZeroIso.hom.app M := by
  let P := Scheme.Modules.pushforward f
  let F := P ⋙ Scheme.Modules.toPresheafOfModules Y
  let a : Y.PresheafOfModules ⥤ Y.Modules :=
    PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  let R : Y.Modules ⥤ Y.PresheafOfModules :=
    SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  let adj : a ⊣ R := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let : P.Additive := P.additive_of_preserves_binary_products
  let : F.Additive := F.additive_of_preserves_binary_products
  let Q := (f.higherDirectImagePresheaf 0).obj M
  let T := (f.higherDirectImage 0).obj M
  let α : F.obj M ⟶ Q := F.toRightDerivedZero.app M
  let θ : a.obj Q ⟶ T := (f.higherDirectImagePresheafSheafificationIso 0).hom.app M
  let ζ : T ⟶ P.obj M := f.higherDirectImageZeroIso.hom.app M
  let β : a.obj (F.obj M) ⟶ P.obj M := adj.counit.app (P.obj M)
  let η : P.obj M ⟶ T := P.toRightDerivedZero.app M
  have ha : a.map α ≫ θ = β ≫ η :=
    f.map_toRightDerivedZero_comp_higherDirectImagePresheafSheafificationIso_hom M
  have hζ : η ≫ ζ = 𝟙 (P.obj M) := by
    dsimp only [η, ζ]
    rw [f.higherDirectImageZeroIso_eq_rightDerivedZeroIsoSelf]
    exact P.rightDerivedZeroIsoSelf_inv_hom_id_app M
  have hθ : a.map α ≫ θ ≫ ζ = β := by
    simpa only [Category.assoc, hζ, Category.comp_id] using congrArg (· ≫ ζ) ha
  let e : f.higherDirectImagePresheaf 0 ≅ F := f.higherDirectImagePresheafZeroIso
  have hα : e.inv.app M = α := f.higherDirectImagePresheafZeroIso_inv_app M
  have : IsIso α := by
    rw [← hα]
    infer_instance
  have hθε : θ ≫ ζ = a.map (e.hom.app M) ≫ β := by
    apply (cancel_epi (a.map α)).mp
    rw [hθ, ← Category.assoc, ← a.map_comp, ← hα, e.inv_hom_id_app, a.map_id, Category.id_comp]
  have hunit : (f.higherDirectImagePresheafToSheaf 0).app M =
      adj.unit.app Q ≫ R.map θ := f.higherDirectImagePresheafToSheaf_app 0 M
  have hcalc : (adj.unit.app Q ≫ R.map θ) ≫ R.map ζ = e.hom.app M := by
    rw [Category.assoc, ← R.map_comp, hθε]
    have hβ : (TauCeti.SheafOfModules.sheafificationIso Y.ringCatSheaf (P.obj M)).hom = β :=
      TauCeti.SheafOfModules.sheafificationIso_hom Y.ringCatSheaf (P.obj M)
    rw [← hβ]
    exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (M := P.obj M) (e.hom.app M)
  exact (congrArg (· ≫ R.map ζ) hunit).trans hcalc

/-- The inverse degree-zero presheaf isomorphism sends a section of the pushforward
to its degree-zero cohomology class over the inverse image. -/
@[simp↓]
theorem higherDirectImagePresheafToPresheafIso_hom_app_higherDirectImagePresheafZeroIso_inv_app
    (U : Y.Opens) (s : Γ(M, f ⁻¹ᵁ U)) :
    (f.higherDirectImagePresheafToPresheafIso M 0).hom.app (op U)
      ((f.higherDirectImagePresheafZeroIso.inv.app M).app (op U) s) =
        (M.cohomologyOnZeroEquiv (f ⁻¹ᵁ U)).symm s := by
  let F := Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y
  let P := injectiveResolution M
  have : Mono ((toSheaf X).map (P.ι.f 0)) := inferInstance
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let z := (P.toRightDerivedZero' F).app (op U) s
  rw [f.higherDirectImagePresheafZeroIso_inv_app M, P.toRightDerivedZero_eq F]
  simp only [PresheafOfModules.comp_app]
  have hπ := f.higherDirectImagePresheafToPresheafIso_hom_app_homologyπ M 0 U z
  refine hπ.trans ?_
  apply (M.cohomologyOnZeroEquiv (f ⁻¹ᵁ U)).injective
  rw [AddEquiv.apply_symm_apply]
  refine (cohomologyOnZeroEquiv_apply M _ _).trans ?_
  let K := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex)
  have hinc : (K.iCycles 0).app (op U) z = (F.map (P.ι.f 0)).app (op U) s := by
    have happ := congrArg (fun k ↦ PresheafOfModules.Hom.app k (op U))
      (P.toRightDerivedZero'_comp_iCycles F)
    rw [PresheafOfModules.comp_app] at happ
    exact (ConcreteCategory.comp_apply ((P.toRightDerivedZero' F).app (op U))
      ((K.iCycles 0).app (op U)) s).symm.trans (ConcreteCategory.congr_hom happ s)
  exact CategoryTheory.Sheaf.H'.cohomologyZeroSectionsEquiv_resolutionClass
    (F := (toSheaf X).obj M) (K := ((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
    ((toSheaf X).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d (toSheaf X) P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact (toSheaf X) P.exact₀)
    (CochainComplex.map_exactAt_succ (toSheaf X) P.cocomplex_exactAt_succ)
    (f ⁻¹ᵁ U) s (s := (K.iCycles 0).app (op U) z) _ hinc.symm

/-- The ordinary pushforward section obtained from a degree-zero presheaf class is the
section corresponding to its cohomology class on the inverse image. -/
@[simp↓]
theorem higherDirectImageZeroIso_hom_app_presheafToSheaf
    (W : Y.Opens)
    (y : ((f.higherDirectImagePresheaf 0).obj M).obj (op W)) :
    (f.higherDirectImageZeroIso.hom.app M).app W
      (((f.higherDirectImagePresheafToSheaf 0).app M).app (op W) y) =
    M.cohomologyOnZeroEquiv (f ⁻¹ᵁ W) ((f.higherDirectImagePresheafToPresheafIso M 0).hom.app
      (op W) y) := by
  have he := ConcreteCategory.congr_hom
    (congrArg (fun a ↦ PresheafOfModules.Hom.app a (op W))
      (f.higherDirectImagePresheafToSheaf_zero_app_comp_higherDirectImageZeroIso_hom M)) y
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply] at he
  refine he.trans ?_
  let e := f.higherDirectImagePresheafZeroIso.app M
  let s := e.hom.app (op W) y
  have hs : e.inv.app (op W) s = y := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun a ↦ PresheafOfModules.Hom.app a (op W)) e.hom_inv_id) y
  let E := M.cohomologyOnZeroEquiv (f ⁻¹ᵁ W)
  have hc : (f.higherDirectImagePresheafToPresheafIso M 0).hom.app (op W)
      (e.inv.app (op W) s) = E.symm s :=
    f.higherDirectImagePresheafToPresheafIso_hom_app_higherDirectImagePresheafZeroIso_inv_app M W s
  have hclass : (f.higherDirectImagePresheafToPresheafIso M 0).hom.app (op W) y = E.symm s := by
    rw [← hs]
    exact hc
  calc
    _ = E (E.symm s) := (E.apply_symm_apply s).symm
    _ = _ := congrArg E hclass.symm

end AlgebraicGeometry.Scheme.Hom
