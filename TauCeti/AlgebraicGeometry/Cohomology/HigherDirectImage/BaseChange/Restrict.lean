/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import TauCeti.CategoryTheory.Sites.CoverLifting

/-!
# Base change of higher direct images to an open subscheme

The base change comparison for the restriction square is invertible for arbitrary
module coefficients. On the cohomology presheaves over the open subscheme, the
comparison is pullback on cohomology along an open immersion onto its image.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

private theorem isIso_restrict_higherDirectImagePresheafMapBaseChange
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (q : ℕ) (M : X.Modules) :
    IsIso (Functor.whiskerLeft U.ι.opensFunctor.op
      (higherDirectImagePresheafMapBaseChange (isPullback_morphismRestrict f U).flip.w q M)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  let V := U.ι ''ᵁ W.unop
  let j := (f ⁻¹ᵁ U).ι
  let f' := f ∣_ U
  let h := (isPullback_morphismRestrict f U).flip.w
  have hV : f ⁻¹ᵁ V ≤ j.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact f.preimage_mono (U.ι_image_le W.unop)
  have e : IsIso (homOfLE (preimage_preimage_eq_of_comp_eq h V).le) :=
    homOfLE_isIso_of_eq _ (preimage_preimage_eq_of_comp_eq h V)
  rw [ConcreteCategory.isIso_iff_bijective]
  -- The restricted presheaf evaluates at the image of W in Y.
  change Function.Bijective ((higherDirectImagePresheafMapBaseChange h q M).app (op V))
  let M' := (pullback j).obj M
  have b := (ConcreteCategory.bijective_of_isIso
    ((f'.higherDirectImagePresheafToPresheafIso M' q).inv.app (op (U.ι ⁻¹ᵁ V)))).comp
    ((ConcreteCategory.bijective_of_isIso (cohomologyOnRes M' q
      (preimage_preimage_eq_of_comp_eq h V).le)).comp
      ((j.cohomologyOnPullback_bijective_of_le_opensRange M q hV).comp
        (ConcreteCategory.bijective_of_isIso
          ((f.higherDirectImagePresheafToPresheafIso M q).hom.app (op V)))))
  convert b using 1
  funext x
  exact higherDirectImagePresheafMapBaseChange_app_apply h q M V x

/-- Higher direct image base change to an open subscheme is invertible with arbitrary
module coefficients. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isIso_higherDirectImageBaseChange_app_morphismRestrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (q : ℕ) (M : X.Modules) :
    IsIso ((higherDirectImageBaseChange (isPullback_morphismRestrict f U).flip.w q).app M) := by
  rw [higherDirectImageBaseChange_app]
  apply isIso_pullbackPushforwardAdjunction_homEquiv_symm_of_bijective
  let j := U.ι
  let j' := (f ⁻¹ᵁ U).ι
  let f' := f ∣_ U
  let h := (isPullback_morphismRestrict f U).flip.w
  let M' := (pullback j').obj M
  let π := (higherDirectImageBaseChangeTranspose h q).app M
  let J := Opens.grothendieckTopology U.toScheme
  let G := j.opensFunctor ⋙ Opens.map j.base
  let : G.IsCocontinuous J J := Functor.IsCocontinuous.of_iso
    (asIso j.opensFunctorAdjunction.unit)
  let η := (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
    ((f.higherDirectImagePresheafToSheaf q).app M)
  let η' := (PresheafOfModules.toPresheaf U.toScheme.ringCatSheaf.obj).map
    ((f'.higherDirectImagePresheafToSheaf q).app M')
  let α := Functor.whiskerLeft j.opensFunctor.op π.mapPresheaf
  let β := Functor.whiskerLeft j.opensFunctor.op (higherDirectImagePresheafMapBaseChange h q M)
  have : IsIso β := isIso_restrict_higherDirectImagePresheafMapBaseChange f U q M
  have hη : J.W (Functor.whiskerLeft j.opensFunctor.op η) :=
    (f.higherDirectImagePresheafToSheaf_mem_W q M).whiskerLeft_op j.opensFunctor J
  have hη' : J.W (Functor.whiskerLeft G.op η') :=
    (f'.higherDirectImagePresheafToSheaf_mem_W q M').whiskerLeft_op G J
  have square : Functor.whiskerLeft j.opensFunctor.op η ≫ α =
      β ≫ Functor.whiskerLeft G.op η' := by
    ext W x
    let V := j ''ᵁ W.unop
    -- Whiskering by `j.opensFunctor.op` evaluates the original presheaf at `op V`.
    let z : ((f.higherDirectImagePresheaf q).obj M).obj (op V) := x
    have e := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.app (op V))
      (higherDirectImagePresheafToSheaf_comp_higherDirectImageBaseChangeTranspose h q M)) z
    exact e.trans ((higherDirectImagePresheafBaseChange_app_apply h q M V z).trans
      (higherDirectImagePresheafBaseChangeToPresheaf_app_apply h q M V z))
  have hα : J.W α := J.W.of_precomp _ _ hη
    (square ▸ J.W.comp_mem _ _ ((J.W_iff β).mpr inferInstance) hη')
  let ρ := (_root_.SheafOfModules.toSheaf U.toScheme.ringCatSheaf).map
    ((restrictFunctor j).map π)
  have hsheaf : IsIso ρ :=
    (J.W_sheafToPresheaf_map_iff_isIso _).mp hα
  have : IsIso α := (sheafToPresheaf J AddCommGrpCat.{u}).map_isIso ρ
  intro V hV
  have he : j ''ᵁ (j ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]
  rw [← he]
  exact ConcreteCategory.bijective_of_isIso (α.app (op (j ⁻¹ᵁ V)))

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry Scheme.Modules

-- Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
/-- For base change to an open subscheme `U`, the transpose is bijective on sections over
any open contained in `U`. -/
lemma bijective_higherDirectImageBaseChangeTranspose_app_app_morphismRestrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (q : ℕ) (K : X.Modules)
    {V : Y.Opens} (h : V ≤ U) :
    Function.Bijective (((higherDirectImageBaseChangeTranspose
      (isPullback_morphismRestrict f U).flip.w q).app K).app V) := by
  let bc := (higherDirectImageBaseChange (isPullback_morphismRestrict f U).flip.w q).app K
  rw [← homEquiv_higherDirectImageBaseChange_app]
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_pullbackPushforwardAdjunction_homEquiv_app U.ι _ _ bc V
      (by simpa only [Scheme.Opens.opensRange_ι] using h))

end AlgebraicGeometry.Scheme.Hom
