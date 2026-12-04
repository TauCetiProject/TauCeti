/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Image
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible
import TauCeti.AlgebraicGeometry.VectorBundle.FittingIdeal

/-!
# Ramification and the pullback of top differential forms

For a morphism between smooth schemes of the same relative dimension, the zeroth Fitting
ideal of the relative differentials equals the ideal cut out by the map on canonical bundles.
If this ideal is effective Cartier, the canonical bundle on the source is the pullback of the
canonical bundle on the target twisted by the ramification divisor.

## References

* Adapted from [QPainleve (Apache-2.0)][QPainleve].
* The Stacks Project, [Tag 0C3H](https://stacks.math.columbia.edu/tag/0C3H).

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Canonical.lean
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of R))] (n : ℕ)
  [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]

local notation "fit₀(" M ")" =>
  Scheme.Modules.fittingIdeal M
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0

/-- The cokernels of the cotangent map and its top exterior power have the same zeroth
Fitting ideal. -/
theorem fittingIdeal_zero_cokernel_canonicalBundleMap :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    fit₀(cokernel (f.canonicalBundleMap R n).hom) = ramificationIdealSheaf R f := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of R))
  let W : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf n
  let E := (FiniteLocallyFreeSheaf.pullback f).obj
    (FiniteLocallyFreeSheaf.relativeDifferentials R Y)
  let F := FiniteLocallyFreeSheaf.relativeDifferentials R X
  have hE : E.obj = (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  have hF := FiniteLocallyFreeSheaf.relativeDifferentials_obj R X
  let c : E.obj ⟶ F.obj := eqToHom hE ≫ cotangentMap R f ≫ eqToHom hF.symm
  let eCot := cokernel.mapIso c (cotangentMap R f) (eqToIso hE) (eqToIso hF) (by simp [c])
  let P := Scheme.Modules.pullback f
  let C := (Scheme.Modules.pullbackExteriorPowerComparison f n).app (Y.relativeDifferentials R)
  have hL : ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n)).obj =
      P.obj (differentialForms R (Y ↘ Spec (.of R)) n) := by
    rw [InvertibleSheaf.pullback_obj_obj, Scheme.canonicalBundle_obj]
  let eL := eqToIso hL ≪≫ P.mapIso (eqToIso (differentialForms_def R Y n)) ≪≫
    asIso C ≪≫ W.mapIso (eqToIso hE.symm)
  let eK := eqToIso (X.canonicalBundle_obj R n) ≪≫ eqToIso (differentialForms_def R X n) ≪≫
    W.mapIso (eqToIso hF.symm)
  have hc : eqToHom hE.symm ≫ c = cotangentMap R f ≫ eqToHom hF.symm := by simp [c]
  let eForms := cokernel.mapIso (f.canonicalBundleMap R n).hom (W.map c) eL eK (by
    let dX := eqToIso (differentialForms_def R X n)
    let kX := eqToIso (X.canonicalBundle_obj R n)
    have hTail :
        W.map (cotangentMap R f) ≫ dX.inv ≫ kX.inv ≫ kX.hom ≫ dX.hom ≫
          W.map (eqToHom hF.symm) =
        W.map (eqToHom hE.symm) ≫ W.map c := by
      rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← W.map_comp, ← W.map_comp, hc]
    rw [Scheme.Hom.canonicalBundleMap_hom, differentialFormsPullbackHom_def]
    dsimp only [eL, eK, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, asIso_hom]
    -- State all compositions in `X.Modules` to normalize the exterior-power transports.
    change (eqToHom hL ≫ P.map (eqToHom (differentialForms_def R Y n)) ≫ C ≫
      W.map (cotangentMap R f) ≫ dX.inv ≫ kX.inv) ≫
        kX.hom ≫ dX.hom ≫ W.map (eqToHom hF.symm) =
      (eqToHom hL ≫ P.map (eqToHom (differentialForms_def R Y n)) ≫ C ≫
        W.map (eqToHom hE.symm)) ≫ W.map c
    simpa only [Category.assoc] using
      congrArg (fun m ↦ eqToHom hL ≫ P.map (eqToHom (differentialForms_def R Y n)) ≫ C ≫ m)
        hTail)
  have hrankE (x : X) : E.rank x = n :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply f _ x).trans
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n (f x))
  rw [ramificationIdealSheaf_eq_fittingIdeal_cokernel]
  calc
    _ = _ := Scheme.Modules.fittingIdeal_congr _ eForms 0
    _ = _ := Scheme.Modules.fittingIdeal_zero_cokernel_exteriorPower c hrankE
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n)
    _ = _ := Scheme.Modules.fittingIdeal_congr _ eCot 0

/-- The ramification ideal is the image of the pullback on top differential forms after
tensoring by the dual of the source canonical line bundle. -/
theorem ramificationIdealSheaf_eq_imageIdealSheaf_canonicalBundleMap :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ramificationIdealSheaf R f =
      (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
        (X.canonicalBundle R n) (f.canonicalBundleMap R n).hom).imageIdealSheaf := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  let L := (InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n)
  let K := X.canonicalBundle R n
  let d := (f.canonicalBundleMap R n).hom
  let φ := InvertibleSheaf.twistedToUnit L K d
  calc
    _ = fit₀(cokernel d) := (fittingIdeal_zero_cokernel_canonicalBundleMap R f n).symm
    _ = fit₀(cokernel d ⊗ (InvertibleSheaf.dual K).obj) :=
      (Scheme.Modules.fittingIdeal_tensor_of_isInvertible _ _ 0).symm
    _ = fit₀(cokernel φ) := (Scheme.Modules.fittingIdeal_congr _
      (InvertibleSheaf.cokernelTwistedToUnitIso L K d) 0).symm
    _ = _ := (Scheme.Modules.Hom.imageIdealSheaf_eq_fittingIdeal_cokernel φ).symm

/-- The twisted pullback on top forms identifies its source with the effective Cartier
ramification ideal. -/
def canonicalBundleTensorDualIsoRamificationIdeal :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
        (InvertibleSheaf.dual (X.canonicalBundle R n))).obj ≅ hI.toInvertibleSheaf.obj := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hI
  let L := (InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n)
  let K := X.canonicalBundle R n
  let φ := InvertibleSheaf.twistedToUnit L K (f.canonicalBundleMap R n).hom
  have hImage : ramificationIdealSheaf R f = φ.imageIdealSheaf :=
    ramificationIdealSheaf_eq_imageIdealSheaf_canonicalBundleMap R f n
  have : SheafOfModules.isInvertible X φ.imageIdealSheaf.sheaf :=
    (hImage ▸ hI).isInvertible_sheaf
  have : IsIso φ.toImageIdealSheaf :=
    Scheme.Modules.Hom.isIso_of_epi_of_isInvertible φ.toImageIdealSheaf
  exact asIso φ.toImageIdealSheaf ≪≫
    eqToIso ((congrArg Scheme.IdealSheafData.sheaf hImage).symm.trans
      hI.toInvertibleSheaf_obj.symm)

/-- The isomorphism with the effective Cartier ramification ideal factors the twisted
pullback on top forms through its canonical inclusion in the structure sheaf. -/
@[simp]
lemma canonicalBundleTensorDualIsoRamificationIdeal_hom_ι :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      (canonicalBundleTensorDualIsoRamificationIdeal R f n hI).hom ≫
          eqToHom hI.toInvertibleSheaf_obj ≫ (ramificationIdealSheaf R f).sheafι =
        InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
          (X.canonicalBundle R n) (f.canonicalBundleMap R n).hom := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hI
  let φ := InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
    (X.canonicalBundle R n) (f.canonicalBundleMap R n).hom
  have hImage : ramificationIdealSheaf R f = φ.imageIdealSheaf :=
    ramificationIdealSheaf_eq_imageIdealSheaf_canonicalBundleMap R f n
  have square := eqToHom_naturality (f := Scheme.IdealSheafData.sheaf)
    (g := fun _ ↦ 𝟙_ X.Modules) (fun I ↦ I.sheafι) hImage.symm
  have hι : eqToHom (congrArg Scheme.IdealSheafData.sheaf hImage).symm ≫
      (ramificationIdealSheaf R f).sheafι = φ.imageIdealSheaf.sheafι := by
    simpa only [eqToHom_refl, Category.comp_id] using square.symm
  -- Cancel the transports to the bundled ideal and then use the image factorization.
  unfold canonicalBundleTensorDualIsoRamificationIdeal
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom]
  -- Use the scheme-module category for the inclusion and both transports.
  change (φ.toImageIdealSheaf ≫ eqToHom ((congrArg Scheme.IdealSheafData.sheaf hImage).symm.trans
    hI.toInvertibleSheaf_obj.symm)) ≫ eqToHom hI.toInvertibleSheaf_obj ≫
    (ramificationIdealSheaf R f).sheafι = φ
  exact (Category.assoc _ _ _).trans
    ((congrArg (φ.toImageIdealSheaf ≫ ·) ((eqToHom_trans_assoc _ _ _).trans hι)).trans
      (Scheme.Modules.Hom.toImageIdealSheaf_ι φ))

/-- When the ramification ideal is effective Cartier, the source canonical bundle is the
pullback of the target canonical bundle tensored with the line bundle of the ramification
divisor, namely the dual of its ideal sheaf. -/
def canonicalBundleIsoPullbackTensorDualRamification :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      (X.canonicalBundle R n).obj ≅
        (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
          (InvertibleSheaf.dual hI.toInvertibleSheaf)).obj := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hI
  let L := (InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n)
  let K := X.canonicalBundle R n
  let I := hI.toInvertibleSheaf
  let e : L.obj ⊗ K.dual.obj ≅ I.obj :=
    (InvertibleSheaf.tensorProductObjIso L K.dual).symm ≪≫
      canonicalBundleTensorDualIsoRamificationIdeal R f n hI
  let tK := InvertibleSheaf.tensorRightDualEquivalence K
  let tI := InvertibleSheaf.tensorRightDualEquivalence I
  have hK : (tK.functor ⋙ tK.inverse).obj L.obj = (L.obj ⊗ K.dual.obj) ⊗ K.obj := by
    simp only [tK, Functor.comp_obj, InvertibleSheaf.tensorRightDualEquivalence_functor,
      InvertibleSheaf.tensorRightDualEquivalence_inverse]
    rfl
  have hIObj : (tI.inverse ⋙ tI.functor).obj K.obj = (K.obj ⊗ I.obj) ⊗ I.dual.obj := by
    simp only [tI, Functor.comp_obj, InvertibleSheaf.tensorRightDualEquivalence_functor,
      InvertibleSheaf.tensorRightDualEquivalence_inverse]
    rfl
  let e' : L.obj ≅ K.obj ⊗ I.obj :=
    tK.unitIso.app L.obj ≪≫ eqToIso hK ≪≫ (tensorRight K.obj).mapIso e ≪≫ β_ I.obj K.obj
  exact (tI.counitIso.app K.obj).symm ≪≫ eqToIso hIObj ≪≫ (tensorRight I.dual.obj).mapIso e'.symm ≪≫
    (InvertibleSheaf.tensorProductObjIso L I.dual).symm

/-- The canonical Picard class of the source is the pulled-back canonical class of the target
times the inverse class of the effective Cartier ramification ideal. -/
theorem mk_canonicalBundle_eq_pullback_mul_inv_ramification :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      LineBundleClass.mk (X.canonicalBundle R n) =
        LineBundleClass.pullback f (LineBundleClass.mk (Y.canonicalBundle R n)) *
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hI
  simpa only [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk] using
    LineBundleClass.mk_eq_mk_iff.mpr ⟨canonicalBundleIsoPullbackTensorDualRamification R f n hI⟩

end TauCeti.AlgebraicGeometry
