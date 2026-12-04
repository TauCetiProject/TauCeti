/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.FittingIdeal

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

/-- The cokernels of the cotangent map and its top exterior power have the same zeroth
Fitting ideal. -/
theorem fittingIdeal_zero_cokernel_canonicalBundleMap :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    (cokernel (f.canonicalBundleMap R n).hom).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 =
      ramificationIdealSheaf R f := by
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
  have hForms := Scheme.Modules.fittingIdeal_cokernel_congr
      (f := (f.canonicalBundleMap R n).hom) (g := W.map c) eL eK (by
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
        hTail) 0
  have hrankE (x : X) : E.rank x = n :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply f _ x).trans
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n (f x))
  rw [ramificationIdealSheaf_eq_fittingIdeal_cokernel]
  calc
    _ = _ := hForms
    _ = _ := Scheme.Modules.fittingIdeal_zero_cokernel_exteriorPower_top c hrankE
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n)
    _ = _ := Scheme.Modules.fittingIdeal_cokernel_congr (f := c) (g := cotangentMap R f)
      (eqToIso hE) (eqToIso hF) (by simp [c]) 0

/-- The ramification ideal is the image of the pullback on top differential forms after
tensoring by the dual of the source canonical line bundle. -/
theorem ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ramificationIdealSheaf R f =
      (InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
        (X.canonicalBundle R n) (f.canonicalBundleMap R n).hom).imageIdealSheaf := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  exact (fittingIdeal_zero_cokernel_canonicalBundleMap R f n).symm.trans
    (InvertibleSheaf.imageIdealSheaf_twistedToUnit _ _ _).symm

/-- The twisted pullback on top forms identifies its source with the effective Cartier
ramification ideal. -/
def pullbackCanonicalBundleTensorCanonicalBundleDualIsoRamificationIdeal :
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
    ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap R f n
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
lemma pullbackCanonicalBundleTensorCanonicalBundleDualIsoRamificationIdeal_hom_ι :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      (pullbackCanonicalBundleTensorCanonicalBundleDualIsoRamificationIdeal R f n hI).hom ≫
          eqToHom hI.toInvertibleSheaf_obj ≫ (ramificationIdealSheaf R f).sheafι =
        InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
          (X.canonicalBundle R n) (f.canonicalBundleMap R n).hom := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hI
  let φ := InvertibleSheaf.twistedToUnit ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
    (X.canonicalBundle R n) (f.canonicalBundleMap R n).hom
  have hImage : ramificationIdealSheaf R f = φ.imageIdealSheaf :=
    ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap R f n
  have hι : eqToHom (congrArg Scheme.IdealSheafData.sheaf hImage).symm ≫
      (ramificationIdealSheaf R f).sheafι = φ.imageIdealSheaf.sheafι := by
    simpa only [Scheme.IdealSheafData.sheafιUnit_def] using
      Scheme.IdealSheafData.eqToHom_sheafιUnit hImage.symm
  -- Cancel the transports to the bundled ideal and then use the image factorization.
  unfold pullbackCanonicalBundleTensorCanonicalBundleDualIsoRamificationIdeal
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
def canonicalBundleIsoPullbackTensorDualRamificationIdeal :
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
      pullbackCanonicalBundleTensorCanonicalBundleDualIsoRamificationIdeal R f n hI
  let tK := InvertibleSheaf.tensorRightDualEquivalence K
  let tI := InvertibleSheaf.tensorRightDualEquivalence I
  have hK : (tK.functor ⋙ tK.inverse).obj L.obj = (L.obj ⊗ K.dual.obj) ⊗ K.obj := by
    simp only [tK, Functor.comp_obj, InvertibleSheaf.tensorRightDualEquivalence_functor,
      InvertibleSheaf.tensorRightDualEquivalence_inverse, Functor.flip_obj_obj,
      curriedTensor_obj_obj]
  have hIObj : (tI.inverse ⋙ tI.functor).obj K.obj = (K.obj ⊗ I.obj) ⊗ I.dual.obj := by
    simp only [tI, Functor.comp_obj, InvertibleSheaf.tensorRightDualEquivalence_functor,
      InvertibleSheaf.tensorRightDualEquivalence_inverse, Functor.flip_obj_obj,
      curriedTensor_obj_obj]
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
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨canonicalBundleIsoPullbackTensorDualRamificationIdeal R f n hI⟩

end TauCeti.AlgebraicGeometry
