/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType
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

/-- The ramification ideal is the zeroth Fitting ideal of the cokernel of the pullback on top
differential forms. -/
theorem ramificationIdealSheaf_eq_fittingIdeal_cokernel_canonicalBundleMap :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ramificationIdealSheaf R f =
      (cokernel (f.canonicalBundleMap R n).hom).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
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
  -- `differentialForms_def` applies `SheafOfModules.exteriorPower` to an `X.Modules` object, well
  -- typed only after unfolding `Scheme.Modules`; `hD` restates it with `W`, inside `X.Modules`.
  have hD : differentialForms R (X ↘ Spec (.of R)) n = W.obj (X.relativeDifferentials R) :=
    differentialForms_def R X n
  -- On canonical bundles, pulling back top forms is the top exterior power of the cotangent map.
  have hTop : (f.canonicalBundleMap R n).hom ≫
      (eqToHom (X.canonicalBundle_obj R n) ≫ eqToHom hD) =
      (eqToHom hL ≫ P.map (eqToHom (differentialForms_def R Y n)) ≫ C) ≫
        W.map (cotangentMap R f) := by
    rw [Scheme.Hom.canonicalBundleMap_hom, differentialFormsPullbackHom_def]
    -- The unfolded composite mixes `X.Modules` and `SheafOfModules` instances; restate it by `hD`.
    change eqToHom hL ≫ P.map (eqToHom (differentialForms_def R Y n)) ≫ C ≫
        W.map (cotangentMap R f) ≫ eqToHom hD.symm ≫ eqToHom (X.canonicalBundle_obj R n).symm ≫
          eqToHom (X.canonicalBundle_obj R n) ≫ eqToHom hD =
      eqToHom hL ≫ P.map (eqToHom (differentialForms_def R Y n)) ≫ C ≫ W.map (cotangentMap R f)
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hc : cotangentMap R f ≫ eqToHom hF.symm = eqToHom hE.symm ≫ c := by simp [c]
  -- Stack `hTop` on the image of the transport square `hc` under `W`.
  have hForms := Scheme.Modules.fittingIdeal_cokernel_congr
    (f := (f.canonicalBundleMap R n).hom) (g := W.map c)
    ((eqToIso hL ≪≫ P.mapIso (eqToIso (differentialForms_def R Y n)) ≪≫ asIso C) ≪≫
      W.mapIso (eqToIso hE.symm))
    ((eqToIso (X.canonicalBundle_obj R n) ≪≫ eqToIso hD) ≪≫ W.mapIso (eqToIso hF.symm))
    (CommSq.vert_comp ⟨hTop⟩ ((CommSq.mk hc).map W)).w 0
  have hrankE (x : X) : E.rank x = n :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply f _ x).trans
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n (f x))
  rw [ramificationIdealSheaf_eq_fittingIdeal_cokernel, eq_comm]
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
  exact (ramificationIdealSheaf_eq_fittingIdeal_cokernel_canonicalBundleMap R f n).trans
    (InvertibleSheaf.imageIdealSheaf_twistedToUnit _ _ _).symm

/-- The twisted pullback on top forms identifies its source with the effective Cartier
ramification ideal. -/
def pullbackCanonicalBundleTensorCanonicalBundleDualIsoRamificationIdeal :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback f).obj (Y.canonicalBundle R n))
        (InvertibleSheaf.dual (X.canonicalBundle R n))).obj ≅ hI.toInvertibleSheaf.obj := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  exact fun hI ↦ InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf _ hI
    (ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap R f n).symm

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
  rw [← Scheme.IdealSheafData.sheafιUnit_def]
  exact InvertibleSheaf.tensorProductDualIsoOfImageIdealSheaf_hom_sheafιUnit _ hI _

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
  exact fun hI ↦ InvertibleSheaf.isoTensorProductDualOfImageIdealSheaf _ hI
    (ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap R f n).symm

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
