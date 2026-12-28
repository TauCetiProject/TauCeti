/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.OriginDivisor
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne.OriginMumford
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor
public import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford.OriginDivisor

/-!
# The theta line bundle on a genus-one Jacobian

The theta divisor of a genus-one curve is the origin of its Jacobian. Its line bundle has
degree one and is ample. On every test scheme its normalized Mumford family represents
the relative Abel–Jacobi class of the inverse point of the Jacobian, viewed as a pointed curve.
The normalized theta family is represented by the general zero-section Mumford isomorphism
of the Jacobian. The theta line-bundle class commutes with extension of the ground field.

## References

* J. S. Milne, *Jacobian Varieties*, Section 6.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.GroupScheme

universe u

noncomputable section

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ X ↘ Spec (.of k) = 𝟙 _)

local notation "J" => jacobian (X ↘ Spec (CommRingCat.of k))
local notation "h₀" => (AbelianVariety.zeroSection_comp_toOver_hom J)

/-- In genus one, the theta line-bundle class equals the class of the origin divisor. -/
theorem mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one (hg : X.genus k = 1) :
    letI : SmoothOfRelativeDimension 1 (J).toOver.hom :=
      hg ▸ X.smoothOfRelativeDimension_jacobian
    LineBundleClass.mk (thetaLineBundle k X hx₀ (by omega)) =
      LineBundleClass.mk (sectionDivisorLineBundle h₀ 1) := by
  have : SmoothOfRelativeDimension 1 (J).toOver.hom := hg ▸ X.smoothOfRelativeDimension_jacobian
  rw [mk_thetaLineBundle k X hx₀ _ (isEffectiveCartier_thetaDivisor k X hx₀ (by omega)),
    mk_sectionDivisorLineBundle_eq_inv_pow, pow_one]
  exact congrArg Inv.inv (LineBundleClass.mk_toInvertibleSheaf_congr _ _
    (thetaDivisor_of_genus_eq_one k X hx₀ hg))

/-- The line bundle of the theta divisor has degree one on a genus-one Jacobian. -/
theorem eulerDegree_mk_thetaLineBundle_of_genus_eq_one (hg : X.genus k = 1) :
    letI : (J).toScheme.Over (Spec (.of k)) := ⟨(J).toOver.hom⟩
    LineBundleClass.eulerDegree k
      (LineBundleClass.mk (thetaLineBundle k X hx₀ (by omega))) = 1 := by
  let : (J).toScheme.Over (Spec (.of k)) := ⟨(J).toOver.hom⟩
  have : SmoothOfRelativeDimension 1 (J).toOver.hom := hg ▸ X.smoothOfRelativeDimension_jacobian
  rw [mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one X hx₀ hg]
  exact (J).eulerDegree_mk_sectionDivisorLineBundle_zeroSection 1

/-- The line bundle of the theta divisor is ample on a genus-one Jacobian. -/
theorem isAmple_mk_thetaLineBundle_of_genus_eq_one (hg : X.genus k = 1) :
    (LineBundleClass.mk (thetaLineBundle k X hx₀ (by omega))).IsAmple := by
  have : SmoothOfRelativeDimension 1 (J).toOver.hom := hg ▸ X.smoothOfRelativeDimension_jacobian
  rw [mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one X hx₀ hg]
  exact (J).isAmple_mk_sectionDivisorLineBundle_zeroSection Nat.zero_lt_one

/-- On every test scheme, the Mumford family of the genus-one theta line bundle classifies the
relative class of the graph of the inverse point minus the origin divisor. -/
theorem rigidifiedPicardFunctorIso_hom_app_mumfordPicardMap_thetaLineBundle_of_genus_eq_one
    (hg : X.genus k = 1) {T : Over (Spec (.of k))} (a : T ⟶ (J).toOver) :
    (rigidifiedPicardFunctorIso (J).toOver.hom η[(J).toOver].left
      (η[(J).toOver].w.trans Over.tensorUnit_hom)).hom.app (op T)
        ((mumfordPicardMap (thetaLineBundle k X hx₀ (by omega))).app (op T) ⟨a⟩) =
      letI : SmoothOfRelativeDimension 1 (J).toOver.hom :=
        hg ▸ X.smoothOfRelativeDimension_jacobian
      (abelJacobiMap (J).toOver.hom (η[(J).toOver].w.trans Over.tensorUnit_hom)).app (op T)
        ⟨(a⁻¹ : T ⟶ (J).toOver)⟩ := by
  have : SmoothOfRelativeDimension 1 (J).toOver.hom := hg ▸ X.smoothOfRelativeDimension_jacobian
  rw [TauCeti.GroupScheme.mumfordPicardMap_congr
    (mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one X hx₀ hg)]
  simpa only [pow_one] using
    rigidifiedPicardFunctorIso_hom_app_mumfordPicardMap_sectionDivisorLineBundle_one_left a 1

section Represented

variable (hg : X.genus k = 1) {P : Over (Spec (.of k))}
  (hPic : (letI : SmoothOfRelativeDimension 1 (jacobian (X ↘ Spec (.of k))).toOver.hom :=
      hg ▸ X.smoothOfRelativeDimension_jacobian
    ((relativePicardDegreeZeroFppfSheaf (jacobian (X ↘ Spec (.of k))).toOver.hom).obj ⋙
      forget AddCommGrpCat).RepresentableBy P))

/-- On every test scheme, the zero-section Mumford isomorphism of the Jacobian represents the
sheafified normalized family of the genus-one theta line bundle. -/
theorem homEquiv_comp_zeroSectionMumfordIso_eq_mumfordPicardSheafMap_thetaLineBundle_of_genus_eq_one
    {T : Over (Spec (.of k))} (a : T ⟶ (J).toOver) :
    letI : SmoothOfRelativeDimension 1 (J).toOver.hom :=
      hg ▸ X.smoothOfRelativeDimension_jacobian
    (relativePicardDegreeZeroFppfSheafι (J).toOver.hom).hom.app (op T)
      (hPic.homEquiv (a ≫ ((J).zeroSectionMumfordIso hPic).hom)) =
    (TauCeti.GroupScheme.mumfordPicardSheafMap (thetaLineBundle k X hx₀ (by omega))).app (op T)
      ⟨a⟩ := by
  have : SmoothOfRelativeDimension 1 (J).toOver.hom := hg ▸ X.smoothOfRelativeDimension_jacobian
  calc
    _ = (TauCeti.GroupScheme.mumfordPicardSheafMap (sectionDivisorLineBundle h₀ 1)).app (op T)
          ⟨a⟩ :=
        (J).relativePicardDegreeZeroFppfSheafι_hom_app_homEquiv_comp_zeroSectionMumfordIso_hom
          hPic a
    _ = _ := by
        rw [TauCeti.GroupScheme.mumfordPicardSheafMap_app,
          TauCeti.GroupScheme.mumfordPicardSheafMap_app,
          ← TauCeti.GroupScheme.mumfordPicardMap_congr
            (mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one X hx₀ hg)]

end Represented

section FieldExtension

open scoped PullbackFirstProjection FieldValuedPullback

variable (K : Type u) [Field K] [Algebra k K]

local notation "f" => (X ↘ Spec (CommRingCat.of k))
local notation "b" => (Spec.map (CommRingCat.ofHom (algebraMap k K)))
local notation "XK" => pullback b f
local notation "fK" => pullback.fst b f
local notation "JK" => jacobian fK
local notation "e" => jacobianBaseChangeIso f K
local notation "πJ" => (AbelianVariety.Hom.toSchemeHom (Iso.hom e) ≫ AbelianVariety.baseChangeπ J K)
local notation "hK" => (AbelianVariety.zeroSection_comp_toOver_hom JK)

/-- Under the canonical Jacobian base-change isomorphism, the genus-one theta line-bundle class
of the base-changed pointed curve is the pullback of the original theta line-bundle class. -/
theorem pullback_mk_thetaLineBundle_of_genus_eq_one (hg : X.genus k = 1) :
    let hgK : Scheme.genus K XK = 1 := by
      have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
      exact (genus_eq_of_isPullback_of_smooth (K := K) (Y := XK)
        (IsPullback.of_hasPullback b f).flip).trans hg
    letI : GeometricallyConnected (XK ↘ Spec (.of K)) :=
      inferInstanceAs (GeometricallyConnected fK)
    LineBundleClass.pullback πJ (LineBundleClass.mk (thetaLineBundle k X hx₀ (by omega))) =
      LineBundleClass.mk (thetaLineBundle K XK
        (baseChangeSection_fst f x₀ hx₀ (Over.mk b))
        (hgK.symm ▸ Nat.zero_lt_one)) := by
  intro hgK
  have : GeometricallyConnected (XK ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected fK)
  have : SmoothOfRelativeDimension 1 (J).toOver.hom := hg ▸ X.smoothOfRelativeDimension_jacobian
  have : SmoothOfRelativeDimension 1 (JK).toOver.hom :=
    Eq.mp (congrArg (fun n ↦ SmoothOfRelativeDimension n (JK).toOver.hom) hgK)
      ((XK).smoothOfRelativeDimension_jacobian (k := K))
  rw [mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one X hx₀ hg,
    mk_thetaLineBundle_eq_mk_sectionDivisorLineBundle_of_genus_eq_one XK
      (baseChangeSection_fst f x₀ hx₀ _) hgK,
    LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso
    (pullbackSectionDivisorLineBundleIso h₀ 1
    (isPullback_jacobianBaseChangeIso_comp_baseChangeπ f K) hK
    (zeroSection_comp_jacobianBaseChangeIso_comp_baseChangeπ f K))⟩

end FieldExtension

end

end TauCeti.AlgebraicGeometry
