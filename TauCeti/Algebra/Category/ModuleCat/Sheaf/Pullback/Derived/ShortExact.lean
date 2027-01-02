/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Derived.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Double
import TauCeti.Algebra.Homology.Embedding.CochainComplex

/-!
# The derived pullback of the last term of a short exact sequence

Let `φ` be a morphism of ringed spaces with underlying map `f : Y ⟶ X`, and
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` a short exact sequence of sheaves of modules on `X`. The complex `M₁ ⟶ M₂`,
in the degrees `-1` and `0`, is a resolution of `M₃`, and this gives a comparison

`Lf^* M₃ ⟶ [f^* M₁ ⟶ f^* M₂]`

in the derived category (`TauCeti.SheafOfModules.derivedPullbackToDouble`). It is always an
isomorphism on homology in degree `0`. If `M₂` is flat, it also is in degree `-1`, and so the
homology of `Lf^* M₃` in degree `-1`, a `Tor₁`, is the kernel of `f^* M₁ ⟶ f^* M₂`. If the complex
`M₁ ⟶ M₂` is K-flat, for instance if `M₁` and `M₂` are flat, the comparison is an isomorphism.

## Main definitions

* `TauCeti.SheafOfModules.derivedPullbackToDouble`: the comparison, and
  `TauCeti.SheafOfModules.derivedPullbackIsoDouble` if `M₁ ⟶ M₂` is K-flat.
* `TauCeti.SheafOfModules.homologyNegOneDerivedPullbackIsoKernel`: for `M₂` flat, the homology of
  `Lf^* M₃` in degree `-1` is the kernel of `f^* M₁ ⟶ f^* M₂`.

## Main results

* `TauCeti.SheafOfModules.homologyZeroDerivedPullbackSingleIso_hom_app_eq`: in degree `0`, the
  identification of the homology of `Lf^* M₃` with `f^* M₃` is the one of the homology of
  `f^* M₁ ⟶ f^* M₂` with its cokernel `f^* M₃`.
* `TauCeti.SheafOfModules.isZero_homology_neg_one_derivedPullback_iff`: for `M₂` flat, the homology
  of `Lf^* M₃` in degree `-1` vanishes exactly when `f^* M₁ ⟶ f^* M₂` is a monomorphism.
* `TauCeti.SheafOfModules.isZero_homology_derivedPullback_of_ne`: if `M₁ ⟶ M₂` is K-flat, the
  homology of `Lf^* M₃` vanishes in the degrees other than `-1` and `0`.
-/

public section

noncomputable section

universe u w₁ w₂

open CategoryTheory DerivedCategory HomologicalComplex MonoidalCategory TopologicalSpace
open CategoryTheory.Limits hiding pullback
open SheafOfModules (pullback)

namespace TauCeti.SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (ringCatSheaf 𝒪X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (ringCatSheaf 𝒪Y))]
  {S : ShortComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X))} (hS : S.ShortExact)

/-- For a short exact sequence `M₁ ⟶ M₂ ⟶ M₃`, the comparison of `Lf^* M₃` with the complex
`f^* M₁ ⟶ f^* M₂` in the degrees `-1` and `0`, given by the comparison of the derived with the
termwise pullback of the resolution `M₁ ⟶ M₂` of `M₃`. -/
def derivedPullbackToDouble :
    (derivedPullback φ).obj ((singleFunctor _ 0).obj S.X₃) ⟶
      Q.obj (double ((pullback φ).map S.f) ComplexShape.up_rel_neg_one_zero) :=
  (derivedPullback φ).map (hS.singleIsoDouble ComplexShape.up_rel_neg_one_zero).hom ≫
    (Functor.leftDerivedComparison (derivedPullbackCounit φ)).app _ ≫
    Q.map (mapDoubleIso (pullback φ) S.f ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)).hom

/-- Through the isomorphism of `M₃` with its resolution `M₁ ⟶ M₂` in the derived category,
`derivedPullbackToDouble` is the comparison of the derived with the termwise pullback of this
resolution. -/
@[reassoc]
lemma map_singleIsoDouble_inv_comp_derivedPullbackToDouble :
    (derivedPullback φ).map (hS.singleIsoDouble ComplexShape.up_rel_neg_one_zero).inv ≫
        derivedPullbackToDouble φ hS =
      (Functor.leftDerivedComparison (derivedPullbackCounit φ)).app _ ≫
        Q.map (mapDoubleIso (pullback φ) S.f ComplexShape.up_rel_neg_one_zero
          (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)).hom := by
  rw [derivedPullbackToDouble, Iso.inv_hom_id_map_assoc]

/-- A functor `G` inverts `derivedPullbackToDouble` if it inverts the comparison of the derived with
the termwise pullback of the resolution `M₁ ⟶ M₂`. -/
private lemma isIso_map_derivedPullbackToDouble {D : Type*} [Category* D]
    (G : DerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪Y)) ⥤ D)
    [IsIso (G.map ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app
      (double S.f ComplexShape.up_rel_neg_one_zero)))] :
    IsIso (G.map (derivedPullbackToDouble φ hS)) := by
  rw [derivedPullbackToDouble, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The comparison `derivedPullbackToDouble` is an isomorphism on homology in degree `0`. -/
instance isIso_homologyFunctor_zero_map_derivedPullbackToDouble :
    IsIso ((homologyFunctor _ 0).map (derivedPullbackToDouble φ hS)) :=
  have := isIso_homology_map_leftDerivedComparison_app_of_isStrictlyLE φ
    (double S.f ComplexShape.up_rel_neg_one_zero) 0
  isIso_map_derivedPullbackToDouble φ hS _

/-- If `M₂` is flat, the comparison `derivedPullbackToDouble` is an isomorphism on homology in
degree `-1`. -/
instance isIso_homologyFunctor_neg_one_map_derivedPullbackToDouble
    [PreservesFiniteLimits (tensorLeft S.X₂)] :
    IsIso ((homologyFunctor _ (-1)).map (derivedPullbackToDouble φ hS)) :=
  have : PreservesFiniteLimits
      (tensorLeft ((double S.f ComplexShape.up_rel_neg_one_zero).X 0)) :=
    preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso
      (doubleXIso₁ S.f ComplexShape.up_rel_neg_one_zero (by lia)).symm)
  have := isIso_homology_map_leftDerivedComparison_app_of_flat φ
    (double S.f ComplexShape.up_rel_neg_one_zero) (neg_add_cancel (1 : ℤ))
  isIso_map_derivedPullbackToDouble φ hS _

/-- If the complex `M₁ ⟶ M₂` is K-flat, the comparison `derivedPullbackToDouble` is an
isomorphism. -/
instance isIso_derivedPullbackToDouble
    [CochainComplex.IsKFlat (double S.f ComplexShape.up_rel_neg_one_zero)] :
    IsIso (derivedPullbackToDouble φ hS) :=
  have : IsIso ((𝟭 _).map ((Functor.leftDerivedComparison (derivedPullbackCounit φ)).app
      (double S.f ComplexShape.up_rel_neg_one_zero))) :=
    isIso_leftDerivedComparison_derivedPullbackCounit_app φ _
  isIso_map_derivedPullbackToDouble φ hS (𝟭 _)

/-- If the complex `M₁ ⟶ M₂` is K-flat, for instance if `M₁` and `M₂` are flat, then `Lf^* M₃` is
represented by the complex `f^* M₁ ⟶ f^* M₂` in the degrees `-1` and `0`. -/
def derivedPullbackIsoDouble
    [CochainComplex.IsKFlat (double S.f ComplexShape.up_rel_neg_one_zero)] :
    (derivedPullback φ).obj ((singleFunctor _ 0).obj S.X₃) ≅
      Q.obj (double ((pullback φ).map S.f) ComplexShape.up_rel_neg_one_zero) :=
  asIso (derivedPullbackToDouble φ hS)

@[simp]
lemma derivedPullbackIsoDouble_hom
    [CochainComplex.IsKFlat (double S.f ComplexShape.up_rel_neg_one_zero)] :
    (derivedPullbackIsoDouble φ hS).hom = derivedPullbackToDouble φ hS :=
  (rfl)

/-- If `M₂` is flat, the homology of `Lf^* M₃` in degree `-1` is the kernel of `f^* M₁ ⟶ f^* M₂`. -/
def homologyNegOneDerivedPullbackIsoKernel [PreservesFiniteLimits (tensorLeft S.X₂)] :
    (homologyFunctor _ (-1)).obj ((derivedPullback φ).obj ((singleFunctor _ 0).obj S.X₃)) ≅
      kernel ((pullback φ).map S.f) :=
  asIso ((homologyFunctor _ (-1)).map (derivedPullbackToDouble φ hS)) ≪≫
    (homologyFunctorFactors _ (-1)).app _ ≪≫
    doubleHomologyIso₀ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
      (limit.isLimit _)

/-- The isomorphism `homologyNegOneDerivedPullbackIsoKernel` is induced by the comparison of
`Lf^* M₃` with the complex `f^* M₁ ⟶ f^* M₂`, whose homology in degree `-1` is the kernel. -/
lemma homologyNegOneDerivedPullbackIsoKernel_hom [PreservesFiniteLimits (tensorLeft S.X₂)] :
    (homologyNegOneDerivedPullbackIsoKernel φ hS).hom =
      (homologyFunctor _ (-1)).map (derivedPullbackToDouble φ hS) ≫
        (homologyFunctorFactors _ (-1)).hom.app _ ≫
        (doubleHomologyIso₀ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
          (limit.isLimit _)).hom :=
  (rfl)

include hS in
/-- If `M₂` is flat, the homology of `Lf^* M₃` in degree `-1` vanishes exactly when
`f^* M₁ ⟶ f^* M₂` is a monomorphism. -/
theorem isZero_homology_neg_one_derivedPullback_iff [PreservesFiniteLimits (tensorLeft S.X₂)] :
    IsZero ((homologyFunctor _ (-1)).obj
        ((derivedPullback φ).obj ((singleFunctor _ 0).obj S.X₃))) ↔
      Mono ((pullback φ).map S.f) := by
  rw [(homologyNegOneDerivedPullbackIsoKernel φ hS).isZero_iff,
    ← Preadditive.mono_iff_isZero_kernel]

/-- The isomorphism of the homology of `Lf^* M₃` in degree `0` with `f^* M₃` is induced by the
comparison of `Lf^* M₃` with the complex `f^* M₁ ⟶ f^* M₂`, whose homology in degree `0` is the
cokernel `f^* M₃`. -/
theorem homologyZeroDerivedPullbackSingleIso_hom_app_eq :
    (homologyZeroDerivedPullbackSingleIso φ).hom.app S.X₃ =
      (homologyFunctor _ 0).map (derivedPullbackToDouble φ hS) ≫
        (homologyFunctorFactors _ 0).hom.app _ ≫
        (doubleHomologyIso₁ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
          (isColimitCoforkMapOfIsColimit' (pullback φ) S.zero hS.gIsCokernel)).hom := by
  have hne := ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero
  -- the homology functors on complexes and on the derived category agree, compatibly with
  -- `mapDoubleIso`
  have h := (homologyFunctorFactors (SheafOfModules.{u} (ringCatSheaf 𝒪Y)) 0).hom.naturality
    (mapDoubleIso (pullback φ) S.f ComplexShape.up_rel_neg_one_zero hne).hom
  rw [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h
  -- replace `M₃` by its resolution `M₁ ⟶ M₂`, on which both sides are induced by the comparison of
  -- the derived with the termwise pullback
  rw [← cancel_epi ((homologyFunctor _ 0).map ((derivedPullback φ).map
      (hS.singleIsoDouble ComplexShape.up_rel_neg_one_zero).inv)), ← Functor.map_comp_assoc,
    map_singleIsoDouble_inv_comp_derivedPullbackToDouble, hS.singleIsoDouble_inv,
    map_comp_homologyZeroDerivedPullbackSingleIso_hom_app, Functor.map_comp_assoc, reassoc_of% h]
  -- it remains to compare the map from `f^* M₁ ⟶ f^* M₂` to its cokernel `f^* M₃` on homology
  rw [map_doubleToSingle_comp_singleMapHomologicalComplex_hom, homologyMap_comp, Category.assoc,
    homologyFunctorSingleIso_hom_app,
    homologyMap_doubleToSingle_comp_singleObjHomologySelfIso_hom _ hne _ _ _
      (isColimitCoforkMapOfIsColimit' (pullback φ) S.zero hS.gIsCokernel)]

include hS in
/-- If the complex `M₁ ⟶ M₂` is K-flat, for instance if `M₁` and `M₂` are flat, the homology of
`Lf^* M₃` vanishes in the degrees other than `-1` and `0`. -/
theorem isZero_homology_derivedPullback_of_ne
    [CochainComplex.IsKFlat (double S.f ComplexShape.up_rel_neg_one_zero)]
    {n : ℤ} (hn₁ : n ≠ -1) (hn₀ : n ≠ 0) :
    IsZero ((homologyFunctor _ n).obj
      ((derivedPullback φ).obj ((singleFunctor _ 0).obj S.X₃))) :=
  (isZero_double_homology (h₀ := hn₁) (h₁ := hn₀) ..).of_iso
    ((homologyFunctor _ n).mapIso (derivedPullbackIsoDouble φ hS) ≪≫
      (homologyFunctorFactors _ n).app _)

end TauCeti.SheafOfModules
