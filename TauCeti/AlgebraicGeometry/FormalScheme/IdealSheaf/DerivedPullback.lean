/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.DerivedShortExact
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf.Pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-!
# Derived inverse images of structure sheaves of closed formal subschemes

Let `𝒥` be an ideal sheaf on a formal scheme `X` and `f : Z ⟶ X` a morphism. The two-term complex
`𝒥 ⟶ 𝒪_X`, in degrees `-1` and `0`, is a resolution of the structure sheaf `𝒪_X ⧸ 𝒥` of `V(𝒥)`.
This gives a comparison

`Lf^* (𝒪_X ⧸ 𝒥) ⟶ [f^* 𝒥 ⟶ f^* 𝒪_X]`

in the derived category, the case of the short exact sequence `𝒥 ⟶ 𝒪_X ⟶ 𝒪_X ⧸ 𝒥` of
`TauCeti.SheafOfModules.derivedPullbackToDouble`. It need not be an isomorphism, but it is one on
homology in the degrees `-1` and `0`, since `𝒪_X` is flat. So the sheaf `Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)`, the
homology of `Lf^* (𝒪_X ⧸ 𝒥)` in degree `-1`, is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`, and the homology in
degree `0` is the structure sheaf `𝒪_Z ⧸ 𝒥 𝒪_Z` of `f⁻¹ V(𝒥)`.

If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if `𝒥` is flat
(`TauCeti.FormalScheme.IdealSheafData.isKFlat_double_ι`), the comparison is an isomorphism
(`TauCeti.SheafOfModules.derivedPullbackIsoDouble`), and so the sheaves `Torₙ(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanish
for `n ≠ 0, 1`.

## Main definitions

* `TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιHomologyNegOneIsoKernel`: the
  homology of `Lf^* (𝒪_X ⧸ 𝒥)` in degree `-1` is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`.
* `TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιHomologyZeroIsoCokernel`: the
  homology of `Lf^* (𝒪_X ⧸ 𝒥)` in degree `0` is `𝒪_Z ⧸ 𝒥 𝒪_Z`.

## Main results

* `TauCeti.FormalScheme.IdealSheafData.isZero_homology_neg_one_derivedPullback_cokernel_ι_iff`:
  `Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z) = 0` exactly when `f^* 𝒥 ⟶ f^* 𝒪_X` is a monomorphism.
* `TauCeti.FormalScheme.IdealSheafData.isZero_homology_derivedPullback_cokernel_ι_of_ne`: the
  homology vanishes in the degrees other than `-1` and `0` if `𝒥 ⟶ 𝒪_X` is K-flat.
-/

public section

open CategoryTheory Limits HomologicalComplex MonoidalCategory

universe w w' u

namespace TauCeti.FormalScheme.IdealSheafData

open _root_.SheafOfModules.Submodule TauCeti.SheafOfModules

variable {X Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData} {f : Z ⟶ X}

/-- The structure sheaf of a formal scheme is flat. -/
instance preservesFiniteLimits_tensorLeft_unit :
    PreservesFiniteLimits (tensorLeft (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :=
  SheafOfModules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf) _
    (isFiniteLocallyFree_unit X)

/-- The middle term of the short exact sequence `𝒥 ⟶ 𝒪_X ⟶ 𝒪_X ⧸ 𝒥` is flat. -/
private instance : PreservesFiniteLimits (tensorLeft (ShortComplex.cokernelSequence 𝒥.ι).X₂) :=
  preservesFiniteLimits_tensorLeft_unit

/-- If the ideal sheaf `𝒥` is flat, for instance if it is the ideal sheaf of an effective Cartier
divisor, the complex `𝒥 ⟶ 𝒪_X` is K-flat. -/
instance isKFlat_double_ι [PreservesFiniteLimits (tensorLeft 𝒥.toSheafOfModules)] :
    CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) :=
  CochainComplex.isKFlat_double_of_flat 𝒥.ι _

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Z.Modules]

variable (𝒥 f) in
/-- **`Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)` is a kernel.** The homology in degree `-1` of the derived inverse image
`Lf^* (𝒪_X ⧸ 𝒥)` is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`. -/
noncomputable def derivedPullbackCokernelιHomologyNegOneIsoKernel :
    (DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι))) ≅
      kernel ((Modules.pullback f).map 𝒥.ι) :=
  -- `Modules.pullback f` is by definition the inverse image along `toRingCatSheafHom f`
  homologyNegOneDerivedPullbackIsoKernel (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
    (cokernelSequence_shortExact 𝒥.ι)

/-- The isomorphism `derivedPullbackCokernelιHomologyNegOneIsoKernel` is induced by the comparison
of `Lf^* (𝒪_X ⧸ 𝒥)` with the complex `f^* 𝒥 ⟶ f^* 𝒪_X`, whose homology in degree `-1` is the
kernel. -/
@[simp]
theorem derivedPullbackCokernelιHomologyNegOneIsoKernel_hom :
    (derivedPullbackCokernelιHomologyNegOneIsoKernel 𝒥 f).hom =
      (DerivedCategory.homologyFunctor Z.Modules (-1)).map
          (derivedPullbackToDouble (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
            (cokernelSequence_shortExact 𝒥.ι)) ≫
        (DerivedCategory.homologyFunctorFactors Z.Modules (-1)).hom.app _ ≫
        (doubleHomologyIso₀ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
          (limit.isLimit _)).hom :=
  homologyNegOneDerivedPullbackIsoKernel_hom (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
    (cokernelSequence_shortExact 𝒥.ι)

/-- The sheaf `Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanishes exactly when the inverse image of the inclusion
`𝒥 ⟶ 𝒪_X` is a monomorphism. -/
theorem isZero_homology_neg_one_derivedPullback_cokernel_ι_iff :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) ↔
      Mono ((Modules.pullback f).map 𝒥.ι) :=
  isZero_homology_neg_one_derivedPullback_iff (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
    (toRingCatSheafHom f) (cokernelSequence_shortExact 𝒥.ι)

variable (𝒥 f) in
/-- **The homology of `Lf^* (𝒪_X ⧸ 𝒥)` in degree `0`** is the structure sheaf `𝒪_Z ⧸ 𝒥 𝒪_Z` of
`f⁻¹ V(𝒥)`. -/
noncomputable def derivedPullbackCokernelιHomologyZeroIsoCokernel :
    (DerivedCategory.homologyFunctor Z.Modules 0).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι))) ≅
      cokernel (𝒥.extension f).ι :=
  -- `Modules.pullback f` is by definition the inverse image along `toRingCatSheafHom f`
  (homologyZeroDerivedPullbackSingleIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).app
    (cokernel 𝒥.ι) ≪≫ pullbackCokernelιIso 𝒥 f

/-- The isomorphism `derivedPullbackCokernelιHomologyZeroIsoCokernel` is induced by the comparison
of `Lf^* (𝒪_X ⧸ 𝒥)` with the complex `f^* 𝒥 ⟶ f^* 𝒪_X`, whose homology in degree `0` is the
cokernel. -/
theorem derivedPullbackCokernelιHomologyZeroIsoCokernel_hom :
    (derivedPullbackCokernelιHomologyZeroIsoCokernel 𝒥 f).hom =
      (DerivedCategory.homologyFunctor Z.Modules 0).map
          (derivedPullbackToDouble (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
            (cokernelSequence_shortExact 𝒥.ι)) ≫
        (DerivedCategory.homologyFunctorFactors Z.Modules 0).hom.app _ ≫
        (doubleHomologyIso₁ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
          (colimit.isColimit _)).hom ≫ (cokernelPullbackMapιIso 𝒥 f).hom := by
  -- both sides are the homology of `f^* 𝒥 ⟶ f^* 𝒪_X`, followed by the projection from `f^* 𝒪_X`
  have h {w : (Modules.pullback f).map 𝒥.ι ≫ (Modules.pullback f).map (cokernel.π 𝒥.ι) = 0}
      (hπ : IsColimit (CokernelCofork.ofπ _ w)) :
      (doubleHomologyIso₁ (hi₀₁ := ComplexShape.up_rel_neg_one_zero)
        (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) hπ).hom ≫
          (pullbackCokernelιIso 𝒥 f).hom =
      (doubleHomologyIso₁ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
        (colimit.isColimit _)).hom ≫ (cokernelPullbackMapιIso 𝒥 f).hom := by
    rw [← cancel_epi ((double _ ComplexShape.up_rel_neg_one_zero).homologyπ 0),
      homologyπ_doubleHomologyIso₁_hom_assoc, homologyπ_doubleHomologyIso₁_hom_assoc]
    exact congrArg (_ ≫ _ ≫ ·) <|
      (map_π_pullbackCokernelιIso_hom 𝒥 f).trans (π_cokernelPullbackMapιIso_hom 𝒥 f).symm
  have h₀ : (homologyZeroDerivedPullbackSingleIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f)).hom.app (cokernel 𝒥.ι) = _ :=
    homologyZeroDerivedPullbackSingleIso_hom_app_eq (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f) (cokernelSequence_shortExact 𝒥.ι)
  -- `h₀` is about the inverse image along `toRingCatSheafHom f`, which is `Modules.pullback f` only
  -- by definition, so that `rw` cannot combine it with `h`
  exact (congrArg (· ≫ (pullbackCokernelιIso 𝒥 f).hom) h₀).trans <| (Category.assoc _ _ _).trans <|
    congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) (h _)

/-- Under `derivedPullbackCokernelιHomologyZeroIsoCokernel`, the map on homology in degree `0`
induced by the projection `𝒪_X ⟶ 𝒪_X ⧸ 𝒥` is the projection `𝒪_Z ⟶ 𝒪_Z ⧸ 𝒥 𝒪_Z`. -/
@[reassoc (attr := simp)]
theorem map_π_derivedPullbackCokernelιHomologyZeroIsoCokernel_hom :
    (DerivedCategory.homologyFunctor Z.Modules 0).map
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).map
          ((DerivedCategory.singleFunctor X.Modules 0).map (cokernel.π 𝒥.ι))) ≫
        (derivedPullbackCokernelιHomologyZeroIsoCokernel 𝒥 f).hom =
      (homologyZeroDerivedPullbackSingleIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
          (toRingCatSheafHom f)).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (Modules.pullbackObjUnitIso f).hom ≫ cokernel.π (𝒥.extension f).ι := by
  have h := (homologyZeroDerivedPullbackSingleIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
    (toRingCatSheafHom f)).hom.naturality (cokernel.π 𝒥.ι)
  -- `Modules.pullback f` is by definition the inverse image along `toRingCatSheafHom f`
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (pullbackCokernelιIso 𝒥 f).hom) h).trans <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_π_pullbackCokernelιIso_hom 𝒥 f))

/-- If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if `𝒥` is flat, the sheaves
`Torₙ(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanish for `n ≠ 0, 1`. -/
theorem isZero_homology_derivedPullback_cokernel_ι_of_ne
    [CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero)]
    {n : ℤ} (hn₁ : n ≠ -1) (hn₀ : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules n).obj
      ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) :=
  have : CochainComplex.IsKFlat (double (ShortComplex.cokernelSequence 𝒥.ι).f
      ComplexShape.up_rel_neg_one_zero) := ‹_›
  isZero_homology_derivedPullback_of_ne (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
    (cokernelSequence_shortExact 𝒥.ι) hn₁ hn₀

end TauCeti.FormalScheme.IdealSheafData
