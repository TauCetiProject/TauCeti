/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Derived
public import TauCeti.Algebra.Homology.DerivedCategory.Double
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.FormalScheme.Modules

/-!
# Derived inverse images of structure sheaves of closed formal subschemes

Let `𝒥` be an ideal sheaf on a formal scheme `X` and `f : Z ⟶ X` a morphism. The two-term complex
`𝒥 ⟶ 𝒪_X`, in degrees `-1` and `0`
(`TauCeti.FormalScheme.IdealSheafData.inclusionComplex`), is a resolution of the structure sheaf
`𝒪_X ⧸ 𝒥` of `V(𝒥)`. If it is K-flat, for instance if `𝒥` is the ideal sheaf of an effective Cartier
divisor, the derived inverse image `Lf^* (𝒪_X ⧸ 𝒥)` is therefore represented by the complex
`f^* 𝒥 ⟶ f^* 𝒪_X`. Its homology, the sheaves `Torₙ(𝒪_X ⧸ 𝒥, 𝒪_Z)` in degree `-n`, is the kernel of
`f^* 𝒥 ⟶ f^* 𝒪_X` for `n = 1` and zero for `n ≠ 0, 1`.

## Main definitions

* `TauCeti.FormalScheme.IdealSheafData.inclusionComplex`: the complex `𝒥 ⟶ 𝒪_X`.
* `TauCeti.FormalScheme.IdealSheafData.singleCokernelιIso`: the isomorphism of `𝒪_X ⧸ 𝒥` with this
  complex in the derived category.
* `TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιIso`: the derived inverse image of
  `𝒪_X ⧸ 𝒥` is the complex `f^* 𝒥 ⟶ f^* 𝒪_X`.
* `TauCeti.FormalScheme.IdealSheafData.homologyDerivedPullbackCokernelιIso`: its homology in degree
  `-1` is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`.

## Main results

* `TauCeti.FormalScheme.IdealSheafData.isZero_homology_derivedPullback_cokernel_ι_of_ne`: the
  homology vanishes in the degrees other than `-1` and `0`.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe w w' u

namespace TauCeti.FormalScheme.IdealSheafData

open _root_.SheafOfModules.Submodule TauCeti.SheafOfModules

variable {X Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData} {f : Z ⟶ X}

variable (𝒥) in
/-- The two-term complex `𝒥 ⟶ 𝒪_X` in degrees `-1` and `0`, for an ideal sheaf `𝒥` on `X`. For the
ideal sheaf of an effective Cartier divisor `D` this is the complex `K(D) = [𝒪_X(-D) ⟶ 𝒪_X]`. -/
noncomputable abbrev inclusionComplex : CochainComplex X.Modules ℤ :=
  double 𝒥.ι ComplexShape.up_rel_neg_one_zero

variable (𝒥 f) in
/-- The termwise inverse image of the complex `𝒥 ⟶ 𝒪_X` is the complex `f^* 𝒥 ⟶ f^* 𝒪_X`. -/
noncomputable def pullbackInclusionComplexIso :
    ((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj 𝒥.inclusionComplex ≅
      double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero :=
  (asIso (doubleToMapHomologicalComplex (Modules.pullback f) 𝒥.ι ComplexShape.up_rel_neg_one_zero
    (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero))).symm

variable (𝒥 f) in
/-- The inverse of `pullbackInclusionComplexIso` is the comparison `doubleToMapHomologicalComplex`
for the functor `f^*`. -/
@[simp]
theorem pullbackInclusionComplexIso_inv : (pullbackInclusionComplexIso 𝒥 f).inv =
    doubleToMapHomologicalComplex (Modules.pullback f) 𝒥.ι ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) := by
  simp [pullbackInclusionComplexIso]

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Z.Modules]

variable (𝒥) in
/-- In the derived category, `𝒪_X ⧸ 𝒥` in degree `0` is isomorphic to its resolution `𝒥 ⟶ 𝒪_X`. -/
noncomputable def singleCokernelιIso :
    (DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι) ≅
      DerivedCategory.Q.obj 𝒥.inclusionComplex :=
  (cokernelSequence_shortExact 𝒥.ι).singleIsoDouble ComplexShape.up_rel_neg_one_zero

variable (𝒥) in
/-- The isomorphism `singleCokernelιIso` is induced by the projection `𝒪_X ⟶ 𝒪_X ⧸ 𝒥`. -/
@[simp]
theorem singleCokernelιIso_inv : (singleCokernelιIso 𝒥).inv =
    DerivedCategory.Q.map (doubleToSingle ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) 𝒥.ι (cokernel.π 𝒥.ι)
      (cokernel.condition _)) ≫
        (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).inv.app (cokernel 𝒥.ι) :=
  -- the maps of `ShortComplex.cokernelSequence 𝒥.ι` are by definition `𝒥.ι` and `cokernel.π 𝒥.ι`
  (cokernelSequence_shortExact 𝒥.ι).singleIsoDouble_inv _

variable (𝒥 f) in
/-- **The derived inverse image of `𝒪_X ⧸ 𝒥`.** If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if
`𝒥` is the ideal sheaf of an effective Cartier divisor, then `Lf^* (𝒪_X ⧸ 𝒥)` is represented by the
complex `f^* 𝒥 ⟶ f^* 𝒪_X` in degrees `-1` and `0`. -/
noncomputable def derivedPullbackCokernelιIso [CochainComplex.IsKFlat 𝒥.inclusionComplex] :
    (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)) ≅
      DerivedCategory.Q.obj
        (double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero) :=
  (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).mapIso
      (singleCokernelιIso 𝒥) ≪≫
    derivedPullbackKFlatIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f) _ ≪≫
    DerivedCategory.Q.mapIso (pullbackInclusionComplexIso 𝒥 f)

/-- `derivedPullbackCokernelιIso` is the comparison of the derived with the termwise inverse image
of the complex `𝒥 ⟶ 𝒪_X`, through the isomorphism of this complex with `𝒪_X ⧸ 𝒥` in the derived
category. -/
theorem map_singleCokernelιIso_inv_comp_derivedPullbackCokernelιIso_hom
    [CochainComplex.IsKFlat 𝒥.inclusionComplex] :
    (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).map
        (singleCokernelιIso 𝒥).inv ≫
      (derivedPullbackCokernelιIso 𝒥 f).hom ≫
        DerivedCategory.Q.map (doubleToMapHomologicalComplex (Modules.pullback f) 𝒥.ι
          ComplexShape.up_rel_neg_one_zero
          (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)) =
    (derivedPullbackKFlatIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
      𝒥.inclusionComplex).hom := by
  rw [← pullbackInclusionComplexIso_inv, derivedPullbackCokernelιIso]
  simp only [Iso.trans_hom, Category.assoc, ← Functor.mapIso_inv, Iso.inv_hom_id_assoc]
  -- the last two factors cancel; `Modules.pullback f`, which occurs in them, is by definition the
  -- functor `pullback (toRingCatSheafHom f)` in the target of `derivedPullbackKFlatIso`
  exact (congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)

variable (𝒥 f) in
/-- **`Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)` is a kernel.** If the complex `𝒥 ⟶ 𝒪_X` is K-flat, the homology in degree
`-1` of the derived inverse image `Lf^* (𝒪_X ⧸ 𝒥)` is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`. -/
noncomputable def homologyDerivedPullbackCokernelιIso
    [CochainComplex.IsKFlat 𝒥.inclusionComplex] :
    (DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι))) ≅
      kernel ((Modules.pullback f).map 𝒥.ι) :=
  (DerivedCategory.homologyFunctor Z.Modules (-1)).mapIso (derivedPullbackCokernelιIso 𝒥 f) ≪≫
    (DerivedCategory.homologyFunctorFactors Z.Modules (-1)).app _ ≪≫
    doubleHomologyIso₀ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
      (limit.isLimit _)

/-- Under `homologyDerivedPullbackCokernelιIso`, the inclusion of the kernel into `f^* 𝒥` is the
inclusion of the cycles of the complex `f^* 𝒥 ⟶ f^* 𝒪_X` in degree `-1`. -/
theorem homologyπ_homologyDerivedPullbackCokernelιIso_hom_ι
    [CochainComplex.IsKFlat 𝒥.inclusionComplex] :
    (double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero).homologyπ (-1) ≫
        (DerivedCategory.homologyFunctorFactors Z.Modules (-1)).inv.app _ ≫
        (DerivedCategory.homologyFunctor Z.Modules (-1)).map (derivedPullbackCokernelιIso 𝒥 f).inv ≫
        (homologyDerivedPullbackCokernelιIso 𝒥 f).hom ≫ kernel.ι _ =
      (double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero).iCycles (-1) ≫
        (doubleXIso₀ _ ComplexShape.up_rel_neg_one_zero).hom := by
  simp only [homologyDerivedPullbackCokernelιIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_app_assoc]
  exact homologyπ_doubleHomologyIso₀_hom_ι _ (limit.isLimit _)

/-- If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if `𝒥` is the ideal sheaf of an effective
Cartier divisor, the sheaves `Torₙ(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanish for `n ≠ 0, 1`. -/
theorem isZero_homology_derivedPullback_cokernel_ι_of_ne [CochainComplex.IsKFlat 𝒥.inclusionComplex]
    {n : ℤ} (hn₁ : n ≠ -1) (hn₀ : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules n).obj
      ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) :=
  (isZero_double_homology (h₀ := hn₁) (h₁ := hn₀) ..).of_iso
    ((DerivedCategory.homologyFunctor Z.Modules n).mapIso (derivedPullbackCokernelιIso 𝒥 f) ≪≫
      (DerivedCategory.homologyFunctorFactors Z.Modules n).app _)

end TauCeti.FormalScheme.IdealSheafData
