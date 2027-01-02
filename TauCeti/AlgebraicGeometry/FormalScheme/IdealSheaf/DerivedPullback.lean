/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Derived
public import TauCeti.Algebra.Homology.DerivedCategory.Double
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf.Pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-!
# Derived inverse images of structure sheaves of closed formal subschemes

Let `𝒥` be an ideal sheaf on a formal scheme `X` and `f : Z ⟶ X` a morphism. The two-term complex
`𝒥 ⟶ 𝒪_X`, in degrees `-1` and `0`, is a resolution of the structure sheaf `𝒪_X ⧸ 𝒥` of `V(𝒥)`
(`TauCeti.FormalScheme.IdealSheafData.singleCokernelιIso`). This gives a comparison

`Lf^* (𝒪_X ⧸ 𝒥) ⟶ [f^* 𝒥 ⟶ f^* 𝒪_X]`

in the derived category. It need not be an isomorphism, but it is one on homology in the degrees
`-1` and `0`, since `𝒪_X` is flat. So the sheaf `Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)`, the homology of
`Lf^* (𝒪_X ⧸ 𝒥)` in degree `-1`, is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`, and the homology in degree `0`
is the structure sheaf `𝒪_Z ⧸ 𝒥 𝒪_Z` of `f⁻¹ V(𝒥)`.

If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if `𝒥` is flat
(`TauCeti.FormalScheme.IdealSheafData.isKFlat_double_ι`), the comparison is an isomorphism, and so
the sheaves `Torₙ(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanish for `n ≠ 0, 1`.

## Main definitions

* `TauCeti.FormalScheme.IdealSheafData.singleCokernelιIso`: the isomorphism of `𝒪_X ⧸ 𝒥` with the
  complex `𝒥 ⟶ 𝒪_X` in the derived category.
* `TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιHom`: the comparison of
  `Lf^* (𝒪_X ⧸ 𝒥)` with the complex `f^* 𝒥 ⟶ f^* 𝒪_X`, and
  `TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιIso` if `𝒥 ⟶ 𝒪_X` is K-flat.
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

/-- The term `𝒪_X` of the complex `𝒥 ⟶ 𝒪_X` in degree `0` is flat. -/
private lemma preservesFiniteLimits_tensorLeft_double_ι_X_zero :
    PreservesFiniteLimits (tensorLeft ((double 𝒥.ι ComplexShape.up_rel_neg_one_zero).X 0)) :=
  SheafOfModules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf) _ <|
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).prop_of_iso
      (doubleXIso₁ 𝒥.ι ComplexShape.up_rel_neg_one_zero (by lia)).symm (isFiniteLocallyFree_unit X)

/-- The resolution `𝒥 ⟶ 𝒪_X` vanishes in positive degrees. -/
private lemma isStrictlyLE_double_ι : CochainComplex.IsStrictlyLE (C := X.Modules)
    (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) 0 :=
  (CochainComplex.isStrictlyLE_iff _ 0).mpr fun i (hi : 0 < i) ↦
    isZero_double_X _ _ i (by lia) (by lia)

/-- If the ideal sheaf `𝒥` is flat, for instance if it is the ideal sheaf of an effective Cartier
divisor, the complex `𝒥 ⟶ 𝒪_X` is K-flat. -/
instance isKFlat_double_ι [PreservesFiniteLimits (tensorLeft 𝒥.toSheafOfModules)] :
    CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) := by
  let K : CochainComplex X.Modules ℤ := double 𝒥.ι ComplexShape.up_rel_neg_one_zero
  have : K.IsStrictlyGE (-1) := (CochainComplex.isStrictlyGE_iff K _).mpr fun i hi ↦
    isZero_double_X _ _ i (by lia) (by lia)
  have : K.IsStrictlyLE 0 := isStrictlyLE_double_ι
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (K.X i)) := by
    by_cases h₀ : i = -1
    · subst h₀
      exact preservesFiniteLimits_of_natIso
        ((curriedTensor X.Modules).mapIso (doubleXIso₀ 𝒥.ι ComplexShape.up_rel_neg_one_zero).symm)
    by_cases h₁ : i = 0
    · exact h₁ ▸ preservesFiniteLimits_tensorLeft_double_ι_X_zero
    · exact SheafOfModules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf)
        _ <| (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).prop_of_isZero
          (isZero_double_X _ _ i h₀ h₁)
  exact CochainComplex.isKFlat_of_bounded_flat K (-1) 0

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Z.Modules]

variable (𝒥) in
/-- In the derived category, `𝒪_X ⧸ 𝒥` in degree `0` is isomorphic to its resolution `𝒥 ⟶ 𝒪_X` in
degrees `-1` and `0`. For the ideal sheaf of an effective Cartier divisor `D` this is the complex
`K(D) = [𝒪_X(-D) ⟶ 𝒪_X]`. -/
noncomputable def singleCokernelιIso :
    (DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι) ≅
      DerivedCategory.Q.obj (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) :=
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
/-- **The derived inverse image of `𝒪_X ⧸ 𝒥`.** The comparison of `Lf^* (𝒪_X ⧸ 𝒥)` with the complex
`f^* 𝒥 ⟶ f^* 𝒪_X` in degrees `-1` and `0`, given by the comparison of the derived with the termwise
inverse image of the resolution `𝒥 ⟶ 𝒪_X` of `𝒪_X ⧸ 𝒥`. -/
noncomputable def derivedPullbackCokernelιHom :
    (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)) ⟶
      DerivedCategory.Q.obj
        (double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero) :=
  (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).map
      (singleCokernelιIso 𝒥).hom ≫
    (Functor.leftDerivedComparison (derivedPullbackCounit (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f))).app (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) ≫
    -- `Modules.pullback f` is by definition the inverse image along `toRingCatSheafHom f`
    DerivedCategory.Q.map (mapDoubleIso (Modules.pullback f) 𝒥.ι ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)).hom

/-- Through the isomorphism of `𝒪_X ⧸ 𝒥` with its resolution `𝒥 ⟶ 𝒪_X` in the derived category,
`derivedPullbackCokernelιHom` is the comparison of the derived with the termwise inverse image of
this resolution. -/
@[reassoc]
theorem map_singleCokernelιIso_inv_comp_derivedPullbackCokernelιHom :
    (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).map
        (singleCokernelιIso 𝒥).inv ≫ derivedPullbackCokernelιHom 𝒥 f =
      (Functor.leftDerivedComparison (derivedPullbackCounit (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
        (toRingCatSheafHom f))).app (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) ≫
      DerivedCategory.Q.map (mapDoubleIso (Modules.pullback f) 𝒥.ι ComplexShape.up_rel_neg_one_zero
        (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)).hom := by
  rw [derivedPullbackCokernelιHom, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- A functor `G` inverts `derivedPullbackCokernelιHom` if it inverts the comparison of the derived
with the termwise inverse image on the resolution `𝒥 ⟶ 𝒪_X` of `𝒪_X ⧸ 𝒥`. -/
private lemma isIso_map_derivedPullbackCokernelιHom {D : Type*} [Category* D]
    (G : DerivedCategory Z.Modules ⥤ D)
    (h : IsIso (G.map ((Functor.leftDerivedComparison (derivedPullbackCounit (𝒪X := X.sheaf)
      (𝒪Y := Z.sheaf) (toRingCatSheafHom f))).app
        (double 𝒥.ι ComplexShape.up_rel_neg_one_zero)))) :
    IsIso (G.map (derivedPullbackCokernelιHom 𝒥 f)) := by
  rw [derivedPullbackCokernelιHom, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance <| IsIso.comp_isIso' h
    (G.mapIso (DerivedCategory.Q.mapIso (mapDoubleIso (Modules.pullback f) 𝒥.ι
      ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)))).isIso_hom

/-- The comparison `derivedPullbackCokernelιHom` is an isomorphism on homology in degree `-1`, since
the term `𝒪_X` of the resolution `𝒥 ⟶ 𝒪_X` in degree `0` is flat. -/
instance isIso_homologyFunctor_neg_one_map_derivedPullbackCokernelιHom :
    IsIso ((DerivedCategory.homologyFunctor Z.Modules (-1)).map
      (derivedPullbackCokernelιHom 𝒥 f)) :=
  have := isStrictlyLE_double_ι (𝒥 := 𝒥)
  have := preservesFiniteLimits_tensorLeft_double_ι_X_zero (𝒥 := 𝒥)
  isIso_map_derivedPullbackCokernelιHom _ <|
    isIso_homology_map_leftDerivedComparison_app_of_flat (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f) _ (neg_add_cancel (1 : ℤ))

/-- The comparison `derivedPullbackCokernelιHom` is an isomorphism on homology in degree `0`, since
the resolution `𝒥 ⟶ 𝒪_X` vanishes in positive degrees. -/
instance isIso_homologyFunctor_zero_map_derivedPullbackCokernelιHom :
    IsIso ((DerivedCategory.homologyFunctor Z.Modules 0).map (derivedPullbackCokernelιHom 𝒥 f)) :=
  have := isStrictlyLE_double_ι (𝒥 := 𝒥)
  isIso_map_derivedPullbackCokernelιHom _ <|
    isIso_homology_map_leftDerivedComparison_app_of_isStrictlyLE (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f) _ 0

/-- If the complex `𝒥 ⟶ 𝒪_X` is K-flat, the comparison `derivedPullbackCokernelιHom` is an
isomorphism. -/
instance isIso_derivedPullbackCokernelιHom
    [CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero)] :
    IsIso (derivedPullbackCokernelιHom 𝒥 f) :=
  isIso_map_derivedPullbackCokernelιHom (𝟭 _) <|
    isIso_leftDerivedComparison_derivedPullbackCounit_app (𝒪X := X.sheaf) (𝒪Y := Z.sheaf)
      (toRingCatSheafHom f) _

variable (𝒥 f) in
/-- If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if `𝒥` is flat, then
`Lf^* (𝒪_X ⧸ 𝒥)` is represented by the complex `f^* 𝒥 ⟶ f^* 𝒪_X` in degrees `-1` and `0`. -/
noncomputable def derivedPullbackCokernelιIso
    [CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero)] :
    (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)) ≅
      DerivedCategory.Q.obj
        (double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero) :=
  asIso (derivedPullbackCokernelιHom 𝒥 f)

@[simp]
theorem derivedPullbackCokernelιIso_hom
    [CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero)] :
    (derivedPullbackCokernelιIso 𝒥 f).hom = derivedPullbackCokernelιHom 𝒥 f :=
  (rfl)

variable (𝒥 f) in
/-- **`Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)` is a kernel.** The homology in degree `-1` of the derived inverse image
`Lf^* (𝒪_X ⧸ 𝒥)` is the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`. -/
noncomputable def derivedPullbackCokernelιHomologyNegOneIsoKernel :
    (DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι))) ≅
      kernel ((Modules.pullback f).map 𝒥.ι) :=
  asIso ((DerivedCategory.homologyFunctor Z.Modules (-1)).map (derivedPullbackCokernelιHom 𝒥 f)) ≪≫
    (DerivedCategory.homologyFunctorFactors Z.Modules (-1)).app _ ≪≫
    doubleHomologyIso₀ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
      (limit.isLimit _)

/-- The isomorphism `derivedPullbackCokernelιHomologyNegOneIsoKernel` is induced by the comparison
of `Lf^* (𝒪_X ⧸ 𝒥)` with the complex `f^* 𝒥 ⟶ f^* 𝒪_X`, whose homology in degree `-1` is the
kernel. -/
@[simp]
theorem derivedPullbackCokernelιHomologyNegOneIsoKernel_hom :
    (derivedPullbackCokernelιHomologyNegOneIsoKernel 𝒥 f).hom =
      (DerivedCategory.homologyFunctor Z.Modules (-1)).map (derivedPullbackCokernelιHom 𝒥 f) ≫
        (DerivedCategory.homologyFunctorFactors Z.Modules (-1)).hom.app _ ≫
        (doubleHomologyIso₀ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
          (limit.isLimit _)).hom :=
  (rfl)

/-- The sheaf `Tor₁(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanishes exactly when the inverse image of the inclusion
`𝒥 ⟶ 𝒪_X` is a monomorphism. -/
theorem isZero_homology_neg_one_derivedPullback_cokernel_ι_iff :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) ↔
      Mono ((Modules.pullback f).map 𝒥.ι) := by
  rw [(derivedPullbackCokernelιHomologyNegOneIsoKernel 𝒥 f).isZero_iff,
    ← Preadditive.mono_iff_isZero_kernel]

variable (𝒥 f) in
/-- **The homology of `Lf^* (𝒪_X ⧸ 𝒥)` in degree `0`** is the structure sheaf `𝒪_Z ⧸ 𝒥 𝒪_Z` of
`f⁻¹ V(𝒥)`. -/
noncomputable def derivedPullbackCokernelιHomologyZeroIsoCokernel :
    (DerivedCategory.homologyFunctor Z.Modules 0).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι))) ≅
      cokernel (𝒥.extension f).ι :=
  (homologyZeroDerivedPullbackSingleIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).app
    (cokernel 𝒥.ι) ≪≫ pullbackCokernelιIso 𝒥 f

/-- The isomorphism `derivedPullbackCokernelιHomologyZeroIsoCokernel` is induced by the comparison
of `Lf^* (𝒪_X ⧸ 𝒥)` with the complex `f^* 𝒥 ⟶ f^* 𝒪_X`, whose homology in degree `0` is the
cokernel. -/
theorem derivedPullbackCokernelιHomologyZeroIsoCokernel_hom :
    (derivedPullbackCokernelιHomologyZeroIsoCokernel 𝒥 f).hom =
      (DerivedCategory.homologyFunctor Z.Modules 0).map (derivedPullbackCokernelιHom 𝒥 f) ≫
        (DerivedCategory.homologyFunctorFactors Z.Modules 0).hom.app _ ≫
        (doubleHomologyIso₁ (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)
          (colimit.isColimit _)).hom ≫ (cokernelPullbackMapιIso 𝒥 f).hom := by
  have hne := ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero
  let F := Modules.pullback f
  let q := doubleToSingle ComplexShape.up_rel_neg_one_zero hne 𝒥.ι (cokernel.π 𝒥.ι)
    (cokernel.condition _)
  let m := mapDoubleIso F 𝒥.ι ComplexShape.up_rel_neg_one_zero hne
  -- the same statement for the termwise inverse image of the resolution
  have key : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map q ≫
        (singleMapHomologicalComplex F (.up ℤ) 0).hom.app (cokernel 𝒥.ι)) 0 ≫
        (homologyFunctorSingleIso _ _ 0).hom.app _ ≫ (pullbackCokernelιIso 𝒥 f).hom =
      homologyMap m.hom 0 ≫ (doubleHomologyIso₁ hne (colimit.isColimit _)).hom ≫
        (cokernelPullbackMapιIso 𝒥 f).hom := by
    have hπ := isColimitCoforkMapOfIsColimit' F (cokernel.condition 𝒥.ι) (cokernelIsCokernel 𝒥.ι)
    have h := homologyMap_doubleToSingle_comp_singleObjHomologySelfIso_hom
      ComplexShape.up_rel_neg_one_zero hne (F.map 𝒥.ι) _ _ hπ
    have h' : (doubleHomologyIso₁ (hi₀₁ := ComplexShape.up_rel_neg_one_zero) hne hπ).hom ≫
        (pullbackCokernelιIso 𝒥 f).hom = (doubleHomologyIso₁ hne (colimit.isColimit _)).hom ≫
          (cokernelPullbackMapιIso 𝒥 f).hom := by
      rw [← cancel_epi ((double (F.map 𝒥.ι) ComplexShape.up_rel_neg_one_zero).homologyπ 0),
        homologyπ_doubleHomologyIso₁_hom_assoc, homologyπ_doubleHomologyIso₁_hom_assoc]
      exact congrArg (_ ≫ _ ≫ ·) <|
        (map_π_pullbackCokernelιIso_hom 𝒥 f).trans (π_cokernelPullbackMapιIso_hom 𝒥 f).symm
    rw [map_doubleToSingle_comp_singleMapHomologicalComplex_hom, homologyMap_comp, Category.assoc,
      ← h', ← h]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  have h₁ := map_comp_homologyZeroDerivedPullbackSingleIso_hom_app (𝒪X := X.sheaf)
    (𝒪Y := Z.sheaf) (toRingCatSheafHom f) q
  have h₂ := (DerivedCategory.homologyFunctorFactors Z.Modules 0).hom.naturality m.hom
  rw [← cancel_epi ((DerivedCategory.homologyFunctor Z.Modules 0).map
    ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).map
      (singleCokernelιIso 𝒥).inv)), ← Functor.map_comp_assoc,
    map_singleCokernelιIso_inv_comp_derivedPullbackCokernelιHom, Functor.map_comp_assoc,
    singleCokernelιIso_inv, derivedPullbackCokernelιHomologyZeroIsoCokernel]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (pullbackCokernelιIso 𝒥 f).hom) h₁)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans key)).trans ((reassoc_of% h₂) _).symm)))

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
  (isZero_double_homology (h₀ := hn₁) (h₁ := hn₀) ..).of_iso
    ((DerivedCategory.homologyFunctor Z.Modules n).mapIso (derivedPullbackCokernelιIso 𝒥 f) ≪≫
      (DerivedCategory.homologyFunctorFactors Z.Modules n).app _)

end TauCeti.FormalScheme.IdealSheafData
