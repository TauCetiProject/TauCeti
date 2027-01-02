/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Derived
public import TauCeti.Algebra.Homology.CochainComplex.Double
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Devissage
public import TauCeti.AlgebraicGeometry.FormalScheme.EffectiveCartierDivisor
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.CupProduct
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.HomologyClass
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Pullback

/-!
# The class of an effective Cartier divisor and its inverse images

Let `D = V(𝒥)` be an effective Cartier divisor on a formal scheme `X`. Its ideal sheaf
`𝒥 = 𝒪_X(-D)` is a line bundle, so the two-term complex

`K(D) = [𝒥 ⟶ 𝒪_X]`, in degrees `-1` and `0`,

is a strict complex with support in `D`: it has finite locally free terms, and its only homology is
the structure sheaf `𝒪_D = 𝒪_X ⧸ 𝒥`. It defines a class `[K(D)]` in `K₀^D(X)`
(`TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier.strictK0Class`), which becomes
`1 - [𝒪_X(-D)]` in `K₀(X)` and has the homology class `[𝒪_D]`.

Let `f : Z ⟶ X` be a morphism of formal schemes. If the inverse image `f⁻¹ D` is an effective
Cartier divisor, that is, if the local equations of `D` stay nonzerodivisors on `Z`, then

`f^* [K(D)] = [K(f⁻¹ D)]`

(`TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier.strictK0Pullback_strictK0Class`), and the
homology class of `f^* [K(D)]` is `[𝒪_{f⁻¹ D}]`. In general `f^* [K(D)]` is the class of
`[f^* 𝒥 ⟶ 𝒪_Z]`, with the inverse image of the line bundle `𝒥` rather than the ideal sheaf of
`f⁻¹ D`, and its homology class is

`[𝒪_{f⁻¹ D}] - [Tor₁(𝒪_D, 𝒪_Z)]`.

Here `Tor₁(𝒪_D, 𝒪_Z)` is the homology in degree `-1` of the derived inverse image `Lf^* 𝒪_D`. It is
the kernel of `f^* 𝒥 ⟶ f^* 𝒪_X`, and it vanishes exactly when `f⁻¹ D` is an effective Cartier
divisor. For example, if `f` is the inclusion of a nonempty `D`, then `f⁻¹ D` is all of `D`, so it
is not a divisor, and `f^* [K(D)] = 1 - [f^* 𝒪_X(-D)]` in `K₀(D)`.

## Main definitions

* `TauCeti.FormalScheme.IdealSheafData.inclusionComplex`: the complex `𝒥 ⟶ 𝒪_X`.
* `TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier.strictK0Class`: the class `[K(D)]`.
* `TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιIso`: the derived inverse image of
  `𝒪_X ⧸ 𝒥` is the complex `f^* 𝒥 ⟶ f^* 𝒪_X`, for a flat ideal sheaf `𝒥`.

## Main results

All names are in the namespace `TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier`.

* `strictK0Enlarge_strictK0Class`, `homologyClass_strictK0Class`: the class `1 - [𝒪_X(-D)]` of
  `K(D)` in `K₀(X)` and its homology class `[𝒪_D]`.
* `strictK0Pullback_strictK0Class`: `f^* [K(D)] = [K(f⁻¹ D)]` if `f⁻¹ D` is an effective Cartier
  divisor.
* `strictK0Pullback_bot_strictK0Class`: `f^* [K(D)] = 1 - [f^* 𝒪_X(-D)]` in `K₀(Z)`, for every `f`.
* `homologyClass_strictK0Pullback_strictK0Class`: the homology class of `f^* [K(D)]`, for every `f`,
  and `homologyClass_strictK0Pullback_strictK0Class_of_isEffectiveCartier` if `f⁻¹ D` is an
  effective Cartier divisor.
* `isZero_homology_derivedPullback_cokernel_ι_iff`: `Tor₁(𝒪_D, 𝒪_Z) = 0` exactly when `f⁻¹ D` is an
  effective Cartier divisor.
* `cohK0EquivCohSupported_symm_homologyClass_strictK0Pullback` and
  `cohK0EquivCohSupported_symm_homologyClass_strictK0Pullback_of_isEffectiveCartier`: the homology classes in
  `K′₀(f⁻¹ D)`.

## References

* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. 35 (2022), 705–797, Lemma 10.4.2.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.
-/

public section

open CategoryTheory Limits HomologicalComplex MonoidalCategory

universe w w' w'' u

namespace TauCeti.FormalScheme.IdealSheafData

open _root_.SheafOfModules.Submodule

variable {X Z W : FormalScheme.{u}} {𝒥 : X.IdealSheafData} {𝒦 : Z.IdealSheafData} {f : Z ⟶ X}

/-! ### The complex of a Cartier divisor -/

variable (𝒥) in
/-- The two-term complex `𝒥 ⟶ 𝒪_X` in degrees `-1` and `0`, for an ideal sheaf `𝒥` on `X`. For the
ideal sheaf of an effective Cartier divisor `D` this is the complex `K(D) = [𝒪_X(-D) ⟶ 𝒪_X]`. -/
noncomputable abbrev inclusionComplex : CochainComplex X.Modules ℤ :=
  double 𝒥.ι ComplexShape.up_rel_neg_one_zero

/-- The structure sheaf `𝒪_D` of an effective Cartier divisor `D` is a coherent `𝒪_X`-module
formally supported on `D`. -/
theorem IsEffectiveCartier.cohSupported_cokernel_ι (h : 𝒥.IsEffectiveCartier) :
    𝒥.cohSupported (cokernel 𝒥.ι) :=
  have := h.isFiniteLocallyFree.2
  IdealSheafData.cohSupported_cokernel_ι

/-- For an effective Cartier divisor `D`, the complex `[𝒪_X(-D) ⟶ 𝒪_X]` is a strict complex with
support in `D`. -/
theorem IsEffectiveCartier.strictComplexes_inclusionComplex (h : 𝒥.IsEffectiveCartier) :
    𝒥.strictComplexes 𝒥.inclusionComplex :=
  (strictComplexes_double_iff _ _).mpr ⟨⟨h.isFiniteLocallyFree, isFiniteLocallyFree_unit X⟩,
    𝒥.formallySupported.prop_of_isZero (isZero_kernel_of_mono _),
    (cohSupported_iff.mp h.cohSupported_cokernel_ι).2⟩

variable (𝒥 f) in
/-- The termwise inverse image of the complex `𝒥 ⟶ 𝒪_X` is the complex `f^* 𝒥 ⟶ f^* 𝒪_X`. -/
private noncomputable def pullbackInclusionComplexIso :
    ((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj 𝒥.inclusionComplex ≅
      double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero :=
  (asIso (doubleToMapHomologicalComplex (Modules.pullback f) 𝒥.ι ComplexShape.up_rel_neg_one_zero
    (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero))).symm

variable (𝒥 f) in
private theorem pullbackInclusionComplexIso_inv : (pullbackInclusionComplexIso 𝒥 f).inv =
    doubleToMapHomologicalComplex (Modules.pullback f) 𝒥.ι ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) := by
  simp [pullbackInclusionComplexIso]

/-- For an effective Cartier divisor `D`, the complex `f^* 𝒪_X(-D) ⟶ f^* 𝒪_X` is a strict complex
with support in `f⁻¹ D`, and in every larger closed formal subscheme. -/
theorem IsEffectiveCartier.strictComplexes_double_pullback_map_ι (h : 𝒥.IsEffectiveCartier)
    (hle : 𝒦 ≤ 𝒥.extension f) : 𝒦.strictComplexes
      (double ((Modules.pullback f).map 𝒥.ι) ComplexShape.up_rel_neg_one_zero) :=
  𝒦.strictComplexes.prop_of_iso (pullbackInclusionComplexIso 𝒥 f)
    ((preservesRelations_pullback f hle).prop_obj h.strictComplexes_inclusionComplex)

/-- The structure sheaf `𝒪_Z ⧸ 𝒥 𝒪_Z` of the inverse image `f⁻¹ D` of an effective Cartier divisor
is a coherent module formally supported on `f⁻¹ D`. -/
theorem IsEffectiveCartier.cohSupported_cokernel_extension_ι (h : 𝒥.IsEffectiveCartier)
    (hle : 𝒦 ≤ 𝒥.extension f) : 𝒦.cohSupported (cokernel (𝒥.extension f).ι) :=
  have := h.isFiniteLocallyFree.2
  IdealSheafData.cohSupported_cokernel_extension_ι hle

/-- The kernel of `f^* 𝒪_X(-D) ⟶ f^* 𝒪_X`, which is `Tor₁(𝒪_D, 𝒪_Z)`, is a coherent module formally
supported on `f⁻¹ D`. -/
theorem IsEffectiveCartier.cohSupported_kernel_pullback_map_ι [Z.sheaf.IsCoherentRing]
    (h : 𝒥.IsEffectiveCartier) (hle : 𝒦 ≤ 𝒥.extension f) :
    𝒦.cohSupported (kernel ((Modules.pullback f).map 𝒥.ι)) :=
  cohSupported_kernel_of_strictComplexes_double _ (h.strictComplexes_double_pullback_map_ι hle)

/-- The complex `[𝒪_X(-D) ⟶ 𝒪_X]` of an effective Cartier divisor is K-flat. -/
theorem IsEffectiveCartier.isKFlat_inclusionComplex (h : 𝒥.IsEffectiveCartier) :
    CochainComplex.IsKFlat 𝒥.inclusionComplex :=
  isKFlat_of_strictComplexes h.strictComplexes_inclusionComplex

/-! ### The derived inverse image of the structure sheaf -/

section Derived

open TauCeti.SheafOfModules

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Z.Modules]

variable (𝒥) in
/-- In the derived category, `𝒪_X ⧸ 𝒥` is isomorphic to its resolution `𝒥 ⟶ 𝒪_X`. -/
private noncomputable def singleCokernelιIso :
    (DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι) ≅
      DerivedCategory.Q.obj 𝒥.inclusionComplex :=
  have : QuasiIso (doubleToSingle ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) 𝒥.ι (cokernel.π 𝒥.ι)
      (cokernel.condition _)) :=
    quasiIso_doubleToSingle (S := .mk _ _ (cokernel.condition 𝒥.ι)) _ _
      ⟨ShortComplex.exact_cokernel 𝒥.ι⟩
  (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app _ ≪≫
    (asIso (DerivedCategory.Q.map (doubleToSingle ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) 𝒥.ι (cokernel.π 𝒥.ι)
      (cokernel.condition _)))).symm

variable (𝒥) in
private theorem singleCokernelιIso_inv : (singleCokernelιIso 𝒥).inv =
    DerivedCategory.Q.map (doubleToSingle ComplexShape.up_rel_neg_one_zero
      (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) 𝒥.ι (cokernel.π 𝒥.ι)
      (cokernel.condition _)) ≫
        (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).inv.app (cokernel 𝒥.ι) := by
  simp [singleCokernelιIso]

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
of the complex `𝒥 ⟶ 𝒪_X`, through the projection of this complex onto `𝒪_X ⧸ 𝒥`. -/
theorem map_map_doubleToSingle_comp_derivedPullbackCokernelιIso_hom
    [CochainComplex.IsKFlat 𝒥.inclusionComplex] :
    (derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).map
        (DerivedCategory.Q.map (doubleToSingle ComplexShape.up_rel_neg_one_zero
          (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) 𝒥.ι (cokernel.π 𝒥.ι)
          (cokernel.condition _)) ≫
            (DerivedCategory.singleFunctorIsoCompQ X.Modules 0).inv.app (cokernel 𝒥.ι)) ≫
      (derivedPullbackCokernelιIso 𝒥 f).hom ≫
        DerivedCategory.Q.map (doubleToMapHomologicalComplex (Modules.pullback f) 𝒥.ι
          ComplexShape.up_rel_neg_one_zero
          (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero)) =
    (derivedPullbackKFlatIso (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)
      𝒥.inclusionComplex).hom := by
  rw [← singleCokernelιIso_inv, ← pullbackInclusionComplexIso_inv, derivedPullbackCokernelιIso]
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

/-- **Vanishing of `Tor₁`.** For an effective Cartier divisor `D` on `X` and a morphism `f : Z ⟶ X`,
the sheaf `Tor₁(𝒪_D, 𝒪_Z)`, the homology in degree `-1` of `Lf^* 𝒪_D`, vanishes exactly when `f⁻¹ D`
is an effective Cartier divisor. -/
theorem IsEffectiveCartier.isZero_homology_derivedPullback_cokernel_ι_iff
    (h : 𝒥.IsEffectiveCartier) :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) ↔
      (𝒥.extension f).IsEffectiveCartier := by
  have := h.isKFlat_inclusionComplex
  rw [(homologyDerivedPullbackCokernelιIso 𝒥 f).isZero_iff, ← Preadditive.mono_iff_isZero_kernel,
    h.mono_pullback_map_ι_iff]

/-- If the complex `𝒥 ⟶ 𝒪_X` is K-flat, for instance if `𝒥` is the ideal sheaf of an effective Cartier
divisor, the sheaves `Torₙ(𝒪_X ⧸ 𝒥, 𝒪_Z)` vanish for `n ≠ 0, 1`. -/
theorem isZero_homology_derivedPullback_cokernel_ι [CochainComplex.IsKFlat 𝒥.inclusionComplex]
    {n : ℤ} (hn₁ : n ≠ -1) (hn₀ : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules n).obj
      ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) :=
  (isZero_double_homology (h₀ := hn₁) (h₁ := hn₀) ..).of_iso
    ((DerivedCategory.homologyFunctor Z.Modules n).mapIso (derivedPullbackCokernelιIso 𝒥 f) ≪≫
      (DerivedCategory.homologyFunctorFactors Z.Modules n).app _)

end Derived

/-! ### The class of a Cartier divisor -/

variable [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]

/-- **The class `[K(D)]` of an effective Cartier divisor** `D = V(𝒥)` in `K₀^D(X)`: the class of the
complex `[𝒪_X(-D) ⟶ 𝒪_X]` in degrees `-1` and `0`. -/
noncomputable def IsEffectiveCartier.strictK0Class (h : 𝒥.IsEffectiveCartier) : StrictK0 𝒥 :=
  .of ⟨𝒥.inclusionComplex, h.strictComplexes_inclusionComplex⟩

/-- `[K(D)]` is the class of the complex `[𝒪_X(-D) ⟶ 𝒪_X]`. -/
theorem IsEffectiveCartier.strictK0Class_def (h : 𝒥.IsEffectiveCartier) :
    h.strictK0Class = .of ⟨𝒥.inclusionComplex, h.strictComplexes_inclusionComplex⟩ :=
  (rfl)

/-- In the group `K₀(X)` with full support, the class of an effective Cartier divisor `D` is
`1 - [𝒪_X(-D)]`. -/
theorem IsEffectiveCartier.strictK0Enlarge_strictK0Class
    [EssentiallySmall.{w'} (⊥ : X.IdealSheafData).strictComplexes.FullSubcategory]
    (h : 𝒥.IsEffectiveCartier) :
    strictK0Enlarge bot_le h.strictK0Class = (1 : StrictK0 (⊥ : X.IdealSheafData)) -
      .of ⟨(single X.Modules (.up ℤ) 0).obj 𝒥.toSheafOfModules,
        strictComplexes_single_iff.mpr ⟨h.isFiniteLocallyFree, by simp⟩⟩ := by
  rw [strictK0Class_def, strictK0Enlarge_of_double, strictK0_one_eq_of_single]

/-- The homology class of `[K(D)]` is the class `[𝒪_D]` of the structure sheaf of `D`. -/
theorem IsEffectiveCartier.homologyClass_strictK0Class [X.sheaf.IsCoherentRing]
    [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory] (h : 𝒥.IsEffectiveCartier) :
    homologyClass 𝒥 h.strictK0Class =
      (.of ⟨cokernel 𝒥.ι, h.cohSupported_cokernel_ι⟩ :
        AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) := by
  have hz : IsZero (⟨kernel 𝒥.ι, cohSupported_kernel_of_strictComplexes_double _
      h.strictComplexes_inclusionComplex⟩ : 𝒥.cohSupported.FullSubcategory) :=
    𝒥.cohSupported.ι.isZero_of_isZero_obj (isZero_kernel_of_mono 𝒥.ι)
  rw [strictK0Class_def, homologyClass_of_double, AbelianK0.of_eq_zero_of_isZero hz]
  simp

/-! ### Inverse images -/

section Pullback

variable [EssentiallySmall.{w'} 𝒦.strictComplexes.FullSubcategory]

/-- The inverse image `f^* [K(D)]` is the class of the complex `f^* 𝒪_X(-D) ⟶ f^* 𝒪_X`, without any
condition on `f`. -/
theorem IsEffectiveCartier.strictK0Pullback_strictK0Class_eq_of_double (h : 𝒥.IsEffectiveCartier)
    (hle : 𝒦 ≤ 𝒥.extension f) : strictK0Pullback f hle h.strictK0Class =
      .of ⟨_, h.strictComplexes_double_pullback_map_ι hle⟩ := by
  rw [strictK0Class_def, strictK0Pullback_of]
  exact QuasiIsoK0.of_congr (pullbackInclusionComplexIso 𝒥 f) _ _

/-- **The inverse image of the class of an effective Cartier divisor.** Let `D` be an effective
Cartier divisor on `X` and `f : Z ⟶ X` a morphism such that `f⁻¹ D` is an effective Cartier divisor
on `Z`. Then `f^* [K(D)] = [K(f⁻¹ D)]` in `K₀^{f⁻¹ D}(Z)`, and hence in `K₀^{V(𝒦)}(Z)` for every
closed formal subscheme `V(𝒦)` containing `f⁻¹ D`. -/
theorem IsEffectiveCartier.strictK0Pullback_strictK0Class
    [EssentiallySmall.{w''} (𝒥.extension f).strictComplexes.FullSubcategory]
    (h : 𝒥.IsEffectiveCartier) (h' : (𝒥.extension f).IsEffectiveCartier)
    (hle : 𝒦 ≤ 𝒥.extension f) :
    strictK0Pullback f hle h.strictK0Class = strictK0Enlarge hle h'.strictK0Class := by
  have := h.isIso_pullbackToExtension f h'
  rw [h.strictK0Pullback_strictK0Class_eq_of_double, strictK0Class_def, strictK0Enlarge_of]
  exact QuasiIsoK0.of_congr (asIso (doubleMap ComplexShape.up_rel_neg_one_zero
    (ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero) (pullbackToExtension 𝒥 f)
    (Modules.pullbackObjUnitIso f).hom (pullbackToExtension_ι 𝒥 f))) _ _

/-- In the group `K₀(Z)` with full support, `f^* [K(D)] = 1 - [f^* 𝒪_X(-D)]`, without any condition
on `f`. For the inclusion `f` of `D` this is the self-intersection class of `D`, which involves the
conormal bundle `f^* 𝒪_X(-D)` of `D`. -/
theorem IsEffectiveCartier.strictK0Pullback_bot_strictK0Class
    [EssentiallySmall.{w'} (⊥ : Z.IdealSheafData).strictComplexes.FullSubcategory]
    (h : 𝒥.IsEffectiveCartier) :
    strictK0Pullback f bot_le h.strictK0Class = (1 : StrictK0 (⊥ : Z.IdealSheafData)) -
      .of ⟨(single Z.Modules (.up ℤ) 0).obj ((Modules.pullback f).obj 𝒥.toSheafOfModules),
        strictComplexes_single_iff.mpr
          ⟨Modules.isFiniteLocallyFree_pullback f h.isFiniteLocallyFree, by simp⟩⟩ := by
  have key := strictK0Enlarge_of_double _ _
    (h.strictComplexes_double_pullback_map_ι (f := f) bot_le)
  rw [strictK0Enlarge_of] at key
  rw [h.strictK0Pullback_strictK0Class_eq_of_double, strictK0_one_eq_of_single]
  refine key.trans (congrArg (· - _) ?_)
  exact QuasiIsoK0.of_congr ((single Z.Modules (.up ℤ) 0).mapIso (Modules.pullbackObjUnitIso f)) _ _

section Coherent

variable [Z.sheaf.IsCoherentRing] [EssentiallySmall.{w''} 𝒦.cohSupported.FullSubcategory]

/-- **The homology class of the inverse image of a Cartier divisor.** For an effective Cartier
divisor `D` on `X` and any `f : Z ⟶ X`, the homology class of `f^* [K(D)]` is
`[𝒪_{f⁻¹ D}] - [Tor₁(𝒪_D, 𝒪_Z)]`, where `Tor₁(𝒪_D, 𝒪_Z)` is the kernel of `f^* 𝒪_X(-D) ⟶ f^* 𝒪_X`
(`homologyDerivedPullbackCokernelιIso`). -/
theorem IsEffectiveCartier.homologyClass_strictK0Pullback_strictK0Class (h : 𝒥.IsEffectiveCartier)
    (hle : 𝒦 ≤ 𝒥.extension f) :
    homologyClass 𝒦 (strictK0Pullback f hle h.strictK0Class) =
      (.of ⟨cokernel (𝒥.extension f).ι, h.cohSupported_cokernel_extension_ι hle⟩ -
        .of ⟨kernel ((Modules.pullback f).map 𝒥.ι), h.cohSupported_kernel_pullback_map_ι hle⟩ :
        AbelianK0.{w''} 𝒦.cohSupported.FullSubcategory) := by
  rw [h.strictK0Pullback_strictK0Class_eq_of_double, homologyClass_of_double]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Int.negOnePow_zero, Units.val_neg,
    Units.val_one, neg_smul, one_smul, neg_add_eq_sub]
  exact congrArg (· - _) (AbelianK0.of_congr
    (𝒦.cohSupported.isoMk (X := ⟨_, _⟩) (Y := ⟨_, _⟩) (cokernelPullbackMapιIso 𝒥 f)))

/-- If `f⁻¹ D` is an effective Cartier divisor, the homology class of `f^* [K(D)]` is the class
`[𝒪_{f⁻¹ D}]` of its structure sheaf. -/
theorem IsEffectiveCartier.homologyClass_strictK0Pullback_strictK0Class_of_isEffectiveCartier
    (h : 𝒥.IsEffectiveCartier) (h' : (𝒥.extension f).IsEffectiveCartier)
    (hle : 𝒦 ≤ 𝒥.extension f) :
    homologyClass 𝒦 (strictK0Pullback f hle h.strictK0Class) =
      (.of ⟨cokernel (𝒥.extension f).ι, h.cohSupported_cokernel_extension_ι hle⟩ :
        AbelianK0.{w''} 𝒦.cohSupported.FullSubcategory) := by
  have := (h.mono_pullback_map_ι_iff f).mpr h'
  have hz : IsZero (⟨kernel ((Modules.pullback f).map 𝒥.ι),
      h.cohSupported_kernel_pullback_map_ι hle⟩ : 𝒦.cohSupported.FullSubcategory) :=
    𝒦.cohSupported.ι.isZero_of_isZero_obj (isZero_kernel_of_mono ((Modules.pullback f).map 𝒥.ι))
  rw [h.homologyClass_strictK0Pullback_strictK0Class, AbelianK0.of_eq_zero_of_isZero hz, sub_zero]

end Coherent

end Pullback

/-! ### Classes on the inverse image -/

section Devissage

variable [Z.sheaf.IsCoherentRing] [W.IsLocallyNoetherian] [CompactSpace W]
  [EssentiallySmall.{w''} W.Coh] (i : W ⟶ Z) [IsClosedImmersion i]
  [EssentiallySmall.{w'} (ker i).strictComplexes.FullSubcategory]

/-- **The class in `K′₀(f⁻¹ D)` of the inverse image of a Cartier divisor.** Let `i : W ⟶ Z` be the
inclusion of the inverse image `W = f⁻¹ D` of an effective Cartier divisor `D` on `X`. Under the
dévissage isomorphism, the homology class of `f^* [K(D)]` is `[𝒪_W] - [Tor₁(𝒪_D, 𝒪_Z)]`. -/
theorem IsEffectiveCartier.cohK0EquivCohSupported_symm_homologyClass_strictK0Pullback
    (h : 𝒥.IsEffectiveCartier) (hi : ker i = 𝒥.extension f) :
    (cohK0EquivCohSupported i rfl).symm
        (homologyClass (ker i) (strictK0Pullback f hi.le h.strictK0Class)) =
      (.of (𝟙_ W.Coh) - (cohK0EquivCohSupported i rfl).symm
        (.of ⟨kernel ((Modules.pullback f).map 𝒥.ι),
          h.cohSupported_kernel_pullback_map_ι hi.le⟩) : CohK0 W) := by
  rw [h.homologyClass_strictK0Pullback_strictK0Class, map_sub,
    cohK0EquivCohSupported_symm_of_cokernel_ι i rfl hi]

/-- If the inverse image `W = f⁻¹ D` of an effective Cartier divisor `D` is an effective Cartier
divisor, then under the dévissage isomorphism the homology class of `f^* [K(D)]` is the class
`[𝒪_W]` in `K′₀(W)`. -/
theorem IsEffectiveCartier.cohK0EquivCohSupported_symm_homologyClass_strictK0Pullback_of_isEffectiveCartier
    (h : 𝒥.IsEffectiveCartier) (h' : (𝒥.extension f).IsEffectiveCartier)
    (hi : ker i = 𝒥.extension f) :
    (cohK0EquivCohSupported i rfl).symm
        (homologyClass (ker i) (strictK0Pullback f hi.le h.strictK0Class)) =
      (.of (𝟙_ W.Coh) : CohK0 W) := by
  rw [h.homologyClass_strictK0Pullback_strictK0Class_of_isEffectiveCartier h',
    cohK0EquivCohSupported_symm_of_cokernel_ι i rfl hi]

end Devissage

end TauCeti.FormalScheme.IdealSheafData
