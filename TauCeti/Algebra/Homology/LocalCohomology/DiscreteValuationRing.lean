/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Homology.LocalCohomology.RightDerived
public import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
public import TauCeti.RingTheory.DiscreteValuationRing.PrimaryComponent
import TauCeti.Algebra.Category.ModuleCat.Ext.QuotientRange

/-!
# Local cohomology of a discrete valuation ring

For a discrete valuation ring `(R, 𝔪)` with fraction ring `K`, `K` and `K ⧸ R` are injective
`R`-modules, giving a two-term injective resolution `0 ⟶ R ⟶ K ⟶ K ⧸ R ⟶ 0`
(`localCohomology.fractionRingInjectiveResolution`). Since `K` has no nonzero `𝔪`-power torsion
while `K ⧸ R` is `𝔪`-power torsion, `localCohomology.isoRightDerivedPrimaryComponent` gives
`H¹_𝔪(R) ≅ K ⧸ R` (`localCohomology.maximalIdealOneObjIsoQuotientFractionRing`), and
`H^{n+2}_𝔪(R) = 0` for all `n : ℕ`.

## Main definitions

* `localCohomology.fractionRingInjectiveResolution R K`: the two-term injective resolution
  `0 ⟶ R ⟶ K ⟶ K ⧸ R ⟶ 0` of `R` as an `R`-module.
* `localCohomology.maximalIdealOneObjIsoQuotientFractionRing R K` and
  `localCohomology.maximalIdealOneObjLinearEquivQuotientFractionRing R K`: for a discrete
  valuation ring `(R, 𝔪)` with fraction ring `K`, the isomorphism
  `(localCohomology 𝔪 1).obj (.of R R) ≅ .of R (K ⧸ R)` and its `R`-linear equivalence.

## Main results

* `localCohomology.isZero_obj_maximalIdeal_add_two_of_isDiscreteValuationRing`: for a discrete
  valuation ring `(R, 𝔪)`, `H^{n+2}_𝔪(R) = 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Exercise III.3.3.
* A. Grothendieck, *Local Cohomology* (notes by R. Hartshorne), Lecture Notes in Mathematics 41,
  Springer, 1967, Proposition 2.8.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace localCohomology

section DiscreteValuationRing

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The two-term injective resolution `0 ⟶ R ⟶ K ⟶ K ⧸ R ⟶ 0` of `R` as an `R`-module. -/
def fractionRingInjectiveResolution : InjectiveResolution (ModuleCat.of R R) :=
  let S := (Algebra.linearMap R K).quotientRangeShortComplex
  letI : Injective S.X₂ := Module.injective_object_of_injective_module R K
  letI : Injective S.X₃ := Module.injective_object_of_injective_module R _
  (InjectiveResolution.self S.X₃).ofShortExact
    (LinearMap.shortExact_quotientRangeShortComplex (FaithfulSMul.algebraMap_injective R K))

/-- The degree-zero term of `fractionRingInjectiveResolution R K` is `K`. -/
def fractionRingInjectiveResolutionCocomplexXZeroIso :
    (fractionRingInjectiveResolution R K).cocomplex.X 0 ≅ .of R K :=
  Iso.refl _

/-- The degree-one term of `fractionRingInjectiveResolution R K` is `K ⧸ R`. -/
def fractionRingInjectiveResolutionCocomplexXOneIso :
    (fractionRingInjectiveResolution R K).cocomplex.X 1 ≅
      .of R (K ⧸ LinearMap.range (Algebra.linearMap R K)) :=
  Iso.refl _

/-- All terms of `fractionRingInjectiveResolution R K` in degrees `≥ 2` vanish. -/
lemma isZero_fractionRingInjectiveResolution_cocomplex_X_add_two (n : ℕ) :
    IsZero ((fractionRingInjectiveResolution R K).cocomplex.X (n + 2)) := by
  dsimp only [fractionRingInjectiveResolution]
  rw [InjectiveResolution.ofShortExact_cocomplex, CochainComplex.augment_X_succ]
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0
    (.of R (K ⧸ LinearMap.range (Algebra.linearMap R K))) (n + 1) (Nat.succ_ne_zero n)

/-- The augmentation `R ⟶ I⁰` of `fractionRingInjectiveResolution R K` is the algebra map
`R → K`. -/
lemma fractionRingInjectiveResolution_ι₀_comp :
    (fractionRingInjectiveResolution R K).ι₀ ≫
        (fractionRingInjectiveResolutionCocomplexXZeroIso R K).hom =
      ModuleCat.ofHom (Algebra.linearMap R K) := by
  dsimp only [fractionRingInjectiveResolution, fractionRingInjectiveResolutionCocomplexXZeroIso]
  rw [InjectiveResolution.ofShortExact_ι₀]
  exact Category.comp_id _

/-- The differential `I⁰ ⟶ I¹` of `fractionRingInjectiveResolution R K` is the quotient map
`K → K ⧸ R`. -/
lemma fractionRingInjectiveResolution_cocomplex_d_zero_one :
    (fractionRingInjectiveResolutionCocomplexXZeroIso R K).inv ≫
        (fractionRingInjectiveResolution R K).cocomplex.d 0 1 ≫
        (fractionRingInjectiveResolutionCocomplexXOneIso R K).hom =
      ModuleCat.ofHom (LinearMap.range (Algebra.linearMap R K)).mkQ := by
  let S := (Algebra.linearMap R K).quotientRangeShortComplex
  let _ : Injective S.X₃ := Module.injective_object_of_injective_module R _
  have hd : (fractionRingInjectiveResolution R K).cocomplex.d 0 1 =
      S.g ≫ (InjectiveResolution.self S.X₃).ι₀ :=
    CochainComplex.augment_d_zero_one _ _ (by simp)
  rw [hd, ← InjectiveResolution.ι_f_zero]
  ext x
  rfl

private lemma isZero_fractionRingCocomplex_zero :
    let 𝔪 := IsLocalRing.maximalIdeal R
    IsZero (((𝔪.primaryComponentFunctor.{u}.mapHomologicalComplex _).obj
      (fractionRingInjectiveResolution R K).cocomplex).X 0) := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have : Subsingleton (𝔪.primaryComponent K) :=
    TauCeti.IsDiscreteValuationRing.primaryComponent_maximalIdeal_fractionRing R K ▸ inferInstance
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _)
    (𝔪.primaryComponentFunctor.mapIso (fractionRingInjectiveResolutionCocomplexXZeroIso R K).symm ≪≫
      𝔪.primaryComponentFunctorObjIso (.of R K))

private lemma isZero_fractionRingCocomplex_two :
    let 𝔪 := IsLocalRing.maximalIdeal R
    IsZero (((𝔪.primaryComponentFunctor.{u}.mapHomologicalComplex _).obj
      (fractionRingInjectiveResolution R K).cocomplex).X 2) :=
  (IsLocalRing.maximalIdeal R).primaryComponentFunctor.{u}.map_isZero
    (isZero_fractionRingInjectiveResolution_cocomplex_X_add_two R K 0)

/-- Over a discrete valuation ring `(R, 𝔪)` with fraction field `K`, `H¹_𝔪(R) ≅ K ⧸ R`,
computed from the two-term injective resolution `0 ⟶ R ⟶ K ⟶ K ⧸ R ⟶ 0`. -/
def maximalIdealOneObjIsoQuotientFractionRing :
    ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (.of R R)) ≅
      .of R (K ⧸ LinearMap.range (Algebra.linearMap R K)) :=
  let 𝔪 := IsLocalRing.maximalIdeal R; let I := fractionRingInjectiveResolution R K
  let C := (𝔪.primaryComponentFunctor.{u}.mapHomologicalComplex _).obj I.cocomplex
  ((isoRightDerivedPrimaryComponent 𝔪 1).app (.of R R)) ≪≫
    I.isoRightDerivedObj 𝔪.primaryComponentFunctor.{u} 1 ≪≫
    (C.isoHomologyπ 0 1 (by simp) ((isZero_fractionRingCocomplex_zero R K).eq_of_src _ _)).symm ≪≫
    C.iCyclesIso 1 2 (by simp) ((isZero_fractionRingCocomplex_two R K).eq_of_tgt _ _) ≪≫
    𝔪.primaryComponentFunctor.mapIso (fractionRingInjectiveResolutionCocomplexXOneIso R K) ≪≫
    𝔪.primaryComponentFunctorObjIso (.of R (K ⧸ LinearMap.range (Algebra.linearMap R K))) ≪≫
    (LinearEquiv.ofTop _
      (TauCeti.IsDiscreteValuationRing.primaryComponent_maximalIdeal_quotient_fractionRing
        R K)).toModuleIso

/-- On the two-term injective resolution `fractionRingInjectiveResolution R K`,
`maximalIdealOneObjIsoQuotientFractionRing` sends the homology class of a `1`-cycle in
`Γ_𝔪(K ⧸ R)` to its underlying element in `K ⧸ R`. -/
lemma homologyπ_comp_maximalIdealOneObjIsoQuotientFractionRing_hom :
    let 𝔪 := IsLocalRing.maximalIdeal R
    let C := (𝔪.primaryComponentFunctor.{u}.mapHomologicalComplex _).obj
      (fractionRingInjectiveResolution R K).cocomplex
    C.homologyπ 1 ≫ ((fractionRingInjectiveResolution R K).isoRightDerivedObj
          𝔪.primaryComponentFunctor.{u} 1).inv ≫
        (isoRightDerivedPrimaryComponent 𝔪 1).inv.app (.of R R) ≫
        (maximalIdealOneObjIsoQuotientFractionRing R K).hom =
      C.iCycles 1 ≫
        (𝔪.primaryComponentFunctor.mapIso
          (fractionRingInjectiveResolutionCocomplexXOneIso R K)).hom ≫
        (𝔪.primaryComponentFunctorObjIso
          (.of R (K ⧸ LinearMap.range (Algebra.linearMap R K)))).hom ≫
        (LinearEquiv.ofTop _
          (TauCeti.IsDiscreteValuationRing.primaryComponent_maximalIdeal_quotient_fractionRing
            R K)).toModuleIso.hom := by
  intro 𝔪 C
  dsimp only [𝔪, C]
  simp only [maximalIdealOneObjIsoQuotientFractionRing, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.iCyclesIso_hom]

/-- Over a discrete valuation ring `(R, 𝔪)` with fraction field `K`, `H¹_𝔪(R)` is `R`-linearly
equivalent to `K ⧸ R`. -/
def maximalIdealOneObjLinearEquivQuotientFractionRing :
    ((localCohomology (IsLocalRing.maximalIdeal R) 1).obj (.of R R)) ≃ₗ[R]
      K ⧸ LinearMap.range (Algebra.linearMap R K) :=
  (maximalIdealOneObjIsoQuotientFractionRing R K).toLinearEquiv

/-- `maximalIdealOneObjLinearEquivQuotientFractionRing` acts by the forward map of
`maximalIdealOneObjIsoQuotientFractionRing`. -/
@[simp]
lemma maximalIdealOneObjLinearEquivQuotientFractionRing_apply
    (x : (localCohomology (IsLocalRing.maximalIdeal R) 1).obj (.of R R)) :
    maximalIdealOneObjLinearEquivQuotientFractionRing R K x =
      (maximalIdealOneObjIsoQuotientFractionRing R K).hom x := (rfl)

/-- Over a discrete valuation ring `(R, 𝔪)`, `H^{n+2}_𝔪(R) = 0` for every `n : ℕ`. -/
theorem isZero_obj_maximalIdeal_add_two_of_isDiscreteValuationRing (n : ℕ) :
    IsZero ((localCohomology (IsLocalRing.maximalIdeal R) (n + 2)).obj (.of R R)) := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  let S := (Algebra.linearMap R (FractionRing R)).quotientRangeShortComplex
  let _ : Injective S.X₂ := Module.injective_object_of_injective_module R (FractionRing R)
  let _ : Injective S.X₃ := Module.injective_object_of_injective_module R _
  have hS : S.ShortExact :=
    LinearMap.shortExact_quotientRangeShortComplex (FaithfulSMul.algebraMap_injective R _)
  refine IsZero.of_iso ?_ ((isoRightDerivedPrimaryComponent 𝔪 (n + 2)).app (.of R R) ≪≫
    𝔪.primaryComponentFunctor.{u}.rightDerivedObjX₁IsoOfShortExact hS n)
  exact Functor.isZero_rightDerived_obj_injective_succ 𝔪.primaryComponentFunctor.{u} n S.X₃

end DiscreteValuationRing

end localCohomology
