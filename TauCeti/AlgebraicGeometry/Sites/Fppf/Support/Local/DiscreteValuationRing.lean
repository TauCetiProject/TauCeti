/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Local
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Units
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Local fppf cohomology of the multiplicative group over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K` and maximal ideal `𝔪`. The punctured
spectrum of `R` is `Spec K`, and every line bundle on `Spec R` is trivial, so the long exact
sequence of local cohomology gives

`H⁰_𝔪(R, 𝔾_m) = 0` and `H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ ≃ ℤ`,

the second isomorphism being the valuation.

## Main declarations

* `TauCeti.localFppfCohomology.fractionUnitsδ R K`: the class in `H¹_𝔪(R, 𝔾_m)` of a nonzero element
  of `K`;
* `TauCeti.localFppfCohomology.fractionUnitsδ_eq_zero_iff` and
  `TauCeti.localFppfCohomology.fractionUnitsδ_surjective`: its kernel is `Rˣ`, and it is surjective;
* `TauCeti.localFppfCohomology.quotientUnitsEquiv R K`: the isomorphism `Kˣ / Rˣ ≃ H¹_𝔪(R, 𝔾_m)`;
* `TauCeti.localFppfCohomology.valuationEquiv R K`: the isomorphism `H¹_𝔪(R, 𝔾_m) ≃ ℤ` sending the
  class of `x` to the additive form of the `𝔪`-adic valuation of `x`.
-/

public section

universe u v

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory IsDedekindDomain

namespace TauCeti.localFppfCohomology

noncomputable section

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **`H⁰_𝔪(R, 𝔾_m) = 0`** for a discrete valuation ring `R`. -/
instance subsingleton_zero_Gm_of_isDiscreteValuationRing :
    Subsingleton (localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 0) :=
  subsingleton_zero_Gm R (by simp [IsDiscreteValuationRing.ringKrullDim_eq_one])

/-- The functions on the complement of the closed point of a discrete valuation ring form its
fraction field. -/
private lemma isFractionRing_specRestrict :
    letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
      (IsLocalRing.closedPointCloseds R)).toAlgebra
    IsFractionRing R Γ((overOpens (Over.mk (𝟙 (Spec (.of R))))
      (IsLocalRing.closedPointCloseds R).compl).left, ⊤) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
      (IsLocalRing.closedPointCloseds R)).toAlgebra
  refine hϖ.isLocalizationAway_iff_isFractionRing.1
    (fppfCohomologyWithSupport.isLocalization_away_specRestrict _ _ ?_)
  rw [IsLocalRing.compl_closedPointCloseds]
  simpa using IsLocalRing.puncturedSpectrum_eq_iSup_basicOpen R (s := {ϖ}) (by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical])

variable (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The fraction field of a discrete valuation ring is the ring of functions on the complement of
the closed point. -/
private def fractionEquiv :
    K ≃+* Γ((overOpens (Over.mk (𝟙 (Spec (.of R))))
      (IsLocalRing.closedPointCloseds R).compl).left, ⊤) :=
  letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  haveI := isFractionRing_specRestrict R
  (IsLocalization.algEquiv (nonZeroDivisors R) K _).toRingEquiv

private lemma fractionEquiv_algebraMap (r : R) :
    fractionEquiv R K (algebraMap R K r) =
      fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
        (IsLocalRing.closedPointCloseds R) r :=
  letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  haveI := isFractionRing_specRestrict R
  (IsLocalization.algEquiv (nonZeroDivisors R) K _).commutes r

/-- The class in `H¹_𝔪(R, 𝔾_m)` of a nonzero element of the fraction field `K` of a discrete
valuation ring `R`: the image under the connecting map of the corresponding unit on the complement
`Spec K` of the closed point. -/
def fractionUnitsδ :
    Additive Kˣ →+ localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 :=
  (fppfCohomologyWithSupport.unitsδ _ _).comp
    (Units.map (fractionEquiv R K : K →* _)).toAdditive

variable {R K}

/-- An element of `Kˣ` has trivial class in `H¹_𝔪(R, 𝔾_m)` exactly when it is a unit of `R`. -/
theorem fractionUnitsδ_eq_zero_iff {x : Kˣ} :
    fractionUnitsδ R K (Additive.ofMul x) = 0 ↔
      ∃ r : Rˣ, Units.map (algebraMap R K : R →* K) r = x := by
  rw [fractionUnitsδ, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    fppfCohomologyWithSupport.unitsδ_spec_eq_zero_iff]
  refine exists_congr fun r ↦ ?_
  have h := (fractionEquiv R K).injective.eq_iff (a := algebraMap R K r) (b := x)
  rw [fractionEquiv_algebraMap] at h
  rw [Units.ext_iff, Units.ext_iff]
  -- the underlying element of `Units.map φ r` is `φ r` by definition
  exact h

/-- The kernel of `fractionUnitsδ` consists of the elements of valuation zero. -/
private lemma fractionUnitsδ_eq_zero_iff_valuationOfNeZero {x : Kˣ} :
    fractionUnitsδ R K (Additive.ofMul x) = 0 ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero x = 1 := by
  rw [fractionUnitsδ_eq_zero_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ HeightOneSpectrum.valuation_of_unit_eq _ r, fun h ↦ ?_⟩
  have hv := IsDiscreteValuationRing.integers_valuation_maximalIdeal (R := R) (K := K)
  rw [HeightOneSpectrum.valuationOfNeZero_eq_iff] at h
  obtain ⟨r, hr⟩ := hv.exists_of_le_one h.le
  have hu : IsUnit r := hv.isUnit_of_one (hr ▸ x.isUnit) (hr ▸ h)
  exact ⟨hu.unit, Units.ext hr⟩

variable (R K)

/-- Every class in `H¹_𝔪(R, 𝔾_m)` is the class of an element of `Kˣ`, since every line bundle on
`Spec R` is trivial. -/
theorem fractionUnitsδ_surjective : Function.Surjective (fractionUnitsδ R K) := by
  have : Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
      (Over.mk (𝟙 (Spec (.of R)))).left) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing R
  have := (subsingleton_fppfCohomology_Gm_one_iff (Over.mk (𝟙 (Spec (.of R))))).2 this
  exact fppfCohomologyWithSupport.unitsδ_surjective.comp fun u ↦
    ⟨Additive.ofMul (Units.map ((fractionEquiv R K).symm : _ →* K) u.toMul),
      Additive.toMul.injective (Units.ext (by simp))⟩

/-- **`Kˣ / Rˣ ≃ H¹_𝔪(R, 𝔾_m)`** for a discrete valuation ring `R` with fraction field `K`, sending
the class of `x` to `fractionUnitsδ R K x`. -/
def quotientUnitsEquiv :
    Additive Kˣ ⧸ (Units.map (algebraMap R K : R →* K)).toAdditive.range ≃+
      localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun x ↦
    (fractionUnitsδ_eq_zero_iff (x := x.toMul)).symm)).trans
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (fractionUnitsδ_surjective R K))

lemma quotientUnitsEquiv_mk (x : Additive Kˣ) :
    quotientUnitsEquiv R K (QuotientAddGroup.mk x) = fractionUnitsδ R K x :=
  (rfl)

/-- **`H¹_𝔪(R, 𝔾_m) ≃ ℤ`** for a discrete valuation ring `R` with fraction field `K`, through the
additive form of the `𝔪`-adic valuation on `Kˣ`. -/
def valuationEquiv : localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 ≃+ ℤ :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (fractionUnitsδ_surjective R K)).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun x ↦
      fractionUnitsδ_eq_zero_iff_valuationOfNeZero (x := x.toMul))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero (K := K)).toAdditiveLeft
      ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero_surjective K))

/-- The class of `x ∈ Kˣ` corresponds to the additive form of the `𝔪`-adic valuation of `x`, which
is `-1` on uniformizers. -/
lemma valuationEquiv_fractionUnitsδ (x : Additive Kˣ) :
    valuationEquiv R K (fractionUnitsδ R K x) =
      ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero x.toMul).toAdd := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _
      (fractionUnitsδ_surjective R K)).symm (fractionUnitsδ R K x) = QuotientAddGroup.mk x := by
    rw [AddEquiv.symm_apply_eq]
    -- the isomorphism induced by a homomorphism sends the class of `x` to its image by definition
    rfl
  rw [valuationEquiv, AddEquiv.trans_apply, h]
  -- both remaining isomorphisms are given on the class of `x` by definition
  rfl

end

end TauCeti.localFppfCohomology
