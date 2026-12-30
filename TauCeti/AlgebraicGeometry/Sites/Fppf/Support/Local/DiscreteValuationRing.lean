/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Local.DimensionOne
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Local fppf cohomology of the multiplicative group over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K` and maximal ideal `𝔪`. Then

`H⁰_𝔪(R, 𝔾_m) = 0` and `H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ ≃ ℤ`,

the second isomorphism being the negative of the normalized additive valuation: it is the logarithm
of the multiplicative `𝔪`-adic valuation, and sends the class of a uniformizer to `-1`. The
isomorphism `H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ` holds for every local domain of dimension one, and is
`TauCeti.localFppfCohomology.quotientUnitsEquiv`.

## Main declarations

* `TauCeti.localFppfCohomology.subsingleton_zero_Gm_of_isDiscreteValuationRing`:
  `H⁰_𝔪(R, 𝔾_m) = 0`;
* `TauCeti.localFppfCohomology.valuationEquiv R K`: the isomorphism `H¹_𝔪(R, 𝔾_m) ≃ ℤ` sending the
  class of `x` to the logarithm of the multiplicative `𝔪`-adic valuation of `x`, which is `-1` on
  uniformizers.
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
  subsingleton_zero_Gm_of_ringKrullDim_ne_zero R
    (by simp [IsDiscreteValuationRing.ringKrullDim_eq_one])

variable (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The kernel of `fractionUnitsδ` consists of the elements of multiplicative valuation one. -/
private lemma ker_fractionUnitsδ_eq_ker_valuationOfNeZero :
    (fractionUnitsδ (IsDiscreteValuationRing.ringKrullDim_eq_one R) K).ker =
      ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero
        (K := K)).toAdditiveLeft.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, MonoidHom.toAdditiveLeft_apply_apply,
    toAdd_eq_zero, ← ofMul_toMul x, fractionUnitsδ_eq_zero_iff, toMul_ofMul]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ HeightOneSpectrum.valuation_of_unit_eq _ r, fun h ↦ ?_⟩
  have hv := IsDiscreteValuationRing.integers_valuation_maximalIdeal (R := R) (K := K)
  rw [HeightOneSpectrum.valuationOfNeZero_eq_iff] at h
  obtain ⟨r, hr⟩ := hv.exists_of_le_one h.le
  have hu : IsUnit r := hv.isUnit_of_one (hr ▸ x.toMul.isUnit) (hr ▸ h)
  exact ⟨hu.unit, Units.ext hr⟩

/-- The logarithm of the multiplicative `𝔪`-adic valuation is surjective on `Kˣ`. -/
private lemma toAdditiveLeft_valuationOfNeZero_surjective :
    Function.Surjective ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero
      (K := K)).toAdditiveLeft := by
  rw [MonoidHom.coe_toAdditiveLeft]
  exact Multiplicative.toAdd.surjective.comp
    (((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero_surjective K).comp
      Additive.toMul.surjective)

/-- **`H¹_𝔪(R, 𝔾_m) ≃ ℤ`** for a discrete valuation ring `R` with fraction field `K`, sending the
class of `x ∈ Kˣ` to the logarithm of its multiplicative `𝔪`-adic valuation. The class of a
uniformizer goes to `-1`, so this is the negative of the normalized additive valuation. -/
def valuationEquiv : localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 ≃+ ℤ :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _
    (fractionUnitsδ_surjective (IsDiscreteValuationRing.ringKrullDim_eq_one R) K)).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (ker_fractionUnitsδ_eq_ker_valuationOfNeZero R K)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (toAdditiveLeft_valuationOfNeZero_surjective R K))

/-- The class of `x ∈ Kˣ` corresponds to the logarithm of the multiplicative `𝔪`-adic valuation of
`x`, which is `-1` on uniformizers. -/
theorem valuationEquiv_fractionUnitsδ (x : Additive Kˣ) :
    valuationEquiv R K
        (fractionUnitsδ (IsDiscreteValuationRing.ringKrullDim_eq_one R) K x) =
      ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero x.toMul).toAdd := by
  rw [valuationEquiv, AddEquiv.trans_apply,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk,
    MonoidHom.toAdditiveLeft_apply_apply]

end

end TauCeti.localFppfCohomology
