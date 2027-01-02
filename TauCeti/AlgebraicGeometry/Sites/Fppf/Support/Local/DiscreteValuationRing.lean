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
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Local fppf cohomology of the multiplicative group over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K` and maximal ideal `𝔪`. Then

`H⁰_𝔪(R, 𝔾_m) = 0` and `H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ ≃ ℤ`,

the second isomorphism being the negative of the normalized additive valuation: it is the logarithm
of the multiplicative `𝔪`-adic valuation, and sends the class of a uniformizer to `-1`. The
isomorphism `H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ` is the case of a discrete valuation ring in
`TauCeti.localFppfCohomology.quotientUnitsEquiv`, and `Kˣ / Rˣ ≃ ℤ` is
`TauCeti.IsDiscreteValuationRing.quotientUnitsAddEquivInt`.

## Main declarations

* `TauCeti.localFppfCohomology.subsingleton_zero_Gm_of_isDiscreteValuationRing`:
  `H⁰_𝔪(R, 𝔾_m) = 0`;
* `TauCeti.localFppfCohomology.valuationEquiv R K`: the isomorphism `H¹_𝔪(R, 𝔾_m) ≃ ℤ` sending the
  class of `x` to the logarithm of the multiplicative `𝔪`-adic valuation of `x`, which is `-1` on
  uniformizers.
-/

public section

universe u v

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

namespace TauCeti.localFppfCohomology

noncomputable section

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **`H⁰_𝔪(R, 𝔾_m) = 0`** for a discrete valuation ring `R`. -/
instance subsingleton_zero_Gm_of_isDiscreteValuationRing :
    Subsingleton (localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 0) :=
  subsingleton_zero_Gm_of_ringKrullDim_ne_zero R
    (by simp [IsDiscreteValuationRing.ringKrullDim_eq_one])

variable (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **`H¹_𝔪(R, 𝔾_m) ≃ ℤ`** for a discrete valuation ring `R` with fraction field `K`, sending the
class of `x ∈ Kˣ` to the logarithm of its multiplicative `𝔪`-adic valuation. The class of a
uniformizer goes to `-1`, so this is the negative of the normalized additive valuation. -/
def valuationEquiv : localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 ≃+ ℤ :=
  (quotientUnitsEquiv (IsDiscreteValuationRing.ringKrullDim_eq_one R).le
    (IsLocalRing.exists_mem_maximalIdeal_mem_nonZeroDivisors
      (IsDiscreteValuationRing.ringKrullDim_eq_one R ▸ zero_lt_one)) K).symm.trans
    (TauCeti.IsDiscreteValuationRing.quotientUnitsAddEquivInt R K)

/-- The class of `x ∈ Kˣ` corresponds to the logarithm of the multiplicative `𝔪`-adic valuation of
`x`, which is `-1` on uniformizers. -/
theorem valuationEquiv_fractionUnitsδ (x : Additive Kˣ) :
    valuationEquiv R K
        (fractionUnitsδ (IsDiscreteValuationRing.ringKrullDim_eq_one R).le
          (IsLocalRing.exists_mem_maximalIdeal_mem_nonZeroDivisors
            (IsDiscreteValuationRing.ringKrullDim_eq_one R ▸ zero_lt_one)) K x) =
      ((IsDiscreteValuationRing.maximalIdeal R).valuationOfNeZero x.toMul).toAdd := by
  rw [valuationEquiv, AddEquiv.trans_apply, ← quotientUnitsEquiv_mk, AddEquiv.symm_apply_apply,
    TauCeti.IsDiscreteValuationRing.quotientUnitsAddEquivInt_mk]

end

end TauCeti.localFppfCohomology
