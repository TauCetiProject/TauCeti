/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Euler-product data with prescribed local factors

An `L`-function is usually specified prime by prime: at each height-one prime `P` of `𝓞 K` one is
given a local power series `F_P` with constant coefficient `1`, typically the reciprocal of a local
polynomial, and the `L`-function is the formal product of the series `F_P(N(P) ^ (-s))`. This file
builds the corresponding multiplicative ideal coefficients,
`TauCeti.EulerProductData.ofLocalPowerSeries`, whose value at a nonzero ideal `I` is
`∏ᶠ P, coeff (v_P(I)) F_P`, with `v_P(I)` the multiplicity of `P` in `I`. Its canonical local power
series at `P` is `F_P` again, and multiplicative coefficient data are determined by their local
power series, so every `EulerProductData` arises in exactly one way from this construction.

The uniqueness rests on the comparison principle
`TauCeti.IdealArithmeticFunction.IsMultiplicative.eq_of_forall_primeIdealPow`: multiplicative
functions that agree on all prime powers are equal.

## Main definitions

* `TauCeti.EulerProductData.ofLocalPowerSeries`: the Euler-product data with prescribed local power
  series.

## Main results

* `TauCeti.EulerProductData.localPowerSeries_ofLocalPowerSeries`: the construction has the
  prescribed local power series.
* `TauCeti.EulerProductData.ext_localPowerSeries` and
  `TauCeti.EulerProductData.ofLocalPowerSeries_localPowerSeries`: Euler-product data are determined
  by, and recovered from, their local power series.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField
open IsDedekindDomain (HeightOneSpectrum)

variable {K : Type*} [Field K] [NumberField K]

namespace EulerProductData

/-! ### The construction -/

/-- The ideal coefficient `∏ᶠ P, coeff (v_P(I)) F_P` at a nonzero ideal `I`, where `v_P(I)` is the
multiplicity of `P` in `I`. -/
private noncomputable def localCoeffProd (F : HeightOneSpectrum (𝓞 K) → PowerSeries ℂ)
    (I : (Ideal (𝓞 K))⁰) : ℂ :=
  ∏ᶠ P : HeightOneSpectrum (𝓞 K), PowerSeries.coeff (multiplicity P.asIdeal (I : Ideal (𝓞 K)))
    (F P)

/-- Only the finitely many primes dividing `I` contribute to the product defining the coefficient
at `I`. -/
private theorem hasFiniteMulSupport_coeff_multiplicity {F : HeightOneSpectrum (𝓞 K) → PowerSeries ℂ}
    (hF : ∀ P, (F P).constantCoeff = 1) (I : (Ideal (𝓞 K))⁰) :
    Function.HasFiniteMulSupport fun P : HeightOneSpectrum (𝓞 K) ↦
      PowerSeries.coeff (multiplicity P.asIdeal (I : Ideal (𝓞 K))) (F P) := by
  refine (Ideal.hasFiniteSupport_multiplicity (I : Ideal (𝓞 K))).subset fun P hP ↦ ?_
  simp only [Function.mem_mulSupport, Function.mem_support] at hP ⊢
  intro h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hF P] at hP
  exact hP rfl

private theorem isMultiplicative_localCoeffProd {F : HeightOneSpectrum (𝓞 K) → PowerSeries ℂ}
    (hF : ∀ P, (F P).constantCoeff = 1) :
    IdealArithmeticFunction.IsMultiplicative (localCoeffProd F) := by
  refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
  · simp [localCoeffProd, hF]
  · rw [localCoeffProd, localCoeffProd, localCoeffProd,
      ← finprod_mul_distrib (hasFiniteMulSupport_coeff_multiplicity hF I)
        (hasFiniteMulSupport_coeff_multiplicity hF J)]
    refine finprod_congr fun P ↦ ?_
    rw [P.multiplicity_mul_nonZeroDivisors]
    -- Relatively prime ideals are not both divisible by `P`, so one multiplicity vanishes.
    have hfin (A : (Ideal (𝓞 K))⁰) : FiniteMultiplicity P.asIdeal (A : Ideal (𝓞 K)) :=
      FiniteMultiplicity.of_prime_left P.prime (nonZeroDivisors.coe_ne_zero A)
    by_cases hI : multiplicity P.asIdeal (I : Ideal (𝓞 K)) = 0
    · rw [hI, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, hF P, one_mul]
    · have hJ : multiplicity P.asIdeal (J : Ideal (𝓞 K)) = 0 := by
        rw [multiplicity_eq_zero (hfin J)]
        exact fun hPJ ↦ P.prime.not_isUnit
          (hIJ ((multiplicity_ne_zero (hfin I)).mp hI) hPJ)
      rw [hJ, add_zero, PowerSeries.coeff_zero_eq_constantCoeff, hF P, mul_one]

/-- **Euler-product data with prescribed local power series.** Given a power series `F P` with
constant coefficient `1` at every height-one prime `P`, the coefficient at a nonzero ideal `I` is
`∏ᶠ P, coeff (v_P(I)) (F P)`, where `v_P(I)` is the multiplicity of `P` in `I`. Its local power
series at `P` is `F P` (`TauCeti.EulerProductData.localPowerSeries_ofLocalPowerSeries`). -/
noncomputable def ofLocalPowerSeries (F : HeightOneSpectrum (𝓞 K) → PowerSeries ℂ)
    (hF : ∀ P, (F P).constantCoeff = 1) : EulerProductData K where
  toIdealArithmeticFunction := localCoeffProd F
  isMultiplicative := isMultiplicative_localCoeffProd hF

variable {F : HeightOneSpectrum (𝓞 K) → PowerSeries ℂ} (hF : ∀ P, (F P).constantCoeff = 1)

/-- The coefficient of `ofLocalPowerSeries F hF` at a nonzero ideal `I` is the product over the
height-one primes `P` of the coefficients of `F P` at the multiplicity of `P` in `I`. -/
theorem ofLocalPowerSeries_apply (I : (Ideal (𝓞 K))⁰) :
    ofLocalPowerSeries F hF I =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        PowerSeries.coeff (multiplicity P.asIdeal (I : Ideal (𝓞 K))) (F P) :=
  (rfl)

/-- At the prime power `P ^ n`, the coefficient of `ofLocalPowerSeries F hF` is the `n`-th
coefficient of `F P`. -/
@[simp]
theorem ofLocalPowerSeries_primeIdealPow (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    ofLocalPowerSeries F hF (P.primeIdealPow n) = PowerSeries.coeff n (F P) := by
  rw [ofLocalPowerSeries_apply, finprod_eq_single _ P fun Q hQ ↦ by
    rw [HeightOneSpectrum.multiplicity_primeIdealPow_of_ne hQ,
      PowerSeries.coeff_zero_eq_constantCoeff, hF Q],
    P.multiplicity_primeIdealPow_self (IsNoetherian.noetherian _)]

/-- **The prescribed local power series are recovered.** -/
@[simp]
theorem localPowerSeries_ofLocalPowerSeries (P : HeightOneSpectrum (𝓞 K)) :
    (ofLocalPowerSeries F hF).localPowerSeries P = F P := by
  ext n
  rw [coeff_localPowerSeries, ofLocalPowerSeries_primeIdealPow]

/-- **Euler-product data are determined by their local power series.** -/
theorem ext_localPowerSeries {D E : EulerProductData K}
    (h : ∀ P, D.localPowerSeries P = E.localPowerSeries P) : D = E := by
  refine EulerProductData.ext fun I ↦ congrFun (D.isMultiplicative.eq_of_forall_primeIdealPow
    E.isMultiplicative fun P n ↦ ?_) I
  rw [← coeff_localPowerSeries, ← coeff_localPowerSeries, h P]

/-- **Every Euler-product datum is built from its local power series.** -/
@[simp]
theorem ofLocalPowerSeries_localPowerSeries (D : EulerProductData K) :
    ofLocalPowerSeries D.localPowerSeries D.constantCoeff_localPowerSeries = D :=
  ext_localPowerSeries fun P ↦ localPowerSeries_ofLocalPowerSeries _ P

end EulerProductData

end TauCeti
