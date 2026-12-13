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

Two comparison principles for multiplicative ideal arithmetic functions underlie this: functions
that agree on all prime powers are equal, and a bound on the prime-power values propagates to all
nonzero ideals. The second is how coefficient bounds at the primes, such as the Hasse bound for an
elliptic curve, give absolute convergence of the ideal-indexed Dirichlet series.

## Main definitions

* `TauCeti.EulerProductData.ofLocalPowerSeries`: the Euler-product data with prescribed local power
  series.

## Main results

* `TauCeti.IdealArithmeticFunction.IsMultiplicative.eq_of_forall_primeIdealPow`: multiplicative
  functions agreeing on all prime powers are equal.
* `TauCeti.IdealArithmeticFunction.IsMultiplicative.norm_apply_le`: a bound on prime-power values
  bounds every value.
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

namespace IdealArithmeticFunction

variable {f g : IdealArithmeticFunction K}

/-- **Multiplicative functions are determined by their prime-power values.** -/
theorem IsMultiplicative.eq_of_forall_primeIdealPow (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative)
    (h : ∀ (P : HeightOneSpectrum (𝓞 K)) (n : ℕ), f (P.primeIdealPow n) = g (P.primeIdealPow n)) :
    f = g := by
  funext I
  obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  rw [hf.map_prod_pow S e I hI, hg.map_prod_pow S e I hI]
  -- `map_prod_pow` names the prime powers by their underlying ideals.
  exact Finset.prod_congr rfl fun P _ ↦ by
    convert h P (e P) using 2 <;> exact Subtype.ext (P.coe_primeIdealPow (e P)).symm

/-- **A bound at the prime powers bounds a multiplicative function everywhere.** If every
prime-power value of `f` is at most the corresponding value of `g` in norm, then so is every
value. -/
theorem IsMultiplicative.norm_apply_le (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ (P : HeightOneSpectrum (𝓞 K)) (n : ℕ),
      ‖f (P.primeIdealPow n)‖ ≤ ‖g (P.primeIdealPow n)‖) (I : (Ideal (𝓞 K))⁰) :
    ‖f I‖ ≤ ‖g I‖ := by
  obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  rw [hf.map_prod_pow S e I hI, hg.map_prod_pow S e I hI, norm_prod, norm_prod]
  -- `map_prod_pow` names the prime powers by their underlying ideals.
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun P _ ↦ by
    convert h P (e P) using 3 <;> exact Subtype.ext (P.coe_primeIdealPow (e P)).symm

end IdealArithmeticFunction

namespace EulerProductData

/-! ### Prime-power multiplicities -/

/-- The multiplicity of a height-one prime in a product of nonzero ideals is the sum of its
multiplicities in the factors. -/
private theorem multiplicity_mul (P : HeightOneSpectrum (𝓞 K)) (I J : (Ideal (𝓞 K))⁰) :
    multiplicity P.asIdeal ((I * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      multiplicity P.asIdeal (I : Ideal (𝓞 K)) + multiplicity P.asIdeal (J : Ideal (𝓞 K)) :=
  _root_.multiplicity_mul P.prime
    (FiniteMultiplicity.of_prime_left P.prime (nonZeroDivisors.coe_ne_zero (I * J)))

/-- The multiplicity of a height-one prime `P` in the prime power `P ^ n` is `n`. -/
private theorem multiplicity_primeIdealPow_self (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    multiplicity P.asIdeal ((P.primeIdealPow n : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = n := by
  rw [HeightOneSpectrum.coe_primeIdealPow, multiplicity_pow_self_of_prime P.prime]

/-- A height-one prime `Q` does not occur in a power of a different height-one prime `P`. -/
private theorem multiplicity_primeIdealPow_of_ne {P Q : HeightOneSpectrum (𝓞 K)} (hQP : Q ≠ P)
    (n : ℕ) : multiplicity Q.asIdeal ((P.primeIdealPow n : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 0 := by
  rw [HeightOneSpectrum.coe_primeIdealPow]
  refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hQP ?_
  have hQP' := Q.prime.dvd_of_dvd_pow hdvd
  rw [Q.prime.dvd_prime_iff_associated P.prime, associated_iff_eq] at hQP'
  exact HeightOneSpectrum.ext hQP'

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
    rw [multiplicity_mul]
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
    rw [multiplicity_primeIdealPow_of_ne hQ, PowerSeries.coeff_zero_eq_constantCoeff, hF Q],
    multiplicity_primeIdealPow_self]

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
