/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Translation
public import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# Strictly positive modes of the complete oscillator factor

Positive Heisenberg modes commute with the annihilation factor. Their action on the
creation exponential is a scalar monomial, giving the full oscillator commutator
on every Fock state without choosing a rank or a finite set of modes.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Every positive mode commutes with the entire positive exponential polynomial on all states. -/
theorem annihilation_positiveExponential (B : LinearMap.BilinForm R H) (n : ℕ) (u h : H)
    (p : HeisenbergFockSpace R H) :
    (annihilation B n u).mapCoeffsToPolynomial (positiveExponential B h p) =
      positiveExponential B h (annihilation B n u p) := by
  let D := (annihilation B n u).mapCoeffsToPolynomial
  have hgen (v : ℕ →₀ H) : D (positiveExponential B h (ι R (ℕ →₀ H) v)) =
      positiveExponential B h (annihilation B n u (ι R (ℕ →₀ H) v)) := by
    induction v using Finsupp.induction_linear with
    | zero => simp [D]
    | add v w hv hw => simp only [map_add, hv, hw]
    | single j v =>
      simp only [D, positiveExponential_ι_single, map_sub, Derivation.leibniz,
        Derivation.mapCoeffsToPolynomial_C,
        annihilation_ι_single, Derivation.map_algebraMap, Derivation.leibniz_pow,
        Derivation.mapCoeffsToPolynomial_X, smul_zero]
      split_ifs <;> simp
  -- Use the local name D for the canonical polynomial coefficient derivation.
  change D (positiveExponential B h p) = _
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp [D]
  | ι v => exact hgen v
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul p q hp hq =>
    simp only [map_mul, Derivation.leibniz, map_add, hp, hq, smul_eq_mul]

/-- Every positive mode commutes with every coefficient of the full positive Laurent factor. -/
theorem annihilation_positiveExponentialLaurent (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) (p : HeisenbergFockSpace R H) :
    (positiveExponentialLaurent B h p).map (annihilation B n u).toLinearMap =
      positiveExponentialLaurent B h (annihilation B n u p) := by
  ext k
  -- Expose HahnSeries.map coefficients before rewriting the inverse-variable coefficient formula.
  change annihilation B n u ((positiveExponentialLaurent B h p).coeff k) = _
  rw [positiveExponentialLaurent_coeff, positiveExponentialLaurent_coeff]
  split_ifs with hk
  · have he := congrArg (fun f : Polynomial (HeisenbergFockSpace R H) ↦ f.coeff (-k).toNat)
      (annihilation_positiveExponential B n u h p)
    simpa only [Derivation.coeff_mapCoeffsToPolynomial] using he
  · exact map_zero _

variable [Algebra ℚ R]

private theorem annihilation_creationExponent (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) :
    (annihilation B n u).mapCoeffsPowerSeries (creationExponent h) =
      PowerSeries.monomial (n + 1) (algebraMap R (HeisenbergFockSpace R H) (B u h)) := by
  ext k
  rw [Derivation.coeff_mapCoeffsPowerSeries, coeff_creationExponent,
    PowerSeries.coeff_monomial]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    rw [(annihilation B n u).map_smul, annihilation_ι_single]
    by_cases hk : k = n
    · subst k
      simp only [↓reduceIte]
      have hc : algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n : R) + 1) = 1 := by
        rw [mul_comm]
        simpa only [one_div, Nat.cast_add, Nat.cast_one] using
          TauCeti.natCast_mul_algebraMap_inv (K := ℚ) (A := R) (m := n + 1) (by positivity)
      rw [Algebra.smul_def, ← map_mul, ← mul_assoc, hc, one_mul]
    · simp [hk]

/-- The complete creation exponential has the scalar correction for each strictly positive mode. -/
theorem annihilation_creationExponential (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) :
    (annihilation B n u).mapCoeffsPowerSeries (creationExponential h) =
      PowerSeries.monomial (n + 1) (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        creationExponential h := by
  rw [creationExponential, PowerSeries.mapCoeffsPowerSeries_subst_exp
    (annihilation B n u) (constantCoeff_creationExponent h), annihilation_creationExponent]

private theorem annihilation_creation_laurent (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) :
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)).map
        (annihilation B n u).toLinearMap =
      HahnSeries.single ((n + 1 : ℕ) : ℤ)
          (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) := by
  rw [Derivation.ofPowerSeries_mapCoeffsPowerSeries, annihilation_creationExponential, map_mul]
  congr 1
  have he : PowerSeries.monomial (n + 1)
        (algebraMap R (HeisenbergFockSpace R H) (B u h)) =
      PowerSeries.C (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        PowerSeries.X ^ (n + 1) := by
    rw [PowerSeries.X_pow_eq, ← PowerSeries.monomial_zero_eq_C_apply,
      PowerSeries.monomial_mul_monomial, zero_add, mul_one]
  rw [he, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- Every strictly positive mode has its scalar positive monomial on the full oscillator factor. -/
theorem oscillatorExponentialField_annihilation (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) (p : HeisenbergFockSpace R H) :
    (oscillatorExponentialField B h p).map (annihilation B n u).toLinearMap -
        oscillatorExponentialField B h (annihilation B n u p) =
      HahnSeries.single ((n + 1 : ℕ) : ℤ)
          (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        oscillatorExponentialField B h p := by
  simp only [oscillatorExponentialField_apply]
  rw [Derivation.map_mul_derivation, annihilation_creation_laurent,
    annihilation_positiveExponentialLaurent]
  ring

end TauCeti.HeisenbergFockSpace
