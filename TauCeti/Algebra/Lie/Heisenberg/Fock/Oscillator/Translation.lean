/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.TranslationExponential
public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveLaurentTranslation
public import TauCeti.RingTheory.HahnSeries.Derivation
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.HasseDeriv

/-!
# Translation of the complete oscillator exponential factor

The ordered creation and annihilation factors act on every oscillator state. Their
translation comparison retains the zero creation correction in the full Laurent series.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

open _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

private theorem translation_creation_laurent (h : H) :
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)).map
        translation.toLinearMap =
      LaurentSeries.derivative (HeisenbergFockSpace R H)
          (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) -
        HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) *
          HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) := by
  rw [Derivation.ofPowerSeries_mapCoeffsPowerSeries, translation_creationExponential,
    map_sub, map_mul,
    HahnSeries.ofPowerSeries_C]
  exact congrArg (fun f ↦ f - HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) *
    HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h))
      (PowerSeries.coe_derivative (creationExponential h))

omit [Algebra ℚ R] in
private theorem translation_positive_laurent (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    (positiveExponentialLaurent B h p).map translation.toLinearMap -
        positiveExponentialLaurent B h (translation p) =
      LaurentSeries.derivative (HeisenbergFockSpace R H) (positiveExponentialLaurent B h p) := by
  ext n
  -- Expose HahnSeries.map coefficients before applying the Laurent derivative coefficient law.
  change translation ((positiveExponentialLaurent B h p).coeff n) -
    (positiveExponentialLaurent B h (translation p)).coeff n = _
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right]
  exact positiveExponentialLaurent_translation_coeff B h p n

/-- Translation of the full oscillator factor has exactly the zero creation correction. -/
theorem oscillatorExponentialField_translation (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    (oscillatorExponentialField B h p).map translation.toLinearMap -
        oscillatorExponentialField B h (translation p) =
      LaurentSeries.derivative (HeisenbergFockSpace R H) (oscillatorExponentialField B h p) -
        HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) * oscillatorExponentialField B h p := by
  have ht := translation_positive_laurent B h p
  simp only [oscillatorExponentialField_apply]
  rw [Derivation.map_mul_derivation, translation_creation_laurent, LaurentSeries.derivative_mul]
  linear_combination
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) * ht

/-- Zero creation multiplication commutes with the full factor up to its scalar inverse monomial. -/
theorem oscillatorExponentialField_zero_creation (B : LinearMap.BilinForm R H) (h v : H)
    (p : HeisenbergFockSpace R H) :
    HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 v)) * oscillatorExponentialField B h p -
        oscillatorExponentialField B h (ι R (ℕ →₀ H) (Finsupp.single 0 v) * p) =
      HahnSeries.single (-1) (algebraMap R (HeisenbergFockSpace R H) (B h v)) *
        oscillatorExponentialField B h p := by
  have hz : HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 v)) *
        positiveExponentialLaurent B h p -
      positiveExponentialLaurent B h (ι R (ℕ →₀ H) (Finsupp.single 0 v) * p) =
      HahnSeries.single (-1) (algebraMap R (HeisenbergFockSpace R H) (B h v)) *
        positiveExponentialLaurent B h p := by
    ext n
    simpa only [HahnSeries.C_apply, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
      sub_zero, sub_neg_eq_add, Algebra.smul_def] using
      positiveExponentialLaurent_zero_creation_coeff B h v p n
  simp only [oscillatorExponentialField_apply]
  linear_combination
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) * hz

/-- Every integer oscillator coefficient satisfies translation with the zero creation correction. -/
theorem oscillatorExponentialField_translation_coeff (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    translation ((oscillatorExponentialField B h p).coeff n) -
        (oscillatorExponentialField B h (translation p)).coeff n =
      (n + 1) • (oscillatorExponentialField B h p).coeff (n + 1) -
        ι R (ℕ →₀ H) (Finsupp.single 0 h) * (oscillatorExponentialField B h p).coeff n := by
  have hn := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff n)
    (oscillatorExponentialField_translation B h p)
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right] at hn
  exact hn

/-- Every integer oscillator coefficient satisfies the zero creation scalar boundary relation. -/
theorem oscillatorExponentialField_zero_creation_coeff (B : LinearMap.BilinForm R H)
    (h v : H) (p : HeisenbergFockSpace R H) (n : ℤ) :
    ι R (ℕ →₀ H) (Finsupp.single 0 v) * (oscillatorExponentialField B h p).coeff n -
        (oscillatorExponentialField B h (ι R (ℕ →₀ H) (Finsupp.single 0 v) * p)).coeff n =
      B h v • (oscillatorExponentialField B h p).coeff (n + 1) := by
  have hn := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff n)
    (oscillatorExponentialField_zero_creation B h v p)
  simpa only [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
    sub_zero, sub_neg_eq_add, Algebra.smul_def] using hn

/-- Every state gives a lower Laurent bound for the complete oscillator factor. -/
theorem oscillatorExponentialField_lower_bound (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    ∃ N : ℕ, ∀ n : ℤ, n < -(N : ℤ) → (oscillatorExponentialField B h p).coeff n = 0 := by
  obtain ⟨N, hN⟩ := positiveExponentialLaurent_finite_interval B h p
  refine ⟨N, fun n hn ↦ ?_⟩
  simp only [oscillatorExponentialField_apply, HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hi := (Finset.mem_antidiagonal.mp hij).2.2
  by_cases hneg : ij.1 < 0
  · have hc :
        (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)).coeff
          ij.1 = 0 := by
      exact (PowerSeries.coeff_coe (creationExponential h) ij.1).trans (ite_eq_left hneg)
    rw [hc, zero_mul]
  · have hj : ij.2 < -(N : ℤ) := by omega
    rw [hN ij.2 (Or.inl hj), mul_zero]

end TauCeti.HeisenbergFockSpace
