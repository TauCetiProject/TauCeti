/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.WeightedExponentialField

/-!
# Explicit mixed-state bounds for weighted charged fields

The full oscillator state's Laurent lower bound is translated by its original charge exponent.
Taking a supremum over the actual finite charge support bounds every normalized mode of a
mixed state. The integer exponent `w μ` enters through `N μ − w μ`; the charge shift
and the arbitrary scalar weights `χ` do not affect this bound.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open scoped VertexOperator

variable {R H L : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]
  [AddCommMonoid L]

/-- An oscillator lower bound supplies every sufficiently high mode bound in its charge sector. -/
theorem weightedChargedExponentialField_chargeSector_eq_zero_of_bound
    (χ : L → L → R) (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam mu : L)
    (p : HeisenbergFockSpace R H) (N : ℕ)
    (hN : ∀ k : ℤ, k < -(N : ℤ) → (oscillatorExponentialField B h p).coeff k = 0)
    (n : ℤ) (hn : (N : ℤ) - w mu ≤ n) :
    ((weightedChargedExponentialField χ B h w lam)[[n]]) (chargeSector mu p) = 0 := by
  rw [ncoeff_weightedChargedExponentialField_chargeSector_oscillator,
    hN _ (by omega), map_zero, smul_zero]

open Classical in
/-- The supremum of the actual charge-support bounds kills all high modes on a mixed state. -/
theorem weightedChargedExponentialField_mixed_bound
    (χ : L → L → R) (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam : L)
    (x : ChargeCarrier R H L) (N : L → ℕ)
    (hN : ∀ mu ∈ (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).support,
      ∀ k : ℤ, k < -(N mu : ℤ) →
        (oscillatorExponentialField B h
          (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x mu)).coeff k = 0)
    (n : ℤ)
    (hn : (((TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).support.sup
      (fun mu ↦ ((N mu : ℤ) - w mu).toNat) : ℕ) : ℤ) ≤ n) :
    ((weightedChargedExponentialField χ B h w lam)[[n]]) x = 0 := by
  classical
  rw [map_eq_sum_chargeSector, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro mu hmu
  have hle := Finset.le_sup (f := fun mu ↦ ((N mu : ℤ) - w mu).toNat) hmu
  apply weightedChargedExponentialField_chargeSector_eq_zero_of_bound
    χ B h w lam mu _ (N mu) (hN mu hmu) n
  omega

open Classical in
/-- Every mixed state has sector oscillator bounds and their finite supremum bound. -/
theorem weightedChargedExponentialField_exists_mixed_bounds
    (χ : L → L → R) (B : LinearMap.BilinForm R H) (h : H) (w : L → ℤ) (lam : L)
    (x : ChargeCarrier R H L) :
    ∃ N : L → ℕ,
      (∀ mu k, k < -(N mu : ℤ) →
        (oscillatorExponentialField B h
          (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x mu)).coeff k = 0) ∧
      (∀ n : ℤ,
        (((TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).support.sup
          (fun mu ↦ ((N mu : ℤ) - w mu).toNat) : ℕ) : ℤ) ≤ n →
        ((weightedChargedExponentialField χ B h w lam)[[n]]) x = 0) := by
  classical
  choose N hN using fun mu ↦ oscillatorExponentialField_lower_bound B h
    (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x mu)
  exact ⟨N, hN, fun n hn ↦ weightedChargedExponentialField_mixed_bound
    χ B h w lam x N (fun mu _ ↦ hN mu) n hn⟩

end TauCeti.HeisenbergFockSpace
