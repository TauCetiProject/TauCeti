/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Iterated derivatives of Jacobi's theta functions

For `0 < τ.im`, the Fourier series of the four theta functions `θ₁(z|τ), …, θ₄(z|τ)` may be
differentiated termwise in `z` any number of times. The `k`-th derivative of the bilateral series
`θ₃(z|τ) = ∑_{n∈ℤ} q^{n²} e^{2inz}` is `∑_{n∈ℤ} (2in)^k q^{n²} e^{2inz}`, and similarly for the
other three; for the series over `ℕ`, the `k`-th derivative of `cos(mz)` is `m^k cos(mz + kπ/2)`
and that of `sin(mz)` is `m^k sin(mz + kπ/2)`, so for instance
`θ₁^{(k)}(z|τ) = 2 ∑_{n≥0} (-1)ⁿ q^{(n+½)²} (2n + 1)^k sin((2n + 1)z + kπ/2)`.
Here `q^α = e^{iαπτ}`, as in `TauCeti.jacobiThetaOne`.

Since `θ₁` is odd and `θ₂`, `θ₃`, `θ₄` are even in `z`, the derivatives of `θ₁` of even order and
those of `θ₂`, `θ₃`, `θ₄` of odd order vanish at `z = 0`, for every `τ`.

All four are exponential series whose coefficients decay faster than every geometric sequence
(`TauCeti.superGeometricDecay_jacobiTheta₂_term`), the setting of
`TauCeti.SuperGeometricDecay.hasSum_iteratedDeriv`.

## Main results

* `TauCeti.hasSum_int_iteratedDeriv_jacobiThetaOne`, …,
  `TauCeti.hasSum_int_iteratedDeriv_jacobiThetaFour`: the termwise differentiated bilateral series.
* `TauCeti.hasSum_iteratedDeriv_jacobiThetaOne`, …,
  `TauCeti.hasSum_iteratedDeriv_jacobiThetaFour`: the termwise differentiated series over `ℕ` (for
  `θ₃`, `θ₄` of positive order, where the constant term `1` has disappeared).
* `TauCeti.iteratedDeriv_two_mul_jacobiThetaOne_zero`,
  `TauCeti.iteratedDeriv_two_mul_add_one_jacobiThetaTwo_zero`, …: `θ₁^{(2n)}(0|τ) = 0` and
  `θⱼ^{(2n+1)}(0|τ) = 0` for `j = 2, 3, 4`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.11.
* NIST *Digital Library of Mathematical Functions*, §20.2.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {τ : ℂ}

/-! ### The coefficients of the bilateral series -/

/-- The coefficients `(-1)ⁿ q^{(n+½)²}` of `iθ₁` decay super-geometrically. -/
private lemma superGeometricDecay_jacobiThetaOne_coeff (hτ : 0 < τ.im) :
    SuperGeometricDecay fun n : ℤ ↦ (-1) ^ n * cexp (π * I * τ * (n + 1 / 2) ^ 2) := by
  convert (superGeometricDecay_jacobiTheta₂_term (1 / 2 + τ / 2) hτ).const_mul
    (cexp (π * I * τ / 4)) using 2 with n
  rw [jacobiTheta₂_term, ← exp_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The coefficients `q^{(n+½)²}` of `θ₂` decay super-geometrically. -/
private lemma superGeometricDecay_jacobiThetaTwo_coeff (hτ : 0 < τ.im) :
    SuperGeometricDecay fun n : ℤ ↦ cexp (π * I * τ * (n + 1 / 2) ^ 2) := by
  convert (superGeometricDecay_jacobiTheta₂_term (τ / 2) hτ).const_mul
    (cexp (π * I * τ / 4)) using 2 with n
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The coefficients `q^{n²}` of `θ₃` decay super-geometrically. -/
private lemma superGeometricDecay_jacobiThetaThree_coeff (hτ : 0 < τ.im) :
    SuperGeometricDecay fun n : ℤ ↦ cexp (π * I * τ * n ^ 2) := by
  convert superGeometricDecay_jacobiTheta₂_term 0 hτ using 2 with n
  rw [jacobiTheta₂_term]
  congr 1
  ring

/-- The coefficients `(-1)ⁿ q^{n²}` of `θ₄` decay super-geometrically. -/
private lemma superGeometricDecay_jacobiThetaFour_coeff (hτ : 0 < τ.im) :
    SuperGeometricDecay fun n : ℤ ↦ (-1) ^ n * cexp (π * I * τ * n ^ 2) := by
  convert superGeometricDecay_jacobiTheta₂_term (1 / 2) hτ using 2 with n
  rw [jacobiTheta₂_term, ← exp_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add]
  congr 1
  ring

/-! ### The termwise differentiated bilateral series -/

/-- The bilateral series of `θ₁`, differentiated `k` times termwise:
`i θ₁^{(k)}(z|τ) = ∑_{n∈ℤ} ((2n + 1)i)^k (-1)ⁿ q^{(n+½)²} e^{(2n+1)iz}`. -/
theorem hasSum_int_iteratedDeriv_jacobiThetaOne (k : ℕ) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ ((2 * n + 1) * I) ^ k *
      ((-1) ^ n * cexp (π * I * τ * (n + 1 / 2) ^ 2) * cexp ((2 * n + 1) * I * z)))
      (I * iteratedDeriv k (jacobiThetaOne · τ) z) := by
  rw [← iteratedDeriv_const_mul_field]
  refine ((superGeometricDecay_jacobiThetaOne_coeff hτ).hasSum_iteratedDeriv (α := I)
    (β := 2 * I) (fun w ↦ (hasSum_int_jacobiThetaOne w hτ).congr_fun fun n ↦ ?_) k z).congr_fun
    fun n ↦ ?_ <;> ring_nf

/-- The bilateral series of `θ₂`, differentiated `k` times termwise:
`θ₂^{(k)}(z|τ) = ∑_{n∈ℤ} ((2n + 1)i)^k q^{(n+½)²} e^{(2n+1)iz}`. -/
theorem hasSum_int_iteratedDeriv_jacobiThetaTwo (k : ℕ) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ ((2 * n + 1) * I) ^ k *
      (cexp (π * I * τ * (n + 1 / 2) ^ 2) * cexp ((2 * n + 1) * I * z)))
      (iteratedDeriv k (jacobiThetaTwo · τ) z) := by
  refine ((superGeometricDecay_jacobiThetaTwo_coeff hτ).hasSum_iteratedDeriv (α := I)
    (β := 2 * I) (fun w ↦ (hasSum_int_jacobiThetaTwo w hτ).congr_fun fun n ↦ ?_) k z).congr_fun
    fun n ↦ ?_ <;> ring_nf

/-- The bilateral series of `θ₃`, differentiated `k` times termwise:
`θ₃^{(k)}(z|τ) = ∑_{n∈ℤ} (2ni)^k q^{n²} e^{2inz}`. -/
theorem hasSum_int_iteratedDeriv_jacobiThetaThree (k : ℕ) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (2 * n * I) ^ k * (cexp (π * I * τ * n ^ 2) * cexp (2 * n * I * z)))
      (iteratedDeriv k (jacobiThetaThree · τ) z) := by
  refine ((superGeometricDecay_jacobiThetaThree_coeff hτ).hasSum_iteratedDeriv (α := 0)
    (β := 2 * I) (fun w ↦ (hasSum_int_jacobiThetaThree w hτ).congr_fun fun n ↦ ?_) k z).congr_fun
    fun n ↦ ?_ <;> ring_nf

/-- The bilateral series of `θ₄`, differentiated `k` times termwise:
`θ₄^{(k)}(z|τ) = ∑_{n∈ℤ} (2ni)^k (-1)ⁿ q^{n²} e^{2inz}`. -/
theorem hasSum_int_iteratedDeriv_jacobiThetaFour (k : ℕ) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (2 * n * I) ^ k *
      ((-1) ^ n * cexp (π * I * τ * n ^ 2) * cexp (2 * n * I * z)))
      (iteratedDeriv k (jacobiThetaFour · τ) z) := by
  refine ((superGeometricDecay_jacobiThetaFour_coeff hτ).hasSum_iteratedDeriv (α := 0)
    (β := 2 * I) (fun w ↦ (hasSum_int_jacobiThetaFour w hτ).congr_fun fun n ↦ ?_) k z).congr_fun
    fun n ↦ ?_ <;> ring_nf

/-! ### The termwise differentiated series over `ℕ` -/

/-- `iᵏ e^{ix} + (-i)ᵏ e^{-ix} = 2 cos(x + kπ/2)`: the `k`-th derivative of `cos` at `x`, up to
the factor `2`, paired from its two exponentials. -/
private lemma I_pow_mul_cexp_add_neg_I_pow_mul_cexp (x : ℂ) (k : ℕ) :
    I ^ k * cexp (x * I) + (-I) ^ k * cexp (-x * I) = 2 * Complex.cos (x + k * π / 2) := by
  have h : I ^ k = cexp (k * π / 2 * I) := by
    rw [← congrArg (· ^ k) exp_pi_div_two_mul_I, ← Complex.exp_natCast_mul]
    ring_nf
  rw [← inv_I, inv_pow, h, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, two_cos]
  ring_nf

/-- `iᵏ e^{ix} - (-i)ᵏ e^{-ix} = 2i sin(x + kπ/2)`: the `k`-th derivative of `sin` at `x`, up to
the factor `2i`, paired from its two exponentials. -/
private lemma I_pow_mul_cexp_sub_neg_I_pow_mul_cexp (x : ℂ) (k : ℕ) :
    I ^ k * cexp (x * I) - (-I) ^ k * cexp (-x * I) = 2 * I * Complex.sin (x + k * π / 2) := by
  have h : I ^ k = cexp (k * π / 2 * I) := by
    rw [← congrArg (· ^ k) exp_pi_div_two_mul_I, ← Complex.exp_natCast_mul]
    ring_nf
  have h₂ := two_sin (x + k * π / 2)
  rw [← inv_I, inv_pow, h, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf at h₂ ⊢
  linear_combination (-I) * h₂ + (cexp (x * I + k * π * I * (1 / 2)) -
    cexp (-(x * I) + k * π * I * (-1 / 2))) * I_sq

/-- The bilateral terms of `θ₁`, `θ₂` of index `n` and `-(n+1)` pair to
`(2n + 1)^k q^{(n+½)²} (±i)^k e^{±(2n+1)iz}`. -/
private lemma odd_index_eq (n k : ℕ) (z τ : ℂ) :
    ((2 * (n : ℂ) + 1) * I) ^ k = (2 * n + 1) ^ k * I ^ k ∧
    ((2 * ((-((n : ℤ) + 1) : ℤ) : ℂ) + 1) * I) ^ k = (2 * n + 1) ^ k * (-I) ^ k ∧
    cexp ((2 * (n : ℂ) + 1) * I * z) = cexp ((2 * n + 1) * z * I) ∧
    cexp ((2 * ((-((n : ℤ) + 1) : ℤ) : ℂ) + 1) * I * z) = cexp (-((2 * n + 1) * z) * I) ∧
    cexp (π * I * τ * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2) =
      cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) := by
  refine ⟨mul_pow _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [← mul_pow]
    congr 1
    push_cast
    ring
  all_goals congr 1; push_cast; ring

/-- The Fourier series of `θ₁` over `ℕ`, differentiated `k` times termwise:
`θ₁^{(k)}(z|τ) = 2 ∑_{n≥0} (-1)ⁿ q^{(n+½)²} (2n + 1)^k sin((2n + 1)z + kπ/2)`. -/
theorem hasSum_iteratedDeriv_jacobiThetaOne (k : ℕ) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ n * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
      (2 * n + 1) ^ k * Complex.sin ((2 * n + 1) * z + k * π / 2))
      (iteratedDeriv k (jacobiThetaOne · τ) z) := by
  have h := ((hasSum_int_iteratedDeriv_jacobiThetaOne k z hτ).nat_add_neg_add_one).mul_left (-I)
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at h
  refine h.congr_fun fun n ↦ ?_
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := odd_index_eq n k z τ
  rw [Int.cast_natCast, e₁, e₂, e₃, e₄, e₅, ← inv_zpow', inv_neg_one,
    zpow_add_one₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast]
  linear_combination (I * (-1) ^ n * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * (2 * n + 1) ^ k) *
      I_pow_mul_cexp_sub_neg_I_pow_mul_cexp ((2 * n + 1) * z) k +
    (2 * (-1) ^ n * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * (2 * n + 1) ^ k *
      Complex.sin ((2 * n + 1) * z + k * π / 2)) * I_sq

/-- The Fourier series of `θ₂` over `ℕ`, differentiated `k` times termwise:
`θ₂^{(k)}(z|τ) = 2 ∑_{n≥0} q^{(n+½)²} (2n + 1)^k cos((2n + 1)z + kπ/2)`. -/
theorem hasSum_iteratedDeriv_jacobiThetaTwo (k : ℕ) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * (2 * n + 1) ^ k *
      Complex.cos ((2 * n + 1) * z + k * π / 2)) (iteratedDeriv k (jacobiThetaTwo · τ) z) := by
  refine (hasSum_int_iteratedDeriv_jacobiThetaTwo k z hτ).nat_add_neg_add_one.congr_fun
    fun n ↦ ?_
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := odd_index_eq n k z τ
  rw [Int.cast_natCast, e₁, e₂, e₃, e₄, e₅]
  linear_combination (-(cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * (2 * n + 1) ^ k)) *
    I_pow_mul_cexp_add_neg_I_pow_mul_cexp ((2 * n + 1) * z) k

/-- The bilateral terms of `θ₃`, `θ₄` of index `n+1` and `-(n+1)` pair to
`(2(n + 1))^k q^{(n+1)²} (±i)^k e^{±2(n+1)iz}`. -/
private lemma even_index_eq (n k : ℕ) (z τ : ℂ) :
    (2 * (((n + 1 : ℕ) : ℤ) : ℂ) * I) ^ k = (2 * ((n : ℂ) + 1)) ^ k * I ^ k ∧
    (2 * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * I) ^ k = (2 * ((n : ℂ) + 1)) ^ k * (-I) ^ k ∧
    cexp (2 * (((n + 1 : ℕ) : ℤ) : ℂ) * I * z) = cexp (2 * ((n : ℂ) + 1) * z * I) ∧
    cexp (2 * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * I * z) = cexp (-(2 * ((n : ℂ) + 1) * z) * I) ∧
    cexp (π * I * τ * (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2) = cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) ∧
    cexp (π * I * τ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) ^ 2) =
      cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  any_goals rw [← mul_pow]
  all_goals congr 1; push_cast; ring

/-- The Fourier series of `θ₃` over `ℕ`, differentiated `k ≠ 0` times termwise:
`θ₃^{(k)}(z|τ) = 2 ∑_{n≥1} q^{n²} (2n)^k cos(2nz + kπ/2)`. -/
theorem hasSum_iteratedDeriv_jacobiThetaThree {k : ℕ} (hk : k ≠ 0) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) * (2 * ((n : ℂ) + 1)) ^ k *
      Complex.cos (2 * ((n : ℂ) + 1) * z + k * π / 2))
      (iteratedDeriv k (jacobiThetaThree · τ) z) := by
  have h := (hasSum_int_iteratedDeriv_jacobiThetaThree k z hτ).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext n
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := even_index_eq n k z τ
    rw [e₁, e₂, e₃, e₄, e₅, e₆]
    linear_combination (-(cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) * (2 * ((n : ℂ) + 1)) ^ k)) *
      I_pow_mul_cexp_add_neg_I_pow_mul_cexp (2 * ((n : ℂ) + 1) * z) k
  · simp [hk]

/-- The Fourier series of `θ₄` over `ℕ`, differentiated `k ≠ 0` times termwise:
`θ₄^{(k)}(z|τ) = 2 ∑_{n≥1} (-1)ⁿ q^{n²} (2n)^k cos(2nz + kπ/2)`. -/
theorem hasSum_iteratedDeriv_jacobiThetaFour {k : ℕ} (hk : k ≠ 0) (z : ℂ) (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ (n + 1) * cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) *
      (2 * ((n : ℂ) + 1)) ^ k * Complex.cos (2 * ((n : ℂ) + 1) * z + k * π / 2))
      (iteratedDeriv k (jacobiThetaFour · τ) z) := by
  have h := (hasSum_int_iteratedDeriv_jacobiThetaFour k z hτ).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext n
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := even_index_eq n k z τ
    rw [e₁, e₂, e₃, e₄, e₅, e₆, ← inv_zpow', inv_neg_one, zpow_natCast]
    linear_combination (-((-1) ^ (n + 1) * cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) *
      (2 * ((n : ℂ) + 1)) ^ k)) *
      I_pow_mul_cexp_add_neg_I_pow_mul_cexp (2 * ((n : ℂ) + 1) * z) k
  · simp [hk]

/-! ### Parity at `z = 0` -/

/-- The derivatives of even order of `θ₁` vanish at `z = 0`: `θ₁^{(2n)}(0|τ) = 0`. -/
theorem iteratedDeriv_two_mul_jacobiThetaOne_zero (n : ℕ) (τ : ℂ) :
    iteratedDeriv (2 * n) (jacobiThetaOne · τ) 0 = 0 :=
  iteratedDeriv_eq_zero_of_eventually_odd (.of_forall fun z ↦ jacobiThetaOne_neg z τ)
    (even_two_mul n)

/-- The derivatives of odd order of `θ₂` vanish at `z = 0`: `θ₂^{(2n+1)}(0|τ) = 0`. -/
theorem iteratedDeriv_two_mul_add_one_jacobiThetaTwo_zero (n : ℕ) (τ : ℂ) :
    iteratedDeriv (2 * n + 1) (jacobiThetaTwo · τ) 0 = 0 :=
  iteratedDeriv_eq_zero_of_eventually_even (.of_forall fun z ↦ jacobiThetaTwo_neg z τ)
    (odd_two_mul_add_one n)

/-- The derivatives of odd order of `θ₃` vanish at `z = 0`: `θ₃^{(2n+1)}(0|τ) = 0`. -/
theorem iteratedDeriv_two_mul_add_one_jacobiThetaThree_zero (n : ℕ) (τ : ℂ) :
    iteratedDeriv (2 * n + 1) (jacobiThetaThree · τ) 0 = 0 :=
  iteratedDeriv_eq_zero_of_eventually_even (.of_forall fun z ↦ jacobiThetaThree_neg z τ)
    (odd_two_mul_add_one n)

/-- The derivatives of odd order of `θ₄` vanish at `z = 0`: `θ₄^{(2n+1)}(0|τ) = 0`. -/
theorem iteratedDeriv_two_mul_add_one_jacobiThetaFour_zero (n : ℕ) (τ : ℂ) :
    iteratedDeriv (2 * n + 1) (jacobiThetaFour · τ) 0 = 0 :=
  iteratedDeriv_eq_zero_of_eventually_even (.of_forall fun z ↦ jacobiThetaFour_neg z τ)
    (odd_two_mul_add_one n)

end TauCeti
