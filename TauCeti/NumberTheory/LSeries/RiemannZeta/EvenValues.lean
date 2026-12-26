/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The Riemann zeta function at positive even integers

Mathlib's `riemannZeta_two_mul_nat` gives `ζ(2m)` through the Bernoulli number `B_(2m)`. This
file records it in the normalization of Eisenstein series: for even `k ≥ 2`,
`(-1)^k (k-1)! (2πi)^(-k) · 2 ζ(k) = -B_k / k`, the value `ζ(1 - k)`. This is the factor that
turns the lattice sum `∑'_{m,n} (m τ + n)^(-k)` into an Eisenstein series with constant term
`ζ(1 - k)`.

## Main results

* `TauCeti.neg_one_pow_mul_factorial_div_mul_riemannZeta`:
  `(-1)^k (k-1)! (2πi)^(-k) · 2 ζ(k) = -B_k / k` for even `k ≠ 0`.
* `TauCeti.riemannZeta_neg_one` gives `ζ(1 - k) = -1 / 12` for `k = 2`.

## References

* The computation follows the private `eisensteinSeries_coeff_identity` in Mathlib's
  `Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean`.
-/

public section

open Complex Real

open scoped Nat

namespace TauCeti

/-- For even `k ≠ 0`, `(-1)^k (k-1)! (2πi)^(-k) · 2 ζ(k) = -B_k / k`, that is, `ζ(1 - k)`. The
computation follows the private `eisensteinSeries_coeff_identity` in Mathlib's
`Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean`. -/
theorem neg_one_pow_mul_factorial_div_mul_riemannZeta {k : ℕ} (hk2 : Even k) (hk0 : k ≠ 0) :
    (-1) ^ k * (k - 1)! / (2 * π * I) ^ k * (2 * riemannZeta k) = -(bernoulli k / k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by grind⟩
  rw [Nat.cast_mul 2 (m + 1), Nat.cast_two, riemannZeta_two_mul_nat (by omega),
    show (2 * (m + 1))! = 2 * (m + 1) * (2 * m + 1)! by grind [Nat.factorial_succ],
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, mul_pow, mul_pow, pow_mul I, I_sq]
  norm_cast
  simp [field]
  grind

/-- The value of the Riemann zeta function at `-1`. -/
theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  norm_num [bernoulli_two] at h
  rw [h]
  norm_num

end TauCeti
