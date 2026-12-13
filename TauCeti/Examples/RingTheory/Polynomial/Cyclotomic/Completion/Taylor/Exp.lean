/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Exp

/-!
# The exponential-coordinate Taylor expansion: reference values

Let `ζ` be a root of `Φ_n`, `n ∈ S`, in a field of characteristic zero. In the exponential
coordinate `q = ζ exp (-t)`, the polynomial `q` has initial coefficients `ζ, -ζ, ζ / 2`, the
polynomial `q ^ 2` has `ζ ^ 2, -2 ζ ^ 2, 2 ζ ^ 2`, and `1 - q` has `1 - ζ, ζ, -ζ / 2`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

variable {K : Type*} [Field K] [CharZero K] {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (ζ : K)
  (hζ : aeval ζ (cyclotomic n ℤ) = 0)

/-- `q = ζ exp (-t)` begins `ζ - ζ t + ζ t ^ 2 / 2`. -/
example :
    PowerSeries.coeff 0 (expTaylorAt hn ζ hζ (fromPoly ℤ S X)) = ζ ∧
      PowerSeries.coeff 1 (expTaylorAt hn ζ hζ (fromPoly ℤ S X)) = -ζ ∧
      PowerSeries.coeff 2 (expTaylorAt hn ζ hζ (fromPoly ℤ S X)) = ζ / 2 := by
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv,
    -PowerSeries.coeff_zero_eq_constantCoeff]

/-- `q ^ 2 = ζ ^ 2 exp (-2 t)` begins `ζ ^ 2 - 2 ζ ^ 2 t + 2 ζ ^ 2 t ^ 2`. -/
example :
    PowerSeries.coeff 0 (expTaylorAt hn ζ hζ (fromPoly ℤ S (X ^ 2))) = ζ ^ 2 ∧
      PowerSeries.coeff 1 (expTaylorAt hn ζ hζ (fromPoly ℤ S (X ^ 2))) = -2 * ζ ^ 2 ∧
      PowerSeries.coeff 2 (expTaylorAt hn ζ hζ (fromPoly ℤ S (X ^ 2))) = 2 * ζ ^ 2 := by
  have h : (PowerSeries.C ζ * PowerSeries.rescale (-1) (PowerSeries.exp K)) ^ 2 =
      PowerSeries.C (ζ ^ 2) * PowerSeries.rescale (-2) (PowerSeries.exp K) := by
    rw [mul_pow, pow_two (PowerSeries.rescale (-1 : K) (PowerSeries.exp K)),
      PowerSeries.exp_mul_exp_eq_exp_add, ← map_pow]
    norm_num
  simp only [expTaylorAt_fromPoly, aeval_X_pow, h, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  norm_num [Nat.factorial, mul_comm]

/-- `1 - q = 1 - ζ exp (-t)` begins `1 - ζ + ζ t - ζ t ^ 2 / 2`. -/
example :
    PowerSeries.coeff 0 (expTaylorAt hn ζ hζ (fromPoly ℤ S (1 - X))) = 1 - ζ ∧
      PowerSeries.coeff 1 (expTaylorAt hn ζ hζ (fromPoly ℤ S (1 - X))) = ζ ∧
      PowerSeries.coeff 2 (expTaylorAt hn ζ hζ (fromPoly ℤ S (1 - X))) = -ζ / 2 := by
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one, div_eq_mul_inv,
    -PowerSeries.coeff_zero_eq_constantCoeff]

end TauCeti.Examples
