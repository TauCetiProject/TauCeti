/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NoncommRing

/-!
# Inverting the shifted derivative on polynomials

For a scalar `z` the operator `p ↦ p' + z p` on polynomials is inverted, up to the factor `z ^ m`
and a derivative of order `m`, by the finite sum `∑_{j < m} (-1)^j z^(m-1-j) (d/dX)^j`. For `m`
larger than the degree of `p` the derivative of order `m` vanishes, and the sum recovers `z ^ m p`
from `p' + z p`.

## Main results

* `Polynomial.sum_iterate_derivative_derivative_add_C_mul`: the telescoping identity.
-/

public section

namespace Polynomial

/-- The alternating sum `∑_{j < m} (-1)^j z^(m-1-j) (d/dX)^j` applied to `p' + z p` telescopes to
`z ^ m p - (-1) ^ m p⁽ᵐ⁾`. The last term vanishes for `m` larger than the degree of `p`. -/
theorem sum_iterate_derivative_derivative_add_C_mul {R : Type*} [Ring R] (p : R[X]) (z : R)
    (m : ℕ) :
    ∑ j ∈ Finset.range m,
        (-1) ^ j * (C (z ^ (m - 1 - j)) * derivative^[j] (derivative p + C z * p)) =
      C (z ^ m) * p - (-1) ^ m * derivative^[m] p := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
      (-1) ^ j * (C (z ^ (m - 1 - j)) * derivative^[j] (derivative p + C z * p)) =
        (-1) ^ j * (C (z ^ (m - j)) * derivative^[j] p) -
          (-1) ^ (j + 1) * (C (z ^ (m - (j + 1))) * derivative^[j + 1] p) := by
    have hj' : m - j = m - 1 - j + 1 := by grind
    rw [iterate_map_add, iterate_derivative_C_mul, ← Function.iterate_succ_apply, hj',
      Nat.sub_add_eq, Nat.sub_right_comm, pow_succ z, C_mul, pow_succ (-1 : R[X])]
    noncomm_ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  simp

end Polynomial
