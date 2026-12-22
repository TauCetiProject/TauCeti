/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import TauCeti.Algebra.Algebra.SkewCommute

/-!
# Moving an element past a quantum divided power, with an additional term

Let `u x = a x u + y` in an algebra over a field, where `y x = b x y`. This file computes
`u x^(n + 1)` for the quantum divided powers `x^(n) = xⁿ / [n]_q!`. For `y = 0` the formula is
`TauCeti.mul_quantumDividedPower_of_mul_eq_smul_mul`.

## Main results

* `TauCeti.mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add`: the formula for `u x^(n + 1)`.
-/

public section

open Finset

namespace TauCeti

/-- Commuting an element past a quantum divided power under `u x = a • (x u) + y` and
`y x = b • (x y)`: the extra term is `(∑ k ≤ n, a ^ k * b ^ (n - k)) / [n + 1]_q • (x^(n) y)`. -/
theorem mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add {K A : Type*} [Field K] [Semiring A]
    [Algebra K A] (q : K) {a b : K} {u x y : A}
    (h : u * x = a • (x * u) + y) (hy : y * x = b • (x * y)) (n : ℕ) :
    u * quantumDividedPower q x (n + 1) = a ^ (n + 1) • (quantumDividedPower q x (n + 1) * u) +
      ((∑ k ∈ range (n + 1), a ^ k * b ^ (n - k)) / quantumInteger q (n + 1)) •
        (quantumDividedPower q x n * y) := by
  rw [quantumDividedPower_def, quantumDividedPower_def, mul_smul_comm,
    mul_pow_succ_of_mul_eq_smul_mul_add h hy, smul_mul_assoc, smul_mul_assoc, smul_add,
    smul_comm, smul_smul, smul_smul, smul_smul, quantumFactorial_succ, mul_inv, div_eq_mul_inv]
  congr 2
  ring

end TauCeti
