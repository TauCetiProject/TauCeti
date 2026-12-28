/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The divisor sum `Φ(n) = ∑_{d ∣ n} φ(d) / d`

For `n ≥ 1`, `Nat.divisorPhi n` is the rational number `∑_{d ∣ n} φ(d) / d`, the sum running over
the positive divisors of `n`; with Mathlib's convention that `0` has no divisors, `Φ(0) = 0`.

In a cyclic group of order `n` there are `φ(d)` elements of order `d` for each `d ∣ n`, so `Φ(n)`
is the sum of the inverse orders of the elements of a cyclic group of order `n`
(`IsCyclic.sum_inv_orderOf`). This is how `Φ` enters the count of the orbits of a rotation on the
nonzero points of a Markoff surface over a finite field: a conic slice on which the rotation acts
through an element of order `d` splits into orbits of size `d`.

## Main definitions

* `Nat.divisorPhi n`: the rational number `∑_{d ∣ n} φ(d) / d`.

## Main results

* `Nat.divisorPhi_zero`, `Nat.divisorPhi_one`: `Φ(0) = 0` and `Φ(1) = 1`.
* `Nat.divisorPhi_prime`: `Φ(ℓ) = 2 - 1 / ℓ` for a prime `ℓ`.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, Definition 5.3.4.
-/

public section

namespace Nat

/-- The divisor sum `Φ(n) = ∑_{d ∣ n} φ(d) / d`, as a rational number. It is `0` at `n = 0`,
which has no positive divisors in Mathlib's convention. -/
def divisorPhi (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (φ d : ℚ) / d

/-- `Φ(n)` is the sum of `φ(d) / d` over the positive divisors `d` of `n`. -/
theorem divisorPhi_def (n : ℕ) : divisorPhi n = ∑ d ∈ n.divisors, (φ d : ℚ) / d := (rfl)

/-- `Φ(0) = 0`: the empty divisor sum. -/
@[simp]
theorem divisorPhi_zero : divisorPhi 0 = 0 := by
  simp [divisorPhi_def]

/-- `Φ(1) = 1`. -/
@[simp]
theorem divisorPhi_one : divisorPhi 1 = 1 := by
  simp [divisorPhi_def]

/-- For a prime `ℓ`, `Φ(ℓ) = 1 + (ℓ - 1) / ℓ = 2 - 1 / ℓ`. -/
theorem divisorPhi_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : divisorPhi ℓ = 2 - 1 / ℓ := by
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  rw [divisorPhi_def, hℓ.divisors, Finset.sum_pair (Ne.symm hℓ.one_lt.ne'), totient_one,
    totient_prime hℓ, cast_sub hℓ.one_le]
  push_cast
  field_simp
  ring

end Nat
