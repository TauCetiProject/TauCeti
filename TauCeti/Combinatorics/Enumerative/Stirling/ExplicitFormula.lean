/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
import TauCeti.Algebra.Group.ForwardDiff.Basic

/-!
# The explicit formula for Stirling numbers of the second kind

The Stirling number of the second kind `S(n, k)` is an alternating sum of `n`-th powers:
`k! S(n, k) = ∑_{j ≤ k} (-1)^(k - j) C(k, j) jⁿ`, with `0⁰ = 1`. Where `k!` is invertible this
gives `S(n, k)` itself, as a sum of `k + 1` terms for every `n`; for fixed `k`, the column
`n ↦ S(n, k)` is a linear combination of the geometric sequences `n ↦ jⁿ` with `j ≤ k`.

The sum is the `k`-th forward difference of `t ↦ tⁿ` at `0` (`fwdDiff_iter_eq_sum_shift`), whose
value is `TauCeti.fwdDiff_iter_pow_apply_zero`.

## Main results

* `Nat.factorial_mul_stirlingSecond_eq_sum`: the formula for `k! S(n, k)`, over every ring.
* `Nat.cast_stirlingSecond_eq_sum_div_factorial`: the formula for `S(n, k)`, over a division ring
  in which `k!` is not zero.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  (1.94a), p. 74.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  (6.19), p. 265.

Both formulas were formalized earlier. B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>, Apache-2.0), commit 8341dcc, file
`COMB/Stirling/Basic.lean`, has the first over every ring by the same route
(`COMB.factorial_mul_stirlingSecond_eq_sum`) and the second in characteristic zero
(`COMB.stirlingSecond_eq_inv_factorial_mul_sum`). AxiomMath/EnumerativeCombinatorics (Colin Defant,
Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, file
`EnumerativeCombinatorics/Counting/SetPartition.lean`, has both over `ℚ`
(`factorial_mul_stirlingSecond_eq_sum`, by induction on `n`, and `stirlingSecond_eq_sum`).
-/

public section

open Finset
open scoped Nat

namespace Nat

/-- **The explicit formula for Stirling numbers of the second kind**, without denominators: over
every ring, `k! S(n, k) = ∑_{j ≤ k} (-1)^(k - j) C(k, j) jⁿ`, with `0⁰ = 1`. -/
theorem factorial_mul_stirlingSecond_eq_sum {R : Type*} [Ring R] (n k : ℕ) :
    (k ! : R) * stirlingSecond n k =
      ∑ j ∈ range (k + 1), (-1) ^ (k - j) * (k.choose j : R) * (j : R) ^ n := by
  rw [← TauCeti.fwdDiff_iter_pow_apply_zero, fwdDiff_iter_eq_sum_shift]
  simp

/-- **The explicit formula for Stirling numbers of the second kind**:
`S(n, k) = (∑_{j ≤ k} (-1)^(k - j) C(k, j) jⁿ) / k!`, with `0⁰ = 1`, in a division ring in which
`k!` is not zero. In characteristic zero, `hk` is `Nat.cast_ne_zero.2 k.factorial_ne_zero`. -/
theorem cast_stirlingSecond_eq_sum_div_factorial {K : Type*} [DivisionRing K] (n : ℕ) {k : ℕ}
    (hk : (k ! : K) ≠ 0) :
    (stirlingSecond n k : K) =
      (∑ j ∈ range (k + 1), (-1) ^ (k - j) * (k.choose j : K) * (j : K) ^ n) / k ! := by
  rw [← factorial_mul_stirlingSecond_eq_sum, eq_div_iff hk, Nat.cast_comm]

end Nat
