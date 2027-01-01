/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta

/-!
# The Ihara zeta function of a cycle

For a cycle on `n ≥ 3` vertices, `SimpleGraph.iharaZeta_cycleGraph_mul_one_sub_X_pow_sq` gives
the Ihara zeta function as the reciprocal of `(1 - X ^ n) ^ 2` in `ℚ⟦X⟧`.

By `SimpleGraph.closedNonBacktrackingCount_cycleGraph`, there are `2n` closed non-backtracking
walks without tail at each positive multiple of `n` and none at other positive lengths.
Thus the coefficient of `X ^ (k * n)` in the logarithm of the zeta function is `2 / k` for
`k ≥ 1`, cancelling the corresponding coefficient in the logarithm of `(1 - X ^ n) ^ 2`.

## References

* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009,
  Example 1, p. 7, for the cycle zeta formula.
-/

public section

namespace SimpleGraph

open PowerSeries

/-- The Ihara zeta function of the cycle on `n ≥ 3` vertices is the reciprocal of
`(1 - X ^ n) ^ 2` in `ℚ⟦X⟧`. -/
theorem iharaZeta_cycleGraph_mul_one_sub_X_pow_sq {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).iharaZeta * (1 - X ^ n) ^ 2 = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hlog := logOf_one_sub_C_mul_X_pow (1 : ℚ) hn0
  simp only [map_one, one_mul, one_pow] at hlog
  have hX : constantCoeff (1 - X ^ n : ℚ⟦X⟧) = 1 := by simp [hn0]
  apply (logOf_inj (by simp [hX]) (by simp)).mp
  rw [logOf_mul (constantCoeff_iharaZeta _) (by simp [hX]), logOf_pow hX]
  rw [logOf_iharaZeta, hlog, logOf_one]
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [map_add, coeff_mk, closedNonBacktrackingCount_cycleGraph hn hm, map_nsmul, coeff_expand]
  split
  next h =>
    rw [coeff_mk, Nat.cast_div h (Nat.cast_ne_zero.mpr hn0)]
    simp [smul_eq_mul, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
  next => simp

end SimpleGraph
