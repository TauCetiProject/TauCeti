/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.PSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shifted integer p-series

The sums `∑_{m ∈ ℤ} (m + w)^{−k}` of inverse powers over all integers. With `w = nτ + c` they are
the inner rows of the lattice sums `∑_n ∑_m (m + nτ + c)^{−k}` over `ℤ + ℤτ`, summed in
`TauCeti.Analysis.SpecialFunctions.JacobiTheta.LatticeSums`.

For `k < 2` the series diverges, and `∑'` is `0` by convention. So the duplication formula, stated
with `∑'`, holds for every `k`.

## Main results

* `TauCeti.summable_inv_intCast_add_pow`: for `k ≥ 2` the series converges absolutely.
* `TauCeti.tsum_inv_intCast_add_pow_eq_zero`: for `k < 2` its sum is `0` by convention.
* `TauCeti.two_pow_mul_tsum_inv_intCast_add_two_mul_pow`: the duplication formula.

The duplication argument is adapted from B. Braams, `lean-DLMF`, `DLMF/Theta/PowerSeries.lean`.
-/

public section

open Complex

namespace TauCeti

variable {k : ℕ}

/-- For `k ≥ 2` the series `∑_m (m + w)^{−k}` over `m ∈ ℤ` converges absolutely. -/
theorem summable_inv_intCast_add_pow (hk : 2 ≤ k) (w : ℂ) :
    Summable fun m : ℤ ↦ (((m : ℂ) + w) ^ k)⁻¹ :=
  (EisensteinSeries.linear_right_summable w 1 (k := k) (by exact_mod_cast hk)).congr
    fun m ↦ by simp [add_comm]

/-- For `k < 2` the series `∑_m (m + w)^{−k}` diverges, so its sum is `0` by convention. -/
theorem tsum_inv_intCast_add_pow_eq_zero (hk : k < 2) (w : ℂ) :
    ∑' m : ℤ, (((m : ℂ) + w) ^ k)⁻¹ = 0 := by
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  -- along `m = n + N` with `N > −Re w` no term vanishes
  obtain ⟨N, hN⟩ := exists_nat_gt (-w.re)
  have hinj : Function.Injective fun n : ℕ ↦ ((n + N : ℕ) : ℤ) := fun a b h ↦ by simpa using h
  refine not_summable_norm_zpow_neg_add_mul (v := 1) (w := w + N) hk (fun n h0 ↦ ?_)
    ((h.comp_injective hinj).norm.congr fun n ↦ ?_)
  · have hre := congrArg re h0
    simp only [add_re, natCast_re, one_mul, zero_re] at hre
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [Function.comp_apply, zpow_neg, zpow_natCast]
    push_cast
    ring_nf

/-- **Duplication formula**: `2^k ∑_m (m + 2w)^{−k} = ∑_m (m + w)^{−k} + ∑_m (m + w + ½)^{−k}`.
For `k < 2` the series diverge and both sides are `0` by convention. -/
theorem two_pow_mul_tsum_inv_intCast_add_two_mul_pow (k : ℕ) (w : ℂ) :
    2 ^ k * ∑' m : ℤ, (((m : ℂ) + 2 * w) ^ k)⁻¹ =
      ∑' m : ℤ, (((m : ℂ) + w) ^ k)⁻¹ + ∑' m : ℤ, (((m : ℂ) + (w + 1 / 2)) ^ k)⁻¹ := by
  rcases lt_or_ge k 2 with hk | hk
  · simp [tsum_inv_intCast_add_pow_eq_zero hk]
  have hscale (x : ℂ) : 2 ^ k * ((2 * x) ^ k)⁻¹ = (x ^ k)⁻¹ := by
    rw [mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  have hs := (summable_inv_intCast_add_pow hk (2 * w)).mul_left (2 ^ k)
  rw [← tsum_mul_left, hs.tsum_int_eq_sum_fin_tsum 2, Fin.sum_univ_two]
  congr 1 <;> refine tsum_congr fun m ↦ ?_ <;>
    refine Eq.trans ?_ (hscale _) <;> norm_num <;> ring_nf

end TauCeti
