/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Order.DifferentialPoset.RankLevel

import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.BigOperators.HermiteRecurrence

/-!
# Counting saturated chains in a differential poset

Let `P` be an `r`-differential poset and, for `t` of rank `n`, let `e(t)` be the number of
saturated chains from the least element to `t`. This file proves Stanley's two identities

* `∑ e(t)² = rⁿ n!`,
* `∑ e(t) = ∑_{j ≤ n / 2} C(n, 2j) (2j - 1)‼ rⁿ⁻ʲ`,

where the sums on the left are over the elements of rank `n`. In Young's lattice, where `r = 1` and
`e(μ)` is the number `f^μ` of standard Young tableaux of shape `μ`, they say that `∑ (f^μ)² = n!`
and that `∑ f^μ` is the number of involutions of `n` letters.

Let `U` and `D` be the up and down operators. As a function on `P`, the chain count of rank `n + 1`
is `U` applied to that of rank `n`, and the commutation relation `D U = U D + r` shows that `D` maps
it to `r (n + 1)` times the chain count of rank `n`. Both identities follow by induction on `n`,
since `U` and `D` are adjoint.

## Main results

* `TauCeti.IsDifferential.downOp_botChainCount_succ`: the sum of `e` over the upper covers of an
  element `t` of rank `n` is `r (n + 1) e(t)`.
* `TauCeti.IsDifferential.finsum_botChainCount_sq`: the sum of the squares of the chain counts.
* `TauCeti.IsDifferential.finsum_botChainCount`: the sum of the chain counts.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 3.21, Theorems 3.21.8 and
  3.21.10.
* R. P. Stanley, *Differential posets*, J. Amer. Math. Soc. 1 (1988), 919–961.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

namespace IsDifferential

variable {P : Type*} [PartialOrder P] [OrderBot P] {r : ℕ}

/-- The down operator lowers the chain counts: in an `r`-differential poset, the sum over the upper
covers `u` of `t` of the numbers of saturated chains of length `n + 1` from `⊥` to `u` is
`r (n + 1)` times the number of saturated chains of length `n` from `⊥` to `t`. -/
theorem downOp_botChainCount_succ (hP : IsDifferential P r) (n : ℕ) :
    downOp (botChainCount (n + 1) : P → ℕ) = (r * (n + 1)) • botChainCount n := by
  classical
  induction n with
  | zero => simp [botChainCount_succ hP.finite_lowerCovers, botChainCount_zero, hP.downOp_upOp]
  | succ n ih =>
    calc downOp (botChainCount (n + 1 + 1) : P → ℕ)
        = upOp (downOp (botChainCount (n + 1))) + r • botChainCount (n + 1) := by
          rw [botChainCount_succ hP.finite_lowerCovers (n + 1), hP.downOp_upOp]
      _ = (r * (n + 1)) • upOp (botChainCount n) + r • botChainCount (n + 1) := by
          rw [ih, upOp_smul hP.finite_lowerCovers]
      _ = (r * (n + 1) + r) • botChainCount (n + 1) := by
          rw [← botChainCount_succ hP.finite_lowerCovers n, add_smul]
      _ = (r * (n + 1 + 1)) • botChainCount (n + 1) := by rw [mul_add_one r (n + 1)]

/-- **The sum of the squares of the chain counts** (Stanley): in an `r`-differential poset, the sum
over the elements `t` of rank `n` of the square of the number of saturated chains from `⊥` to `t`
is `rⁿ n!`. -/
theorem finsum_botChainCount_sq (hP : IsDifferential P r) (n : ℕ) :
    ∑ᶠ t : P, botChainCount n t ^ 2 = r ^ n * n ! := by
  classical
  induction n with
  | zero =>
    rw [finsum_eq_single _ ⊥ fun t ht ↦ by simp [botChainCount_eq_zero, ht]]
    simp
  | succ n ih =>
    calc ∑ᶠ t : P, botChainCount (n + 1) t ^ 2
        = ∑ᶠ t : P, upOp (botChainCount n) t • botChainCount (n + 1) t := by
          simp_rw [botChainCount_succ hP.finite_lowerCovers, smul_eq_mul, sq]
      _ = ∑ᶠ t : P, botChainCount n t • downOp (botChainCount (n + 1)) t :=
          finsum_upOp_smul (hP.hasFiniteSupport_botChainCount n)
            (fun s _ ↦ hP.finite_upperCovers s) _
      _ = ∑ᶠ t : P, r * (n + 1) * botChainCount n t ^ 2 := by
          refine finsum_congr fun t ↦ ?_
          rw [hP.downOp_botChainCount_succ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sq,
            mul_left_comm]
      _ = r ^ (n + 1) * (n + 1)! := by
          rw [← mul_finsum, ih, Nat.factorial_succ]
          ring

/-- **The number of saturated chains to rank `n`** (Stanley): in an `r`-differential poset, the sum
over the elements `t` of rank `n` of the number of saturated chains from `⊥` to `t` is
`∑_{j ≤ n / 2} C(n, 2j) (2j - 1)‼ rⁿ⁻ʲ`. For `r = 1` this is the number of involutions of `n`
letters. -/
theorem finsum_botChainCount (hP : IsDifferential P r) (n : ℕ) :
    ∑ᶠ t : P, botChainCount n t =
      ∑ j ∈ range (n / 2 + 1), n.choose (2 * j) * (2 * j - 1)‼ * r ^ (n - j) := by
  classical
  have h0 : ∑ᶠ t : P, botChainCount 0 t = 1 := by
    rw [finsum_eq_single _ ⊥ fun t ht ↦ by simp [botChainCount_eq_zero, ht], botChainCount_zero_bot]
  -- every element has `r` more upper covers than lower covers
  have hone (t : P) : downOp (1 : P → ℕ) t = upOp (1 : P → ℕ) t + r := by
    simp only [downOp_apply, upOp_apply, Pi.one_apply, finsum_one, hP.ncard_upperCovers]
  have hsucc (n : ℕ) : ∑ᶠ t : P, botChainCount (n + 1) t =
      ∑ᶠ t : P, downOp (botChainCount n) t + r * ∑ᶠ t : P, botChainCount n t := by
    have hfin := hP.hasFiniteSupport_botChainCount n
    calc ∑ᶠ t : P, botChainCount (n + 1) t
        = ∑ᶠ t : P, upOp (botChainCount n) t • (1 : P → ℕ) t := by
          simp [botChainCount_succ hP.finite_lowerCovers]
      _ = ∑ᶠ t : P, botChainCount n t • downOp (1 : P → ℕ) t :=
          finsum_upOp_smul hfin (fun s _ ↦ hP.finite_upperCovers s) _
      _ = ∑ᶠ t : P, (botChainCount n t • upOp (1 : P → ℕ) t + r * botChainCount n t) :=
          finsum_congr fun t ↦ by rw [hone, smul_add, smul_eq_mul _ r, mul_comm _ r]
      _ = ∑ᶠ t : P, botChainCount n t • upOp (1 : P → ℕ) t + ∑ᶠ t : P, r * botChainCount n t :=
          finsum_add_distrib (hfin.subset fun t ht ↦ left_ne_zero_of_smul ht)
            (hfin.subset fun t ht ↦ right_ne_zero_of_mul ht)
      _ = ∑ᶠ t : P, downOp (botChainCount n) t + r * ∑ᶠ t : P, botChainCount n t := by
          rw [← finsum_downOp_smul hfin fun s _ ↦ hP.finite_lowerCovers s, mul_finsum]
          simp
  have h1 : ∑ᶠ t : P, botChainCount 1 t = r * ∑ᶠ t : P, botChainCount 0 t := by
    rw [hsucc 0, botChainCount_zero, downOp_single_bot]
    simp only [Pi.zero_apply, finsum_zero, zero_add]
  have h := eq_sum_choose_mul_doubleFactorial_smul_iterate (AddMonoidHom.mulLeft r) r
    (fun n ↦ ∑ᶠ t : P, botChainCount n t) h1
    (fun n ↦ by
      simp only [hsucc (n + 1), hP.downOp_botChainCount_succ, Pi.smul_apply,
        AddMonoidHom.coe_mulLeft, smul_finsum' _ (hP.hasFiniteSupport_botChainCount n)]
      exact add_comm _ _) n
  refine h.trans (sum_congr rfl fun j hj ↦ ?_)
  rw [mem_range] at hj
  rw [h0, AddMonoidHom.coe_mulLeft, mul_left_iterate_apply_one, smul_eq_mul, mul_assoc, ← pow_add,
    show j + (n - 2 * j) = n - j by omega]

end IsDifferential

end TauCeti
