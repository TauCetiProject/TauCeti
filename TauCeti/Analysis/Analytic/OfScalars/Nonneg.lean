/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.LinearCombination

/-!
# Real power series with nonnegative coefficients

For a real power series `∑ cₙ xⁿ` with nonnegative coefficients, this file proves elementary
facts about its sum at the points of the nonnegative real axis where it converges: it is
monotone, it is at least `c₀`, and it lies above its tangent lines.

## Main results

* `TauCeti.tsum_mul_pow_le_tsum_mul_pow_of_nonneg`: the sum is monotone on the part of `[0, ∞)`
  where the series converges.
* `TauCeti.le_tsum_mul_pow_of_nonneg`: the sum is at least `c₀` at every point of `[0, ∞)` where
  the series converges.
* `TauCeti.tangent_le_mul_tsum_mul_pow_of_nonneg`: if `∑ n cₙ τⁿ` converges at a point `τ > 0`,
  the tangent line at `τ` lies below the sum at every point of `[0, ∞)` where the series
  converges.
-/

public section

namespace TauCeti

variable {c : ℕ → ℝ}

/-- **Monotonicity.** If a real power series with nonnegative coefficients converges at `y`,
then its sum at any `x ∈ [0, y]` is at most its sum at `y`. -/
theorem tsum_mul_pow_le_tsum_mul_pow_of_nonneg (hc : ∀ n, 0 ≤ c n) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : Summable fun n ↦ c n * y ^ n) :
    ∑' n, c n * x ^ n ≤ ∑' n, c n * y ^ n := by
  have hle : ∀ n, c n * x ^ n ≤ c n * y ^ n := fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n) (hc n)
  exact (hy.of_nonneg_of_le (fun n ↦ mul_nonneg (hc n) (pow_nonneg hx n)) hle).tsum_le_tsum hle hy

/-- A real power series with nonnegative coefficients that converges at `x ≥ 0` has sum at least
its constant coefficient there. -/
theorem le_tsum_mul_pow_of_nonneg (hc : ∀ n, 0 ≤ c n) {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable fun n ↦ c n * x ^ n) : c 0 ≤ ∑' n, c n * x ^ n := by
  simpa using hs.le_tsum 0 fun n _ ↦ mul_nonneg (hc n) (pow_nonneg hx n)

/-- **The tangent line.** Let `φ(u) = ∑ cₙ uⁿ` have nonnegative coefficients, and let `τ > 0`.
If the series of `τ φ′(τ) = ∑ n cₙ τⁿ` and of `φ(u)` at some `u ≥ 0` converge, then
`τ φ(τ) + τ φ′(τ) (u - τ) ≤ τ φ(u)`, i.e. the tangent line of the convex function `φ` at `τ`
lies below `φ` at `u`. -/
theorem tangent_le_mul_tsum_mul_pow_of_nonneg (hc : ∀ n, 0 ≤ c n) {τ u : ℝ} (hτ : 0 < τ)
    (hu : 0 ≤ u) (hψτ : Summable fun n : ℕ ↦ (n : ℝ) * c n * τ ^ n)
    (hφu : Summable fun n ↦ c n * u ^ n) :
    τ * ∑' n, c n * τ ^ n + (∑' n : ℕ, (n : ℝ) * c n * τ ^ n) * (u - τ) ≤
      τ * ∑' n, c n * u ^ n := by
  -- the series of `φ(τ)` is dominated by that of `τ φ′(τ)` from the index `1` on
  have hφτ : Summable fun n ↦ c n * τ ^ n := by
    refine (summable_nat_add_iff 1).1 ((hψτ.comp_injective (add_left_injective 1)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc _) (pow_nonneg hτ.le _)) fun n ↦ ?_)
    rw [Function.comp_apply, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (hc _) (pow_nonneg hτ.le _))
      (by exact_mod_cast Nat.le_add_left 1 n)
  -- termwise, `τ uⁿ ≥ τⁿ⁺¹ + n τⁿ (u - τ)`, which is Bernoulli's inequality for `u / τ`
  have hterm : ∀ n : ℕ, c n * τ ^ n * τ + (n : ℝ) * c n * τ ^ n * (u - τ) ≤ τ * (c n * u ^ n) := by
    intro n
    have hB := pow_add_mul_le_add_pow (b := u - τ) hτ.le (by linarith) n
    rw [add_sub_cancel] at hB
    have hn : (n : ℝ) * τ ^ (n - 1) * τ = n * τ ^ n := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
    linear_combination mul_le_mul_of_nonneg_left hB (mul_nonneg (hc n) hτ.le) -
      c n * (u - τ) * hn
  have h := (((hφτ.mul_right τ).add (hψτ.mul_right (u - τ)))).tsum_le_tsum hterm
    (hφu.mul_left τ)
  rw [(hφτ.mul_right τ).tsum_add (hψτ.mul_right (u - τ)), tsum_mul_right, tsum_mul_right,
    tsum_mul_left] at h
  linarith

end TauCeti
