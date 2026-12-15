/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.Chebyshev.Basic

/-!
# The exponential sum over primes

The circle method for sums of primes studies the generating function
`S(α) = ∑_{n=1}^N Λ(n) e(nα)`, with `Λ` the von Mangoldt function and `e(α) = exp(2πiα)`
(`TauCeti.expTwoPiI`). This file defines it as `TauCeti.primeExpSum N α` and proves its basic
properties and its mean square over `ℝ / ℤ`.

* `S` is `1`-periodic (`TauCeti.primeExpSum_periodic`), continuous, satisfies
  `conj S(α) = S(-α)` (`TauCeti.conj_primeExpSum`), and at `α = 0` is Chebyshev's function:
  `S(0) = ψ(N)` (`TauCeti.primeExpSum_zero_right`).
* The trivial bounds `|S(α)| ≤ ψ(N)` (`TauCeti.norm_primeExpSum_le_psi`) and `|S(α)| ≤ 2N`
  (`TauCeti.norm_primeExpSum_le_two_mul`).
* Parseval's identity `∫₀¹ |S(α)|² dα = ∑_{n=1}^N Λ(n)²`
  (`TauCeti.integral_norm_sq_primeExpSum`), and the resulting bound
  `∫₀¹ |S(α)|² dα ≤ (log 4) N log N` (`TauCeti.integral_norm_sq_primeExpSum_le`).

The mean-square bound is what converts a pointwise bound for `S` on the minor arcs into a bound
for `∫ |S(α)|³ dα` there, as in the proof of Vinogradov's three-primes theorem.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapters 25
  and 26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
-/

public section

noncomputable section

open Complex Finset
open scoped Real ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

/-- The exponential sum over primes `S(α) = ∑_{n=1}^N Λ(n) e(nα)`, with `Λ` the von Mangoldt
function. At `α = 0` it is Chebyshev's `ψ(N)` (`primeExpSum_zero_right`). -/
def primeExpSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (Λ n : ℂ) * expTwoPiI (n * α)

theorem primeExpSum_def (N : ℕ) (α : ℝ) :
    primeExpSum N α = ∑ n ∈ Icc 1 N, (Λ n : ℂ) * expTwoPiI (n * α) := (rfl)

@[simp]
theorem primeExpSum_zero_left (α : ℝ) : primeExpSum 0 α = 0 := by
  simp [primeExpSum_def]

/-- Adding the term `n = N + 1`: `S_{N+1}(α) = S_N(α) + Λ(N + 1) e((N + 1)α)`. -/
theorem primeExpSum_succ (N : ℕ) (α : ℝ) :
    primeExpSum (N + 1) α = primeExpSum N α + Λ (N + 1) * expTwoPiI ((N + 1) * α) := by
  rw [primeExpSum_def, primeExpSum_def, sum_Icc_succ_top (by omega), Nat.cast_add_one]

/-- `S(α)` vanishes for `N = 1`, since `Λ(1) = 0`. -/
@[simp]
theorem primeExpSum_one_left (α : ℝ) : primeExpSum 1 α = 0 := by
  simp [primeExpSum_def]

/-- For `N = 2`, `S(α) = (log 2) e(2α)`. -/
theorem primeExpSum_two_left (α : ℝ) :
    primeExpSum 2 α = Real.log 2 * expTwoPiI (2 * α) := by
  rw [primeExpSum_succ]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- At `α = 0`, `S(0) = ψ(N)`. -/
@[simp]
theorem primeExpSum_zero_right (N : ℕ) : primeExpSum N 0 = ψ N := by
  simp [primeExpSum_def, Chebyshev.psi_natCast_eq_sum_Icc]

/-- `S` is invariant under integer translations of `α`. -/
@[simp]
theorem primeExpSum_add_intCast (N : ℕ) (α : ℝ) (m : ℤ) :
    primeExpSum N (α + m) = primeExpSum N α := by
  simp_rw [primeExpSum_def, mul_add, expTwoPiI_add]
  congr! 2 with n
  rw [show (n : ℝ) * m = ((n * m : ℤ) : ℝ) by push_cast; ring, expTwoPiI_intCast, mul_one]

/-- `S` is `1`-periodic. -/
theorem primeExpSum_periodic (N : ℕ) : Function.Periodic (primeExpSum N) 1 := fun α ↦ by
  simpa using primeExpSum_add_intCast N α 1

/-- The complex conjugate of `S(α)` is `S(-α)`. -/
@[simp]
theorem conj_primeExpSum (N : ℕ) (α : ℝ) :
    (starRingEnd ℂ) (primeExpSum N α) = primeExpSum N (-α) := by
  simp [primeExpSum_def, map_sum]

@[continuity, fun_prop]
theorem continuous_primeExpSum (N : ℕ) : Continuous (primeExpSum N) := by
  unfold primeExpSum
  fun_prop

/-- The trivial bound `|S(α)| ≤ ψ(N)`. -/
theorem norm_primeExpSum_le_psi (N : ℕ) (α : ℝ) : ‖primeExpSum N α‖ ≤ ψ N := by
  rw [Chebyshev.psi_natCast_eq_sum_Icc]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ ?_)
  simp

/-- The linear bound `|S(α)| ≤ 2 N`, from `|S(α)| ≤ ψ(N)` and `ψ(N) ≤ N log 4 ≤ 2 N`. -/
theorem norm_primeExpSum_le_two_mul (N : ℕ) (α : ℝ) : ‖primeExpSum N α‖ ≤ 2 * N := by
  calc ‖primeExpSum N α‖ ≤ ψ N := norm_primeExpSum_le_psi N α
    _ ≤ N * Real.log 4 := Chebyshev.psi_le_mul_log_four N.cast_nonneg
    _ ≤ N * 2 := by gcongr; exact Real.log_four_le_two
    _ = 2 * N := by ring

/-- **Parseval's identity** for the exponential sum over primes:
`∫₀¹ |S(α)|² dα = ∑_{n=1}^N Λ(n)²`. -/
theorem integral_norm_sq_primeExpSum (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 = ∑ n ∈ Icc 1 N, Λ n ^ 2 := by
  have h := integral_norm_sum_mul_expTwoPiI_sq ((Icc 1 N).map Nat.castEmbedding)
    fun m ↦ (Λ m.toNat : ℂ)
  simp only [sum_map, Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast] at h
  simp_rw [primeExpSum_def, h, norm_real, Real.norm_eq_abs, sq_abs]

/-- The mean square of `S` over `ℝ / ℤ` is at most `(log 4) N log N`, by Parseval's identity,
`Λ(n) ≤ log N` for `n ≤ N` and Chebyshev's bound `ψ(N) ≤ N log 4`. -/
theorem integral_norm_sq_primeExpSum_le (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 ≤ Real.log 4 * N * Real.log N := by
  rw [integral_norm_sq_primeExpSum]
  refine (Chebyshev.sum_Icc_vonMangoldt_sq_le N).trans ?_
  rw [mul_comm (Real.log 4)]
  gcongr
  exact Chebyshev.psi_le_mul_log_four N.cast_nonneg

end TauCeti
