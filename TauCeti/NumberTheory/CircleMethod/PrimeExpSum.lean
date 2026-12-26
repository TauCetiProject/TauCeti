/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Two
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# The exponential sum over primes

The circle method for sums of primes studies the generating function
`S(α) = ∑_{n=1}^N Λ(n) e(nα)`, with `Λ` the von Mangoldt function and `e(α) = exp(2πiα)`
(`TauCeti.expTwoPiI`). This file defines it as `TauCeti.primeExpSum N α` and proves its basic
properties and its mean square over `ℝ / ℤ`.

* `S` is `1`-periodic (`TauCeti.primeExpSum_periodic`), continuous, satisfies
  `conj S(α) = S(-α)` (`TauCeti.conj_primeExpSum`), and at `α = 0` is Chebyshev's function:
  `S(0) = ψ(N)` (`TauCeti.primeExpSum_zero_right`).
* At `α = 1/2`, `S(1/2) = 2 ⌊log₂ N⌋ log 2 - ψ(N)` (`TauCeti.primeExpSum_one_div_two`).
* `S(α) = ∑_{0 < n ≤ N} Λ(n) e(nα)` with real weights (`TauCeti.primeExpSum_eq_sum_Ioc`), and
  `S(a/q) = ∑_{0 < n ≤ N} Λ(n) e(an/q)` for real `a` and `q`
  (`TauCeti.primeExpSum_div_eq_sum_Ioc`).
* The trivial bounds `|S(α)| ≤ ψ(N)` (`TauCeti.norm_primeExpSum_le_psi`) and
  `|S(α) - c N| ≤ (log 4 + |c|) N` for complex `c` (`TauCeti.norm_primeExpSum_sub_mul_le`).
* Parseval's identity `∫₀¹ |S(α)|² dα = ∑_{n=1}^N Λ(n)²`
  (`TauCeti.integral_norm_sq_primeExpSum`), and the resulting bound
  `∫₀¹ |S(α)|² dα ≤ (log 4) N log N` (`TauCeti.integral_norm_sq_primeExpSum_le`).
* Summation by parts in the frequency (`TauCeti.norm_primeExpSum_add_sub_le_of_prefix`): if
  every prefix sum `S_m(α)` with `m ≤ N` is within `E` of `c m`, then for every real `β`,
  `‖S_N(α + β) - c T(β)‖ ≤ (1 + 2 π |β| N) E`, where `T(β) = ∑_{n=1}^N e(nβ)`. On a major arc
  one takes `α = a / q` and `c = μ(q) / φ(q)`.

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

/-- `S(α) = ∑_{0 < n ≤ N} Λ(n) e(nα)`, with the real weights `Λ(n)` acting by scalar
multiplication; this is the form used in Vaughan's identity. -/
theorem primeExpSum_eq_sum_Ioc (N : ℕ) (α : ℝ) :
    primeExpSum N α = ∑ n ∈ Ioc 0 N, Λ n • expTwoPiI (n * α) := by
  rw [primeExpSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
  simp only [Complex.real_smul]

/-- `S_m(a/q) = ∑_{0 < n ≤ m} Λ(n) e(an/q)`, for real `a` and `q`; this is the form used for
sums over residue classes. -/
theorem primeExpSum_div_eq_sum_Ioc (m : ℕ) (a q : ℝ) :
    primeExpSum m (a / q) =
      ∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q) := by
  simp only [primeExpSum_eq_sum_Ioc, Complex.real_smul, mul_div_assoc, mul_comm a]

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

/-- At `α = 1/2`, `S(1/2) = 2 ⌊log₂ N⌋ log 2 - ψ(N)`, where `⌊log₂ N⌋` is `Nat.log 2 N`, equal to
`0` at `N = 0`. Compared with `-ψ(N)`, each power `2^k ≤ N` with `k ≥ 1` contributes `log 2`
instead of `-log 2`. -/
theorem primeExpSum_one_div_two (N : ℕ) :
    primeExpSum N (1 / 2) = 2 * (Nat.log 2 N : ℂ) * Real.log 2 - ψ N := by
  have hphase (n : ℕ) : expTwoPiI (1 * n / 2) = ZMod.stdAddChar (n : ZMod 2) := by
    simpa only [one_mul, Int.cast_natCast, Nat.cast_ofNat, ZMod.stdAddChar_apply]
      using expTwoPiI_intCast_div 2 n
  have hsum := Chebyshev.sum_psiAP_smul (fun b : ZMod 2 ↦ ZMod.stdAddChar b) N
  simp only [Nat.floor_natCast, ZMod.sum_univ_two, Complex.real_smul, AddChar.map_zero_eq_one,
    ZMod.stdAddChar_one_zmod_two] at hsum
  rw [primeExpSum_div_eq_sum_Ioc]
  simp only [hphase]
  rw [← hsum, ← Chebyshev.sum_psiAP (q := 2), ZMod.sum_univ_two,
    Chebyshev.psiAP_zero_of_prime Nat.prime_two, Nat.floor_natCast]
  push_cast
  ring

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

/-- The trivial bound `|S_m(α) - c m| ≤ (log 4 + |c|) m`, for every natural `m`, real `α` and
complex `c`. -/
theorem norm_primeExpSum_sub_mul_le (m : ℕ) (α : ℝ) (c : ℂ) :
    ‖primeExpSum m α - c * m‖ ≤ (Real.log 4 + ‖c‖) * m := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, add_mul, mul_comm (Real.log 4)]
  exact add_le_add_left ((norm_primeExpSum_le_psi m α).trans
    (Chebyshev.psi_le_mul_log_four m.cast_nonneg)) _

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

/-- **Summation-by-parts transfer of a prime exponential sum.** Let `α E : ℝ` and `c : ℂ`. If
the prefix sums at `α` satisfy `‖S_m(α) - c m‖ ≤ E` for every `m ≤ N`, then for every real `β`,
`‖S_N(α + β) - c ∑_{n=1}^N e(nβ)‖ ≤ (1 + 2 π |β| N) E`. This is how the major-arc
approximation, with `α = a / q` and `c = μ(q) / φ(q)`, passes from `β = 0` to every `β`. -/
theorem norm_primeExpSum_add_sub_le_of_prefix {N : ℕ} {α β E : ℝ} {c : ℂ}
    (hE : ∀ m ≤ N, ‖primeExpSum m α - c * m‖ ≤ E) :
    ‖primeExpSum N (α + β) - c * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
      (1 + 2 * π * |β| * N) * E := by
  -- Abel summation with weights `w i = e((i + 1) β)` against the increments `d i` of the
  -- prefix error `S_m(α) - c m`. Sums over `Icc 1 k` are reindexed to `range k`
  -- by `Finset.sum_Icc_one_eq_sum_range`, the additive form of `Finset.prod_Icc_one_eq_prod_range`.
  set d : ℕ → ℂ := fun i ↦ (Λ (i + 1) : ℂ) * expTwoPiI ((i + 1 : ℕ) * α) - c with hd
  set w : ℕ → ℂ := fun i ↦ expTwoPiI ((i + 1 : ℕ) * β) with hw
  have hprefix (k : ℕ) (hk : k ≤ N) : ‖∑ i ∈ range k, d i‖ ≤ E := by
    have hsum : ∑ i ∈ range k, d i = primeExpSum k α - c * k := by
      simp only [hd, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (k : ℂ),
        primeExpSum_def, sum_Icc_one_eq_sum_range]
    rw [hsum]
    exact hE k hk
  have hsplit : primeExpSum N (α + β) - c * ∑ n ∈ Icc 1 N, expTwoPiI (n * β) =
      ∑ i ∈ range N, w i • d i := by
    simp only [primeExpSum_def, sum_Icc_one_eq_sum_range, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hd, hw, smul_eq_mul, mul_add, expTwoPiI_add]
    ring
  -- Consecutive weights differ by `w i (e(β) - 1)`, of norm at most `2π|β|`.
  have hstep (i : ℕ) : ‖w (i + 1) - w i‖ ≤ 2 * π * |β| := by
    have hcast : ((i + 1 + 1 : ℕ) : ℝ) * β = ((i + 1 : ℕ) : ℝ) * β + β := by push_cast; ring
    have hdiff : w (i + 1) - w i = w i * (expTwoPiI β - 1) := by
      simp only [hw, hcast, expTwoPiI_add]
      ring
    rw [hdiff, norm_mul, hw, norm_expTwoPiI, one_mul]
    exact norm_expTwoPiI_sub_one_le β
  have hvar : ∑ i ∈ range (N - 1), ‖w (i + 1) - w i‖ ≤ N * (2 * π * |β|) := by
    refine (sum_le_card_nsmul _ _ _ fun i _ ↦ hstep i).trans ?_
    rw [card_range, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.sub_le N 1
  rw [hsplit]
  refine (norm_sum_range_smul_le_of_bounded_prefix hprefix).trans ?_
  have hend : ‖w (N - 1)‖ = 1 := by simp only [hw, norm_expTwoPiI]
  rw [hend]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hprefix 0 (Nat.zero_le N))
  linarith [mul_le_mul_of_nonneg_left hvar hE0]

end TauCeti
