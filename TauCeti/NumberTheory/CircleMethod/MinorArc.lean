/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.Arcs
public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.CircleMethod.VaughanBound

/-!
# Vinogradov's minor-arc bound and minor-arc integral

For an exponential sum over primes `S(α) = ∑_{n=1}^N Λ(n) e(nα)` (`TauCeti.primeExpSum`), this
file proves Vinogradov's minor-arc bound in Vaughan's form and deduces the supremum and cubic
integral bounds on the minor arcs `TauCeti.minorArcs`.

* `TauCeti.norm_primeExpSum_le_mul` and `TauCeti.norm_primeExpSum_le`: whenever `q ≥ 1`,
  `gcd(c, q) = 1`, and `|α - c / q| ≤ q⁻²`,
  `|S(α)| ≤ 896 (N / √q + N^(4/5) + √(N q)) (log N)⁴`.
  For `q ≤ N` this specializes `TauCeti.norm_sum_vonMangoldt_smul_expTwoPiI_le` at
  `U = V = ⌊N^(2/5)⌋`; for `q > N` it follows directly from the trivial bound `|S(α)| ≤ ψ(N)`.
* `TauCeti.norm_primeExpSum_le_of_mem_minorArcs`: for any `Q > 0` and any `α ∈ minorArcs N Q`,
  `|S(α)| ≤ 896 (2 N / √Q + N^(4/5)) (log N)⁴`.
* `TauCeti.exists_norm_primeExpSum_le_of_mem_minorArcs`: for every real `B`, there is `C` such
  that `|S(α)| ≤ C N (log N)^(4 - B / 2)` for all `N` and all `α ∈ minorArcs N ((log N)^B)`.
* `TauCeti.setIntegral_norm_primeExpSum_sq_le` and
  `TauCeti.setIntegral_norm_primeExpSum_pow_three_le_of_forall_le`: by `1`-periodicity and
  Parseval's bound `TauCeti.integral_norm_sq_primeExpSum_le`, a supremum bound `M ≥ 0` on a subset
  `s ⊆ arcInterval N Q` yields `∫ α in s, |S(α)|³ dα ≤ M (log 4) N log N`.
* `TauCeti.exists_setIntegral_norm_primeExpSum_pow_three_le_minorArcs` and
  `TauCeti.exists_norm_setIntegral_primeExpSum_pow_three_mul_le_minorArcs`: for every real `B`,
  there is `C` such that `∫ α in minorArcs N ((log N)^B), |S(α)|³ dα ≤ C N² (log N)^(5 - B / 2)`
  and `|∫ α in minorArcs N ((log N)^B), S(α)³ e(-Nα) dα| ≤ C N² (log N)^(5 - B / 2)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapters 25
  and 26.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §13.5 and §19.4.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

/-! ### Elementary inequalities for Vaughan's specialization -/

private theorem one_le_two_mul_log {N : ℕ} (hN : 2 ≤ N) : 1 ≤ 2 * Real.log N := by
  have h1 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos (by exact_mod_cast hN)
  linarith

private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9]

private theorem log_two_mul_le_three_mul_log {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ (N : ℝ) ^ 2) : Real.log (2 * x) ≤ 3 * Real.log N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  calc Real.log (2 * x) ≤ Real.log ((N : ℝ) ^ 3) := by
        refine Real.log_le_log (by positivity) ?_
        calc 2 * x ≤ N * (N : ℝ) ^ 2 := by gcongr
          _ = (N : ℝ) ^ 3 := by ring
    _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num

private theorem natLog_two_add_one_le {N : ℕ} (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) + 1 ≤ 4 * Real.log N := by
  have hpow : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by nlinarith
  linarith [one_le_two_mul_log hN]

private theorem one_le_floor_rpow_two_fifths {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ :=
  (Nat.one_le_floor_iff _).2
    (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))

private theorem rpow_two_fifths_le_two_mul_floor {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by
    exact_mod_cast one_le_floor_rpow_two_fifths hN
  linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (2 / 5 : ℝ))]

private theorem sqrt_typeII_inner_le {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    √(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤
      2 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) := by
  intro U
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU0 : (0 : ℝ) < U := by exact_mod_cast one_le_floor_rpow_two_fifths hN
  have hUlo : (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * U := rpow_two_fifths_le_two_mul_floor hN
  have hNU : (N : ℝ) ^ 2 / U ≤ 2 * (N : ℝ) ^ (8 / 5 : ℝ) := by
    rw [div_le_iff₀ hU0]
    calc (N : ℝ) ^ 2 = (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hN0]
          norm_num
      _ ≤ (N : ℝ) ^ (8 / 5 : ℝ) * (2 * U) := by gcongr
      _ = 2 * (N : ℝ) ^ (8 / 5 : ℝ) * U := by ring
  have h85 : (N : ℝ) ^ (8 / 5 : ℝ) = ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have hsq : (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤
      (2 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q))) ^ 2 := by
    have h1 : (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) =
        2 * ((N : ℝ) ^ 2 / U) + ((N : ℝ) / √q) ^ 2 + (√((N : ℝ) * q)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt (by positivity)]
      ring
    rw [h1]
    have ha : 0 ≤ (N : ℝ) / √q := by positivity
    have hb : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hc : 0 ≤ √((N : ℝ) * q) := by positivity
    nlinarith [hNU, h85]
  rw [← Real.sqrt_mul hN0.le]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private theorem log_pow_two_and_one_le {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ 16 * Real.log N ^ 4 ∧ Real.log N ^ 2 ≤ 4 * Real.log N ^ 4 := by
  have hL1 : 1 ≤ 2 * Real.log N := one_le_two_mul_log hN
  have hsq : 1 ≤ 4 * Real.log N ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (2 * Real.log N) ^ 2 := pow_le_pow_left₀ zero_le_one hL1 2
      _ = 4 * Real.log N ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (2 * Real.log N) ^ 4 := pow_le_pow_left₀ zero_le_one hL1 4
      _ = 16 * Real.log N ^ 4 := by ring
  · nlinarith [sq_nonneg (Real.log N)]

private theorem vaughan_short_le {N q : ℕ} (hN : 2 ≤ N) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let S := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    ψ U ≤ 32 * S * Real.log N ^ 4 := by
  intro U S
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hU_45 : (U : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hS0 : 0 ≤ S := by positivity
  have hL4 : 1 ≤ 16 * Real.log N ^ 4 := (log_pow_two_and_one_le hN).1
  have hpsi : ψ U ≤ 2 * S :=
    (Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg U)).trans <|
      (mul_le_mul hU_45 log_four_le_two (Real.log_nonneg (by norm_num)) (by positivity)).trans
        (by linarith [show 0 ≤ (N : ℝ) / √q by positivity, show 0 ≤ √((N : ℝ) * q) by positivity])
  nlinarith

private theorem vaughan_typeI_le {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let S := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    32 * ((N : ℝ) / q + U + q) * Real.log (2 * U * q) * Real.log N +
        16 * ((N : ℝ) / q + U * U + q) * Real.log (2 * U * U * q) * Real.log (U * U) ≤
      576 * S * Real.log N ^ 4 := by
  intro U S
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast one_le_floor_rpow_two_fifths hN
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hU_45 : (U : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    hU_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hUU_45 : (U : ℝ) * U ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
    calc (U : ℝ) * U ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by gcongr
      _ = (N : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
  have h45_N : (N : ℝ) ^ (4 / 5 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hNq : (N : ℝ) / q ≤ (N : ℝ) / √q :=
    div_le_div_of_nonneg_left hN0.le (Real.sqrt_pos.2 hq0)
      (Real.sqrt_le_iff.2 ⟨hq0.le, by nlinarith⟩)
  have hq_sq : (q : ℝ) ≤ √(N * q) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hL2 : Real.log N ^ 2 ≤ 4 * Real.log N ^ 4 := (log_pow_two_and_one_le hN).2
  have hS0 : 0 ≤ S := by positivity
  have hS1 : (N : ℝ) / q + U + q ≤ S := by linarith
  have hS2 : (N : ℝ) / q + U * U + q ≤ S := by linarith
  have hlogU : Real.log (2 * U * q) ≤ 3 * Real.log N := by
    rw [mul_assoc]
    exact log_two_mul_le_three_mul_log hN (by positivity) (by nlinarith [hU_45.trans h45_N])
  have hlogUU : Real.log (2 * U * U * q) ≤ 3 * Real.log N := by
    rw [show 2 * (U : ℝ) * U * q = 2 * ((U : ℝ) * U * q) by ring]
    exact log_two_mul_le_three_mul_log hN (by positivity) (by nlinarith [hUU_45.trans h45_N])
  have hlogUU' : Real.log ((U : ℝ) * U) ≤ Real.log N :=
    Real.log_le_log (by positivity) (hUU_45.trans h45_N)
  have hT1a : 32 * ((N : ℝ) / q + U + q) * Real.log (2 * U * q) * Real.log N ≤
      96 * S * Real.log N ^ 2 := by
    have h0 : 0 ≤ Real.log (2 * U * q) := Real.log_nonneg (by nlinarith)
    calc _ ≤ 32 * S * (3 * Real.log N) * Real.log N := by gcongr
      _ = 96 * S * Real.log N ^ 2 := by ring
  have hT1b : 16 * ((N : ℝ) / q + U * U + q) * Real.log (2 * U * U * q) * Real.log (U * U) ≤
      48 * S * Real.log N ^ 2 := by
    have h0 : 0 ≤ Real.log ((U : ℝ) * U) := Real.log_nonneg (by nlinarith)
    have h0' : 0 ≤ Real.log (2 * U * U * q) := Real.log_nonneg (by nlinarith)
    calc _ ≤ 16 * S * (3 * Real.log N) * Real.log N := by gcongr
      _ = 48 * S * Real.log N ^ 2 := by ring
  nlinarith

private theorem vaughan_typeII_le {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let S := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
    6 * ((Nat.log 2 N : ℝ) + 1) * √N * Real.log N *
        √(((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) * Real.log (2 * N * q)) ≤
      288 * S * Real.log N ^ 4 := by
  intro U S
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hL1 : 1 ≤ 2 * Real.log N := one_le_two_mul_log hN
  have hlogNq : Real.log (2 * N * q) ≤ 3 * Real.log N := by
    rw [mul_assoc]
    exact log_two_mul_le_three_mul_log hN (by positivity) (by nlinarith)
  have hsqrtLog : √(Real.log (2 * N * q)) ≤ 3 * Real.log N := by
    have h9 : Real.log (2 * N * q) ≤ (3 * Real.log N) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h9).trans_eq (Real.sqrt_sq (by positivity))
  have hinner : √(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤ 2 * S :=
    sqrt_typeII_inner_le hN hq
  have hL3 : Real.log N ^ 3 ≤ 2 * Real.log N ^ 4 := by
    have : 0 ≤ Real.log N ^ 3 := by positivity
    nlinarith
  rw [Real.sqrt_mul (by positivity)]
  calc 6 * ((Nat.log 2 N : ℝ) + 1) * √N * Real.log N *
        (√((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) * √(Real.log (2 * N * q)))
      = 6 * (((Nat.log 2 N : ℝ) + 1) * Real.log N * √(Real.log (2 * N * q))) *
          (√(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q)) := by ring
    _ ≤ 6 * ((4 * Real.log N) * Real.log N * (3 * Real.log N)) * (2 * S) := by
          have := natLog_two_add_one_le hN
          gcongr
    _ = 144 * S * Real.log N ^ 3 := by ring
    _ ≤ 144 * S * (2 * Real.log N ^ 4) := by gcongr
    _ = 288 * S * Real.log N ^ 4 := by ring

/-! ### Vinogradov's minor-arc bound -/

/-- **Vinogradov's minor-arc bound (explicit constant).** For every `N`, `q ≥ 1`, integer `c`
coprime to `q`, and real `α` with `|α - c / q| ≤ q⁻²`,
`|S(α)| ≤ 896 (N / √q + N^(4/5) + √(N q)) (log N)⁴`. -/
theorem norm_primeExpSum_le_mul {N q : ℕ} {α : ℝ} {c : ℤ} (hq : 1 ≤ q)
    (hc : Int.gcd c q = 1) (hα : |α - c / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖primeExpSum N α‖ ≤
      896 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
  by_cases hN : 2 ≤ N
  · rcases le_or_gt q N with hqN | hNq
    · set U : ℕ := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
      have hU : 0 < U := one_le_floor_rpow_two_fifths hN
      have h_eq : primeExpSum N α = ∑ n ∈ Ioc 0 N, Λ n • expTwoPiI (n * α) := by
        rw [primeExpSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
        exact sum_congr rfl fun n _ ↦ (Complex.real_smul ..).symm
      have hv := norm_sum_vonMangoldt_smul_expTwoPiI_le (α := α) (a := c) hq hc hα hU hU N
      rw [← h_eq] at hv
      linarith [vaughan_short_le (q := q) hN, vaughan_typeI_le hN hq hqN,
        vaughan_typeII_le hN hq hqN]
    · have hN_sqrt : (N : ℝ) ≤ √(N * q) := by
        have hlt : (N : ℝ) < q := by exact_mod_cast hNq
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      have hL4 : 1 ≤ 16 * Real.log N ^ 4 := (log_pow_two_and_one_le hN).1
      have hbase : (N : ℝ) ≤ (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q) := by
        linarith [show 0 ≤ (N : ℝ) / √q by positivity, show 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) by positivity]
      have hpsi : ‖primeExpSum N α‖ ≤ 2 * N := by
        calc ‖primeExpSum N α‖ ≤ ψ N := norm_primeExpSum_le_psi N α
          _ ≤ N * Real.log 4 := Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg N)
          _ ≤ N * 2 := by gcongr; exact log_four_le_two
          _ = 2 * N := by ring
      have hpos : 0 ≤ ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
        positivity
      nlinarith
  · have h0 : primeExpSum N α = 0 := by interval_cases N <;> simp
    rw [h0, norm_zero]
    positivity

/-- **Vinogradov's minor-arc bound**, in Vaughan's form: there is an absolute constant `C` such
that for every `N`, `q ≥ 1`, integer `c` coprime to `q`, and real `α` with `|α - c / q| ≤ q⁻²`,
`|S(α)| ≤ C (N / √q + N^(4/5) + √(N q)) (log N)⁴`. -/
theorem norm_primeExpSum_le : ∃ C : ℝ, ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ),
    1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖primeExpSum N α‖ ≤
        C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 :=
  ⟨896, fun _ _ _ _ hq hc hα ↦ norm_primeExpSum_le_mul hq hc hα⟩

/-! ### Minor-arc supremum bounds -/

/-- When `1 ≤ Q ≤ N`, every `α ∈ minorArcs N Q` has a reduced rational approximation
`|α - a / q| ≤ q⁻²` with `Q < q ≤ N / Q`. -/
private theorem exists_approx_of_mem_minorArcs {N : ℕ} {Q α : ℝ} (hQ : 1 ≤ Q) (hQN : Q ≤ N)
    (hα : α ∈ minorArcs N Q) :
    ∃ (q : ℕ) (a : ℤ), Q < q ∧ (q : ℝ) ≤ N / Q ∧ Int.gcd a q = 1 ∧
      |α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_lt_and_den_le α ((one_le_div hQ0).2 hQN)
  have hgcd : Int.gcd r.num r.den = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact r.reduced.gcd_eq_one
  refine ⟨r.den, r.num, ?_, hden, hgcd, ?_⟩
  · by_contra hqQ
    rw [not_lt] at hqQ
    have hq1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hclose : |α - (r.num : ℝ) / r.den| < Q / N := by
      rw [Rat.cast_def] at hr
      refine hr.trans_le ?_
      rw [← one_div_div (N : ℝ) Q]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hq1)
    have hαI := (mem_minorArcs.1 hα).1
    have hα_lt : α < 1 - Q / N := by
      by_contra hge
      rw [not_lt] at hge
      refine (mem_minorArcs.1 hα).2 (mem_majorArcs.2 ⟨(1, 1),
        mem_majorArcIndex.2 ⟨le_rfl, by simpa using hQ, le_rfl, le_rfl, by decide⟩,
        mem_majorArc.2 ⟨hαI, ?_⟩⟩)
      rw [Int.cast_one, Nat.cast_one, div_one, abs_sub_le_iff]
      exact ⟨by linarith [(mem_arcInterval.1 hαI).2], by linarith⟩
    obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.1 hclose
    have ha1 : 1 ≤ r.num := by
      by_contra ha
      have ha0 : (r.num : ℝ) ≤ 0 := by exact_mod_cast (by omega : r.num ≤ 0)
      have : (r.num : ℝ) / r.den ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha0 (by positivity)
      linarith [(mem_arcInterval.1 hαI).1]
    have haq : r.num ≤ r.den := by
      by_contra ha
      have ha' : (r.den : ℝ) ≤ r.num := by exact_mod_cast (by omega : (r.den : ℤ) ≤ r.num)
      have : (1 : ℝ) ≤ (r.num : ℝ) / r.den := (one_le_div (by positivity)).2 ha'
      linarith
    exact (mem_minorArcs.1 hα).2 (mem_majorArcs.2 ⟨(r.den, r.num),
      mem_majorArcIndex.2 ⟨r.den_pos, hqQ, ha1, haq, hgcd⟩, mem_majorArc.2 ⟨hαI, hclose.le⟩⟩)
  · rw [Rat.cast_def] at hr
    refine hr.le.trans ?_
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hden (by positivity))

private theorem minorArcs_eq_empty_of_gt {N : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hNQ : (N : ℝ) < Q) : minorArcs N Q = ∅ := by
  ext α
  simp only [mem_empty_iff_false, iff_false]
  intro hα
  have hαI := (mem_minorArcs.1 hα).1
  have hQN : (1 : ℝ) < Q / N := (one_lt_div (by exact_mod_cast hN)).2 hNQ
  refine (mem_minorArcs.1 hα).2 (mem_majorArcs.2 ⟨(1, 1),
    mem_majorArcIndex.2 ⟨le_rfl, by simpa using hQ, le_rfl, le_rfl, by decide⟩,
    mem_majorArc.2 ⟨hαI, ?_⟩⟩)
  rw [Int.cast_one, Nat.cast_one, div_one, abs_sub_le_iff]
  exact ⟨by linarith [(mem_arcInterval.1 hαI).2], by linarith [(mem_arcInterval.1 hαI).1]⟩

/-- **Parametric minor-arc bound.** For every `Q > 0`, every `N`, and every `α ∈ minorArcs N Q`,
`|S(α)| ≤ 896 (2 N / √Q + N^(4/5)) (log N)⁴`. -/
theorem norm_primeExpSum_le_of_mem_minorArcs {N : ℕ} {Q α : ℝ} (hQ : 0 < Q)
    (hα : α ∈ minorArcs N Q) :
    ‖primeExpSum N α‖ ≤ 896 * (2 * (N : ℝ) / √Q + (N : ℝ) ^ (4 / 5 : ℝ)) * Real.log N ^ 4 := by
  by_cases hN : 2 ≤ N
  · rcases lt_or_ge Q 1 with hQ1 | hQ1
    · have hN_div : (N : ℝ) ≤ (N : ℝ) / √Q :=
        (le_div_iff₀ (Real.sqrt_pos.2 hQ)).2
          (mul_le_of_le_one_right (Nat.cast_nonneg N) (Real.sqrt_le_one.2 hQ1.le))
      have hL4 : 1 ≤ 16 * Real.log N ^ 4 := (log_pow_two_and_one_le hN).1
      have hbase : (N : ℝ) ≤ 2 * (N : ℝ) / √Q + (N : ℝ) ^ (4 / 5 : ℝ) := by
        linarith [show 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) by positivity,
          show 0 ≤ (N : ℝ) / √Q by positivity, mul_div_assoc (2 : ℝ) (N : ℝ) (√Q)]
      have hpsi : ‖primeExpSum N α‖ ≤ 2 * N := by
        calc ‖primeExpSum N α‖ ≤ ψ N := norm_primeExpSum_le_psi N α
          _ ≤ N * Real.log 4 := Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg N)
          _ ≤ N * 2 := by gcongr; exact log_four_le_two
          _ = 2 * N := by ring
      have hpos : 0 ≤ (2 * (N : ℝ) / √Q + (N : ℝ) ^ (4 / 5 : ℝ)) * Real.log N ^ 4 := by positivity
      nlinarith
    · rcases le_or_gt Q N with hQN | hNQ
      · obtain ⟨q, a, hqQ, hqN, hgcd, happrox⟩ := exists_approx_of_mem_minorArcs hQ1 hQN hα
        have hq1 : 1 ≤ q := by exact_mod_cast (hQ1.trans_lt hqQ).le
        have h1 : (N : ℝ) / √q ≤ (N : ℝ) / √Q :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.sqrt_pos.2 hQ)
            (Real.sqrt_le_sqrt hqQ.le)
        have h2 : √((N : ℝ) * q) ≤ (N : ℝ) / √Q := by
          calc √((N : ℝ) * q) ≤ √((N : ℝ) * ((N : ℝ) / Q)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqN (Nat.cast_nonneg N))
            _ = √((N : ℝ) ^ 2 / Q) := by ring_nf
            _ = (N : ℝ) / √Q := by
                rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]
        refine (norm_primeExpSum_le_mul hq1 hgcd happrox).trans ?_
        have hsum : (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q) ≤
            2 * (N : ℝ) / √Q + (N : ℝ) ^ (4 / 5 : ℝ) := by
          linarith [mul_div_assoc (2 : ℝ) (N : ℝ) (√Q)]
        gcongr
      · rw [minorArcs_eq_empty_of_gt (by omega) hQ1 hNQ] at hα
        exact hα.elim
  · have h0 : primeExpSum N α = 0 := by interval_cases N <;> simp
    rw [h0, norm_zero]
    positivity

private theorem exists_norm_primeExpSum_le_of_mem_minorArcs_pos {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (α : ℝ), α ∈ minorArcs N (Real.log N ^ B) →
      ‖primeExpSum N α‖ ≤ C * N * Real.log N ^ (4 - B / 2) := by
  set K : ℝ := (5 * B / 2) ^ (B / 2)
  refine ⟨896 * (2 + K), by positivity, fun N α hα ↦ ?_⟩
  by_cases hN : 2 ≤ N
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hQ : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hL B
    have hsqrtQ : √(Real.log N ^ B) = Real.log N ^ (B / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      ring_nf
    have h45 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ K * (N : ℝ) / Real.log N ^ (B / 2) := by
      have hlog := log_rpow_le_div_rpow_mul_rpow hN1 (by norm_num : (0 : ℝ) < 1 / 5)
        (by linarith : 0 ≤ B / 2)
      rw [show (B / 2) / (1 / 5 : ℝ) = 5 * B / 2 by ring] at hlog
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
      calc (N : ℝ) ^ (4 / 5 : ℝ) * Real.log N ^ (B / 2)
          ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (K * (N : ℝ) ^ (1 / 5 : ℝ)) := by gcongr
        _ = K * ((N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ = K * N := by rw [← Real.rpow_add hN0]; norm_num
    have hpow4 : (Real.log N ^ (B / 2))⁻¹ * Real.log N ^ 4 = Real.log N ^ (4 - B / 2) := by
      rw [← Real.rpow_neg hL.le, ← Real.rpow_natCast, ← Real.rpow_add hL]
      ring_nf
    calc ‖primeExpSum N α‖
        ≤ 896 * (2 * (N : ℝ) / √(Real.log N ^ B) + (N : ℝ) ^ (4 / 5 : ℝ)) * Real.log N ^ 4 :=
          norm_primeExpSum_le_of_mem_minorArcs hQ hα
      _ ≤ 896 * (2 * (N : ℝ) / Real.log N ^ (B / 2) + K * N / Real.log N ^ (B / 2)) *
            Real.log N ^ 4 := by rw [hsqrtQ]; gcongr
      _ = 896 * (2 + K) * N * ((Real.log N ^ (B / 2))⁻¹ * Real.log N ^ 4) := by ring
      _ = 896 * (2 + K) * N * Real.log N ^ (4 - B / 2) := by rw [hpow4]
  · have h0 : primeExpSum N α = 0 := by interval_cases N <;> simp
    rw [h0, norm_zero]
    positivity

/-- **Minor-arc supremum bound.** For every real `B` there is `C ≥ 0` such that for every `N` and
every `α ∈ minorArcs N ((log N)^B)`, `|S(α)| ≤ C N (log N)^(4 - B / 2)`. -/
theorem exists_norm_primeExpSum_le_of_mem_minorArcs (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (α : ℝ), α ∈ minorArcs N (Real.log N ^ B) →
      ‖primeExpSum N α‖ ≤ C * N * Real.log N ^ (4 - B / 2) := by
  rcases le_or_gt B 0 with hB | hB
  · refine ⟨2 / Real.log 2 ^ (4 - B / 2), by positivity, fun N α _ ↦ ?_⟩
    by_cases hN : 2 ≤ N
    · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hpow : Real.log 2 ^ (4 - B / 2) ≤ Real.log N ^ (4 - B / 2) :=
        Real.rpow_le_rpow hlog2.le (Real.log_le_log two_pos (by exact_mod_cast hN)) (by linarith)
      have h1 : (1 : ℝ) ≤ Real.log N ^ (4 - B / 2) / Real.log 2 ^ (4 - B / 2) :=
        (one_le_div (Real.rpow_pos_of_pos hlog2 _)).2 hpow
      calc ‖primeExpSum N α‖ ≤ ψ N := norm_primeExpSum_le_psi N α
        _ ≤ N * Real.log 4 := Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg N)
        _ ≤ N * 2 := by gcongr; exact log_four_le_two
        _ = 2 * N * 1 := by ring
        _ ≤ 2 * N * (Real.log N ^ (4 - B / 2) / Real.log 2 ^ (4 - B / 2)) := by gcongr
        _ = 2 / Real.log 2 ^ (4 - B / 2) * N * Real.log N ^ (4 - B / 2) := by ring
    · have h0 : primeExpSum N α = 0 := by interval_cases N <;> simp
      rw [h0, norm_zero]
      positivity
  · exact exists_norm_primeExpSum_le_of_mem_minorArcs_pos hB

/-! ### Minor-arc cubic integral -/

/-- By `1`-periodicity and Parseval's bound `integral_norm_sq_primeExpSum_le`, the mean square of
`S` over any subset `s` of `arcInterval N Q` is at most `(log 4) N log N`. -/
theorem setIntegral_norm_primeExpSum_sq_le {N : ℕ} {Q : ℝ} {s : Set ℝ}
    (hs : s ⊆ arcInterval N Q) :
    ∫ α in s, ‖primeExpSum N α‖ ^ 2 ≤ Real.log 4 * N * Real.log N := by
  have hcont : Continuous fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2 := by fun_prop
  have hper : Function.Periodic (fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2) 1 := fun α ↦ by
    dsimp only
    rw [primeExpSum_periodic N α]
  have hIcc : ∫ α in arcInterval N Q, ‖primeExpSum N α‖ ^ 2 =
      ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 := by
    rw [arcInterval_eq_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : Q / N ≤ 1 + Q / N)]
    simpa only [add_comm (1 : ℝ), zero_add] using hper.intervalIntegral_add_eq (Q / N) 0
  have hint : IntegrableOn (fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2) (arcInterval N Q) := by
    rw [arcInterval_eq_Icc]
    exact hcont.integrableOn_Icc
  calc ∫ α in s, ‖primeExpSum N α‖ ^ 2
      ≤ ∫ α in arcInterval N Q, ‖primeExpSum N α‖ ^ 2 :=
        setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hs)
    _ = ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 := hIcc
    _ ≤ Real.log 4 * N * Real.log N := integral_norm_sq_primeExpSum_le N

/-- **Parseval-to-cubic bridge.** If `‖S(α)‖ ≤ M` on a subset `s ⊆ arcInterval N Q` with `0 ≤ M`,
then `∫ α in s, ‖S(α)‖³ dα ≤ M (log 4) N log N`. -/
theorem setIntegral_norm_primeExpSum_pow_three_le_of_forall_le {N : ℕ} {Q M : ℝ} {s : Set ℝ}
    (hs : s ⊆ arcInterval N Q) (hM0 : 0 ≤ M) (hM : ∀ α ∈ s, ‖primeExpSum N α‖ ≤ M) :
    ∫ α in s, ‖primeExpSum N α‖ ^ 3 ≤ M * (Real.log 4 * N * Real.log N) := by
  have hcont2 : Continuous fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 2 := by fun_prop
  have hcont3 : Continuous fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 3 := by fun_prop
  have hs' : s ⊆ Icc (Q / N) (1 + Q / N) := by rwa [← arcInterval_eq_Icc]
  have hint3 : IntegrableOn (fun α : ℝ ↦ ‖primeExpSum N α‖ ^ 3) s :=
    hcont3.integrableOn_Icc.mono_set hs'
  have hint2 : IntegrableOn (fun α : ℝ ↦ M * ‖primeExpSum N α‖ ^ 2) s :=
    (hcont2.integrableOn_Icc.mono_set hs').const_mul M
  have hae : ∀ᵐ α ∂volume.restrict s, ‖primeExpSum N α‖ ^ 3 ≤ M * ‖primeExpSum N α‖ ^ 2 := by
    have hmeas : MeasurableSet {α : ℝ | M < ‖primeExpSum N α‖} :=
      measurableSet_lt measurable_const (continuous_norm.comp (continuous_primeExpSum N)).measurable
    have hzero : volume.restrict s {α : ℝ | M < ‖primeExpSum N α‖} = 0 := by
      rw [Measure.restrict_apply hmeas]
      have hempty : {α : ℝ | M < ‖primeExpSum N α‖} ∩ s = ∅ :=
        eq_empty_iff_forall_notMem.2 fun α ⟨h1, h2⟩ ↦ not_le_of_gt h1 (hM α h2)
      rw [hempty, measure_empty]
    have hle : ∀ᵐ α ∂volume.restrict s, ‖primeExpSum N α‖ ≤ M := by
      rw [ae_iff]
      simpa only [not_le] using hzero
    filter_upwards [hle] with α hα
    calc ‖primeExpSum N α‖ ^ 3 = ‖primeExpSum N α‖ * ‖primeExpSum N α‖ ^ 2 := by ring
      _ ≤ M * ‖primeExpSum N α‖ ^ 2 := mul_le_mul_of_nonneg_right hα (sq_nonneg _)
  calc ∫ α in s, ‖primeExpSum N α‖ ^ 3
      ≤ ∫ α in s, M * ‖primeExpSum N α‖ ^ 2 := integral_mono_ae hint3 hint2 hae
    _ = M * ∫ α in s, ‖primeExpSum N α‖ ^ 2 := integral_const_mul M _
    _ ≤ M * (Real.log 4 * N * Real.log N) :=
        mul_le_mul_of_nonneg_left (setIntegral_norm_primeExpSum_sq_le hs) hM0

/-- **Minor-arc cubic integral bound.** For every real `B` there is `C` such that for every `N`,
`∫ α in minorArcs N ((log N)^B), ‖S(α)‖³ dα ≤ C N² (log N)^(5 - B / 2)`. -/
theorem exists_setIntegral_norm_primeExpSum_pow_three_le_minorArcs (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∫ α in minorArcs N (Real.log N ^ B), ‖primeExpSum N α‖ ^ 3 ≤
        C * (N : ℝ) ^ 2 * Real.log N ^ (5 - B / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_primeExpSum_le_of_mem_minorArcs B
  refine ⟨C * Real.log 4, mul_nonneg hC0 (Real.log_nonneg (by norm_num)), fun N ↦ ?_⟩
  by_cases hN : 2 ≤ N
  · have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hM0 : 0 ≤ C * N * Real.log N ^ (4 - B / 2) := by positivity
    calc ∫ α in minorArcs N (Real.log N ^ B), ‖primeExpSum N α‖ ^ 3
        ≤ (C * N * Real.log N ^ (4 - B / 2)) * (Real.log 4 * N * Real.log N) :=
          setIntegral_norm_primeExpSum_pow_three_le_of_forall_le minorArcs_subset_arcInterval
            hM0 (hC N)
      _ = C * Real.log 4 * (N : ℝ) ^ 2 * (Real.log N ^ (4 - B / 2) * Real.log N) := by ring
      _ = C * Real.log 4 * (N : ℝ) ^ 2 * Real.log N ^ (5 - B / 2) := by
          rw [← Real.rpow_add_one hL.ne']
          ring_nf
  · have h0 : ∀ α, ‖primeExpSum N α‖ ^ 3 = 0 := fun α ↦ by
      have : primeExpSum N α = 0 := by interval_cases N <;> simp
      simp [this]
    simp_rw [h0, integral_zero]
    positivity

/-- **Minor-arc integral of `S(α)³ e(-Nα)`.** For every real `B` there is `C` such that for
every `N`, `‖∫ α in minorArcs N ((log N)^B), S(α)³ e(-Nα) dα‖ ≤ C N² (log N)^(5 - B / 2)`. -/
theorem exists_norm_setIntegral_primeExpSum_pow_three_mul_le_minorArcs (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖∫ α in minorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤
        C * (N : ℝ) ^ 2 * Real.log N ^ (5 - B / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_norm_primeExpSum_pow_three_le_minorArcs B
  refine ⟨C, hC0, fun N ↦ ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm : ∀ α : ℝ, ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ =
      ‖primeExpSum N α‖ ^ 3 := fun α ↦ by simp [norm_expTwoPiI]
  simp_rw [hnorm]
  exact hC N

end TauCeti
