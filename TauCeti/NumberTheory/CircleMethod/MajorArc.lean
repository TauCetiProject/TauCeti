/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.Arcs
public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum
public import TauCeti.NumberTheory.CircleMethod.SiegelWalfisz
public import TauCeti.NumberTheory.CircleMethod.SingularSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.CircleMethod.SingularIntegral

/-!
# Major-arc approximation and major-arc integral

Near a reduced fraction `a / q` of small denominator `q ≤ (log N)^B`, the exponential sum over
primes `S(α) = ∑_{n=1}^N Λ(n) e(nα)` (`TauCeti.primeExpSum`) is approximated by
`(μ(q) / φ(q)) T(β)`, where `β = α - a / q` and `T(β) = ∑_{n=1}^N e(nβ)` is the geometric sum.
This file proves the major-arc approximation under `TauCeti.SiegelWalfiszBound` and evaluates the
cubic integral `∫_{𝔐} S(α)³ e(-Nα) dα` over the major arcs `TauCeti.majorArcs`.

* `TauCeti.norm_primeExpSum_add_sub_le_of_prefix`: deterministic summation-by-parts transfer from
  a uniform prefix bound on `∑_{n ≤ m} Λ(n) e(a n / q) - (μ(q) / φ(q)) m` (`m ≤ N`) to
  `‖S(a / q + β) - (μ(q) / φ(q)) T(β)‖ ≤ (1 + 2 π |β| N) E`.
* `TauCeti.SiegelWalfiszBound.primeExpSum_majorArc`: under `SiegelWalfiszBound`, for every real
  `A, B`, there is `C ≥ 0` such that for `N ≥ 2`, `1 ≤ q ≤ (log N)^B`, `gcd(a, q) = 1`, and every
  real `β`, `‖S(a / q + β) - (μ(q) / φ(q)) T(β)‖ ≤ C (1 + |β| N) N / (log N)^A`.
* `TauCeti.sum_majorArcIndex_eq_sum_ramanujanSum`: summing `f q * e(-N a / q)` over
  `(q, a) ∈ majorArcIndex Q` groups the reduced numerators into the Ramanujan sum `c_q(N)`.
* `TauCeti.SiegelWalfiszBound.exists_norm_setIntegral_majorArcs_sub_le`: under
  `SiegelWalfiszBound`, for every real `A, B`, there is `C ≥ 0` such that for every `N`,
  `‖∫_{𝔐} S(α)³ e(-Nα) dα - (∑_{q ≤ Q} singularSeriesTerm N q) · N² / 2‖` is at most
  `C N² (1 / (log N)^A + 1 / Q²)` where `Q = (log N)^B`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 26.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §19.4.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
-/

public section

noncomputable section

open Complex Finset MeasureTheory
open scoped Real ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Chebyshev

namespace TauCeti

/-! ### Summation by parts for `S(a / q + β)` -/

private theorem norm_expTwoPiI_sub_one_le (β : ℝ) : ‖expTwoPiI β - 1‖ ≤ 2 * π * |β| := by
  rw [norm_expTwoPiI_sub_one]
  calc 2 * |Real.sin (π * β)|
      ≤ 2 * |π * β| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = 2 * π * |β| := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

private theorem primeExpSum_add_sub_eq_sum_range (N q : ℕ) (a : ℤ) (β : ℝ) :
    primeExpSum N (a / q + β) - (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β) =
      ∑ i ∈ range N, expTwoPiI ((i + 1 : ℕ) * β) •
        ((Λ (i + 1) : ℂ) * expTwoPiI (a * (i + 1 : ℕ) / q) - (μ q : ℂ) / q.totient) := by
  rw [primeExpSum_def, mul_sum, ← sum_sub_distrib, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, add_comm 1 i]
  have hmul : expTwoPiI (((i + 1 : ℕ) : ℝ) * (a / q + β)) =
      expTwoPiI (((i + 1 : ℕ) : ℝ) * β) * expTwoPiI (a * ((i + 1 : ℕ) : ℝ) / q) := by
    rw [← expTwoPiI_add]
    congr 1
    ring
  rw [hmul]
  ring

/-- **Summation-by-parts transfer on a major arc.** If the prefix sums at `a / q` satisfy
`‖∑_{n ≤ m} Λ(n) e(a n / q) - (μ(q) / φ(q)) m‖ ≤ E` for all `m ≤ N`, then for every real `β`,
`‖S(a / q + β) - (μ(q) / φ(q)) ∑_{n=1}^N e(nβ)‖ ≤ (1 + 2 π |β| N) E`. -/
theorem norm_primeExpSum_add_sub_le_of_prefix {N q : ℕ} {a : ℤ} {β E : ℝ}
    (hE : ∀ m ≤ N,
      ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤ E) :
    ‖primeExpSum N (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
      (1 + 2 * π * |β| * N) * E := by
  let c : ℕ → ℂ := fun i ↦
    (Λ (i + 1) : ℂ) * expTwoPiI (a * (i + 1 : ℕ) / q) - (μ q : ℂ) / q.totient
  let w : ℕ → ℂ := fun i ↦ expTwoPiI ((i + 1 : ℕ) * β)
  have hprefix (k : ℕ) (hk : k ≤ N) : ‖∑ i ∈ range k, c i‖ ≤ E := by
    have hIoc : Ioc 0 k = Icc 1 k := by ext n; simp [mem_Ioc, mem_Icc]; omega
    have hsum : ∑ i ∈ range k, c i =
        (∑ n ∈ Ioc 0 k, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * k := by
      simp only [c, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (k : ℂ)]
      congr 1
      rw [hIoc, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact sum_congr rfl fun i _ ↦ by simp [add_comm]
    rw [hsum]
    exact hE k hk
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hprefix 0 (Nat.zero_le N))
  have hvar : ∑ i ∈ range (N - 1), ‖w (i + 1) - w i‖ ≤ (N : ℝ) * (2 * π * |β|) := by
    calc ∑ i ∈ range (N - 1), ‖w (i + 1) - w i‖
        ≤ ∑ _i ∈ range (N - 1), (2 * π * |β|) := by
          refine sum_le_sum fun i _ ↦ ?_
          have hstep : w (i + 1) - w i = w i * (expTwoPiI β - 1) := by
            simp only [w]
            have : (((i + 1 + 1 : ℕ) : ℝ) * β) = ((i + 1 : ℕ) : ℝ) * β + β := by push_cast; ring
            rw [this, expTwoPiI_add]
            ring
          rw [hstep, norm_mul, norm_expTwoPiI, one_mul]
          exact norm_expTwoPiI_sub_one_le β
      _ = ((N - 1 : ℕ) : ℝ) * (2 * π * |β|) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * π * |β|) := by gcongr; exact_mod_cast Nat.sub_le N 1
  rw [primeExpSum_add_sub_eq_sum_range]
  refine (norm_sum_range_smul_le_of_bounded_prefix hprefix).trans ?_
  rw [norm_expTwoPiI]
  calc E * (1 + ∑ i ∈ range (N - 1), ‖w (i + 1) - w i‖)
      ≤ E * (1 + (N : ℝ) * (2 * π * |β|)) := by gcongr
    _ = (1 + 2 * π * |β| * N) * E := by ring

/-! ### The major-arc approximation under `SiegelWalfiszBound` -/

private theorem norm_primeExpSum_le_two_mul (N : ℕ) (α : ℝ) : ‖primeExpSum N α‖ ≤ 2 * N := by
  calc ‖primeExpSum N α‖ ≤ ψ N := norm_primeExpSum_le_psi N α
    _ ≤ N * Real.log 4 := Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg N)
    _ ≤ N * 2 := by gcongr; exact Real.log_four_le_two
    _ = 2 * N := by ring

private theorem norm_moebius_div_totient_le_one (q : ℕ) : ‖(μ q : ℂ) / q.totient‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  calc |(μ q : ℝ)| / q.totient ≤ 1 / 1 := by
        gcongr
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ = 1 := div_one 1

private theorem norm_prefix_trivial_le (m q : ℕ) (a : ℤ) :
    ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
      3 * (m : ℝ) := by
  have hsum : ‖∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)‖ ≤ 2 * (m : ℝ) := by
    calc ‖∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)‖
        ≤ ∑ n ∈ Ioc 0 m, ‖(Λ n : ℂ) * expTwoPiI (a * n / q)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Ioc 0 m, Λ n := sum_congr rfl fun n _ ↦ by
            rw [norm_mul, norm_expTwoPiI, mul_one, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ = ψ m := by rw [Chebyshev.psi, Nat.floor_natCast]
      _ ≤ m * Real.log 4 := Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg m)
      _ ≤ m * 2 := by gcongr; exact Real.log_four_le_two
      _ = 2 * m := by ring
  have hmain : ‖(μ q : ℂ) / q.totient * m‖ ≤ m := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg m) (norm_moebius_div_totient_le_one q)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem norm_prefix_small_m_le {A : ℝ} (hA : 0 < A) {N q m : ℕ} {a : ℤ} (hN : 2 ≤ N)
    (hm : (m : ℝ) ≤ √N) :
    ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
      3 * (2 * A) ^ A * N / Real.log N ^ A := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hLA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hN)) A
  have hpow := log_rpow_le_div_rpow_mul_rpow hN1 (by norm_num : (0 : ℝ) < 1 / 2) hA.le
  rw [show A / (1 / 2 : ℝ) = 2 * A by ring, ← Real.sqrt_eq_rpow] at hpow
  have hsqrt : 3 * √N ≤ 3 * (2 * A) ^ A * N / Real.log N ^ A := by
    rw [le_div_iff₀ hLA]
    calc 3 * √N * Real.log N ^ A ≤ 3 * √N * ((2 * A) ^ A * √N) := by gcongr
      _ = 3 * (2 * A) ^ A * (√N * √N) := by ring
      _ = 3 * (2 * A) ^ A * N := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
  exact (norm_prefix_trivial_le m q a).trans <|
    (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hsqrt

private theorem norm_prefix_large_m_le {C₁ A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC₁ : ∀ (x : ℝ) (q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (B + 1) →
      Int.gcd a q = 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x‖ ≤
          C₁ * x / Real.log x ^ A)
    {N q m : ℕ} {a : ℤ} (hN : 2 ≤ N) (hlogN : 2 ^ (B + 1) ≤ Real.log N) (hq : 1 ≤ q)
    (hqB : (q : ℝ) ≤ Real.log N ^ B) (ha : Int.gcd a q = 1) (hm : √N < (m : ℝ)) (hmN : m ≤ N) :
    ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
      max C₁ 0 * 2 ^ A * N / Real.log N ^ A := by
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hm0 : (0 : ℝ) < m := (Real.sqrt_pos.2 (by positivity)).trans hm
  have hlogm_lo : Real.log N / 2 ≤ Real.log m := by
    have h1 : Real.log √N ≤ Real.log m := Real.log_le_log (Real.sqrt_pos.2 (by positivity)) hm.le
    rwa [Real.log_sqrt (Nat.cast_nonneg N)] at h1
  have h2B : (2 : ℝ) ^ B ≤ Real.log m := by
    have h2B1 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
    linarith
  have hlogm_gt : Real.log 2 < Real.log m := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := Real.one_le_rpow one_le_two hB.le
    linarith [Real.log_two_lt_d9]
  have hm2 : (2 : ℝ) ≤ m := by
    have h := Real.exp_lt_exp.2 hlogm_gt
    rw [Real.exp_log two_pos, Real.exp_log hm0] at h
    exact h.le
  have hlogm0 : 0 < Real.log m := (Real.log_pos one_lt_two).trans hlogm_gt
  have hq_m : (q : ℝ) ≤ Real.log m ^ (B + 1) := by
    calc (q : ℝ) ≤ Real.log N ^ B := hqB
      _ ≤ (2 * Real.log m) ^ B := Real.rpow_le_rpow hL.le (by linarith) hB.le
      _ = (2 : ℝ) ^ B * Real.log m ^ B := Real.mul_rpow zero_le_two hlogm0.le
      _ ≤ Real.log m * Real.log m ^ B := by gcongr
      _ = Real.log m ^ (B + 1) := by rw [Real.rpow_add_one hlogm0.ne', mul_comm]
  have hsw := hC₁ (m : ℝ) q a hm2 hq hq_m ha
  rw [Nat.floor_natCast] at hsw
  have hL2 : 0 < Real.log N / 2 := by positivity
  have hpow_le : (Real.log N / 2) ^ A ≤ Real.log m ^ A :=
    Real.rpow_le_rpow hL2.le hlogm_lo hA.le
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  refine hsw.trans ?_
  calc C₁ * m / Real.log m ^ A
      ≤ max C₁ 0 * N / Real.log m ^ A :=
        div_le_div_of_nonneg_right
          (mul_le_mul (le_max_left C₁ 0) hmN' (Nat.cast_nonneg m) (le_max_right C₁ 0))
          (Real.rpow_nonneg hlogm0.le A)
    _ ≤ max C₁ 0 * N / (Real.log N / 2) ^ A :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL2 A) hpow_le
    _ = max C₁ 0 * 2 ^ A * N / Real.log N ^ A := by
        rw [Real.div_rpow hL.le zero_le_two]
        field_simp

private theorem SiegelWalfiszBound.primeExpSum_majorArc_pos (hSW : SiegelWalfiszBound)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ) (a : ℤ) (β : ℝ),
      2 ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → Int.gcd a q = 1 →
        ‖primeExpSum N (a / q + β) -
            (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
          C * (1 + |β| * N) * N / Real.log N ^ A := by
  obtain ⟨C₁, hC₁⟩ := hSW.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le hA
    (by linarith : 0 < B + 1)
  set C₀ : ℝ := max (3 * ((2 : ℝ) ^ (B + 1)) ^ A) (max (3 * (2 * A) ^ A) (max C₁ 0 * 2 ^ A))
  refine ⟨2 * π * C₀, by positivity, fun N q a β hN hq hqB ha ↦ ?_⟩
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hLA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hL A
  have hpref : ∀ m ≤ N,
      ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
        C₀ * N / Real.log N ^ A := by
    intro m hmN
    rcases lt_or_ge (Real.log N) ((2 : ℝ) ^ (B + 1)) with hsmall | hlarge
    · have hpow : Real.log N ^ A ≤ ((2 : ℝ) ^ (B + 1)) ^ A :=
        Real.rpow_le_rpow hL.le hsmall.le hA.le
      have htriv : 3 * (m : ℝ) ≤ 3 * ((2 : ℝ) ^ (B + 1)) ^ A * N / Real.log N ^ A := by
        rw [le_div_iff₀ hLA]
        calc 3 * (m : ℝ) * Real.log N ^ A ≤ 3 * (N : ℝ) * ((2 : ℝ) ^ (B + 1)) ^ A := by gcongr
          _ = 3 * ((2 : ℝ) ^ (B + 1)) ^ A * N := by ring
      exact (norm_prefix_trivial_le m q a).trans <| htriv.trans <| by
        gcongr; exact le_max_left _ _
    · rcases le_or_gt (m : ℝ) √N with hm | hm
      · exact (norm_prefix_small_m_le hA hN hm).trans <| by
          gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (norm_prefix_large_m_le hA hB hC₁ hN hlarge hq hqB ha hm hmN).trans <| by
          gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  calc ‖primeExpSum N (a / q + β) - (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖
      ≤ (1 + 2 * π * |β| * N) * (C₀ * N / Real.log N ^ A) :=
        norm_primeExpSum_add_sub_le_of_prefix hpref
    _ ≤ (2 * π * (1 + |β| * N)) * (C₀ * N / Real.log N ^ A) := by
        gcongr; nlinarith [show 0 ≤ |β| * N by positivity]
    _ = 2 * π * C₀ * (1 + |β| * N) * N / Real.log N ^ A := by ring

private theorem norm_primeExpSum_two_sub_le (q : ℕ) (a : ℤ) (β : ℝ) :
    ‖primeExpSum 2 (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc (1 : ℕ) 2, expTwoPiI ((n : ℝ) * β)‖ ≤ 6 := by
  have h1 : ‖primeExpSum 2 (a / q + β)‖ ≤ 4 := by
    simpa only [Nat.cast_ofNat] using (norm_primeExpSum_le_two_mul 2 _).trans (by norm_num)
  have h2 : ‖(μ q : ℂ) / q.totient * ∑ n ∈ Icc (1 : ℕ) 2, expTwoPiI ((n : ℝ) * β)‖ ≤ 2 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_div_totient_le_one q)).trans ?_
    simpa using norm_sum_expTwoPiI_le_natCast 2 β
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The major-arc approximation of `S(a / q + β)`.** Under `SiegelWalfiszBound`, for every real
`A` and `B`, there is `C ≥ 0` such that for every `N ≥ 2`, `1 ≤ q ≤ (log N)^B`, `gcd(a, q) = 1`,
and every real `β`,
`‖S(a / q + β) - (μ(q) / φ(q)) ∑_{n=1}^N e(nβ)‖ ≤ C (1 + |β| N) N / (log N)^A`. -/
theorem SiegelWalfiszBound.primeExpSum_majorArc (hSW : SiegelWalfiszBound) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ) (a : ℤ) (β : ℝ),
      2 ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → Int.gcd a q = 1 →
        ‖primeExpSum N (a / q + β) -
            (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
          C * (1 + |β| * N) * N / Real.log N ^ A := by
  set A' : ℝ := max A 1
  set B' : ℝ := max B 1
  obtain ⟨C₁, hC₁0, hC₁⟩ := hSW.primeExpSum_majorArc_pos (A := A') (B := B')
    (lt_of_lt_of_le zero_lt_one (le_max_right A 1)) (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
  refine ⟨max C₁ (3 * Real.log 2 ^ A), le_trans hC₁0 (le_max_left _ _),
    fun N q a β hN hq hqB ha ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hL2 : 0 < Real.log 2 ^ A := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) A
    calc _ ≤ 6 := norm_primeExpSum_two_sub_le q a β
      _ = 3 * Real.log 2 ^ A * 1 * 2 / Real.log 2 ^ A := by field_simp [hL2.ne']; ring
      _ ≤ max C₁ (3 * Real.log 2 ^ A) * (1 + |β| * ((2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) /
            Real.log ((2 : ℕ) : ℝ) ^ A := by
          rw [Nat.cast_ofNat]
          gcongr
          · exact le_max_right _ _
          · linarith [show 0 ≤ |β| * (2 : ℝ) by positivity]
  · have hL1 : 1 ≤ Real.log N :=
      (Real.one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ N))).le
    have hqB' : (q : ℝ) ≤ Real.log N ^ B' :=
      hqB.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left B 1))
    have hLA : Real.log N ^ A ≤ Real.log N ^ A' :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left A 1)
    exact (hC₁ N q a β hN hq hqB' ha).trans <|
      calc C₁ * (1 + |β| * N) * N / Real.log N ^ A'
          ≤ max C₁ (3 * Real.log 2 ^ A) * (1 + |β| * N) * N / Real.log N ^ A' := by
            gcongr; exact le_max_left _ _
        _ ≤ max C₁ (3 * Real.log 2 ^ A) * (1 + |β| * N) * N / Real.log N ^ A :=
            div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL1) A) hLA

/-! ### Grouping the major arcs into Ramanujan sums -/

private theorem expTwoPiI_neg_mul_div_eq_emod {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (N : ℕ) :
    expTwoPiI ((a : ℝ) * (-(N : ℤ) : ℤ) / q) =
      Complex.exp (2 * ↑π * I * ↑(((a % (q : ℤ)).toNat : ℝ) * (-(N : ℤ) : ℤ) / q)) := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hcast : (((a % (q : ℤ)).toNat : ℤ)) = a % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a hq0.ne')
  obtain ⟨k, hk⟩ : ∃ k : ℤ, a = (a % (q : ℤ)).toNat + k * q :=
    ⟨a / q, by rw [hcast, mul_comm]; exact (Int.emod_add_mul_ediv a q).symm⟩
  have harg : (a : ℝ) * (-(N : ℤ) : ℤ) / q =
      (((a % (q : ℤ)).toNat : ℝ) * (-(N : ℤ) : ℤ) / q) + ((k * (-(N : ℤ)) : ℤ) : ℝ) := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hkR : (a : ℝ) = ((a % (q : ℤ)).toNat : ℝ) + (k : ℝ) * q := by exact_mod_cast hk
    rw [hkR]
    push_cast
    field_simp [hqR]
    ring
  rw [harg, expTwoPiI_add_intCast, expTwoPiI_def]

private theorem sum_Icc_expTwoPiI_eq_ramanujanSum {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∑ a ∈ (Icc (1 : ℤ) q).filter (fun a ↦ Int.gcd a q = 1),
        expTwoPiI (-((N : ℝ) * (a / q))) = ramanujanSum q N := by
  have h1 : ∀ a : ℤ, expTwoPiI (-((N : ℝ) * (a / q))) =
      expTwoPiI ((a : ℝ) * (-(N : ℤ) : ℤ) / q) := fun a ↦ by congr 1; push_cast; ring
  simp_rw [h1, ← ramanujanSum_neg q N, ramanujanSum_def]
  refine Finset.sum_nbij' (fun a ↦ (a % (q : ℤ)).toNat)
      (fun b ↦ if b = 0 then (q : ℤ) else (b : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_Icc, mem_range] at ha ⊢
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
    refine ⟨(Int.toNat_lt (Int.emod_nonneg a hq0.ne')).2 (Int.emod_lt_of_pos a hq0), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    have hcast : (((a % (q : ℤ)).toNat : ℤ)) = a % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg a hq0.ne')
    have := Int.gcd_emod a q
    rw [← hcast, Int.gcd_natCast_natCast] at this
    rw [this, ha.2]
  · intro b hb
    simp only [mem_filter, mem_range, mem_Icc] at hb ⊢
    split_ifs with hb0
    · subst hb0
      have hq1 : q = 1 := by simpa using hb.2
      exact ⟨⟨by exact_mod_cast hq, le_rfl⟩, by simp [hq1]⟩
    · exact ⟨⟨by omega, by omega⟩, by rw [Int.gcd_natCast_natCast, Nat.gcd_comm]; exact hb.2⟩
  · intro a ha
    simp only [mem_filter, mem_Icc] at ha
    rcases eq_or_lt_of_le ha.1.2 with rfl | hlt
    · simp
    · have hmod : a % (q : ℤ) = a := Int.emod_eq_of_lt (by omega) hlt
      rw [hmod]
      have hne : a.toNat ≠ 0 := by omega
      simp [hne, Int.toNat_of_nonneg (by omega : 0 ≤ a)]
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    split_ifs with hb0
    · simp [hb0]
    · have hmod : (b : ℤ) % (q : ℤ) = (b : ℤ) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb.1)
      simp [hmod]
  · intro a _
    exact expTwoPiI_neg_mul_div_eq_emod hq a N

/-- Grouping `majorArcIndex Q` by denominator `q` turns the sum of `f q * e(-N a / q)` over
reduced fractions `a / q` (`1 ≤ a ≤ q ≤ Q`) into `∑_{1 ≤ q ≤ Q} f q * c_q(N)`. -/
theorem sum_majorArcIndex_eq_sum_ramanujanSum (Q : ℝ) (N : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ majorArcIndex Q, f p.1 * expTwoPiI (-((N : ℝ) * (p.2 / p.1))) =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, f q * ramanujanSum q N := by
  let e : (Σ _q : ℕ, ℤ) ↪ ℕ × ℤ :=
    ⟨fun p ↦ (p.1, p.2), fun p₁ p₂ h ↦ by cases p₁; cases p₂; cases h; rfl⟩
  have hbij : majorArcIndex Q =
      ((Icc 1 ⌊Q⌋₊).sigma (fun q ↦ (Icc (1 : ℤ) q).filter (fun a ↦ Int.gcd a q = 1))).map e := by
    ext ⟨q, a⟩
    simp only [mem_majorArcIndex, mem_map, mem_sigma, mem_Icc, mem_filter, Sigma.exists]
    constructor
    · rintro ⟨hq1, hqQ, ha1, haq, hgcd⟩
      exact ⟨q, a, ⟨⟨hq1, (Nat.le_floor_iff' (by omega)).2 hqQ⟩, ⟨ha1, haq⟩, hgcd⟩, rfl⟩
    · rintro ⟨q', a', ⟨⟨hq1, hqQ⟩, ⟨ha1, haq⟩, hgcd⟩, h⟩
      dsimp only [e] at h
      cases h
      exact ⟨hq1, (Nat.le_floor_iff' (by omega : q' ≠ 0)).1 hqQ, ha1, haq, hgcd⟩
  rw [hbij, sum_map, sum_sigma]
  refine sum_congr rfl fun q hq ↦ ?_
  change ∑ a ∈ (Icc (1 : ℤ) q).filter (fun a ↦ Int.gcd a q = 1),
      f q * expTwoPiI (-((N : ℝ) * (a / q))) = f q * ramanujanSum q N
  rw [← mul_sum, sum_Icc_expTwoPiI_eq_ramanujanSum (mem_Icc.1 hq).1 N]

private theorem moebius_pow_three (q : ℕ) : (μ q : ℂ) ^ 3 = (μ q : ℂ) := by
  have h := abs_le.1 (ArithmeticFunction.abs_moebius_le_one (n := q))
  have h1 : -1 ≤ μ q := h.1
  have h2 : μ q ≤ 1 := h.2
  have hz : (μ q : ℤ) ^ 3 = μ q := by interval_cases (μ q) <;> norm_num
  exact_mod_cast hz

private theorem card_majorArcIndex_le_sq (Q : ℝ) :
    ((majorArcIndex Q).card : ℝ) ≤ (⌊Q⌋₊ : ℝ) ^ 2 := by
  have hsub : majorArcIndex Q ⊆ Icc 1 ⌊Q⌋₊ ×ˢ Icc (1 : ℤ) ⌊Q⌋₊ := by
    intro ⟨q, a⟩ hp
    obtain ⟨hq1, hqQ, ha1, haq, -⟩ := mem_majorArcIndex.1 hp
    have hqfl : q ≤ ⌊Q⌋₊ := (Nat.le_floor_iff' (by omega)).2 hqQ
    exact mem_product.2 ⟨mem_Icc.2 ⟨hq1, hqfl⟩, mem_Icc.2 ⟨ha1, haq.trans (by exact_mod_cast hqfl)⟩⟩
  have hcard : (majorArcIndex Q).card ≤ ⌊Q⌋₊ * ⌊Q⌋₊ := by
    refine (card_le_card hsub).trans ?_
    rw [card_product, Nat.card_Icc, Int.card_Icc]
    have h1 : ⌊Q⌋₊ + 1 - 1 = ⌊Q⌋₊ := by omega
    have h2 : ((⌊Q⌋₊ : ℤ) + 1 - 1).toNat = ⌊Q⌋₊ := by omega
    rw [h1, h2]
  calc ((majorArcIndex Q).card : ℝ) ≤ ((⌊Q⌋₊ * ⌊Q⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (⌊Q⌋₊ : ℝ) ^ 2 := by push_cast; ring

private theorem majorArcs_eq_biUnion (N : ℕ) (Q : ℝ) :
    majorArcs N Q = ⋃ p ∈ majorArcIndex Q, majorArc N Q p.1 p.2 := by
  ext α
  simp only [mem_majorArcs, Set.mem_iUnion, exists_prop]

/-! ### The major-arc cubic integral -/

private theorem norm_cube_sub_cube_le {N q : ℕ} {a : ℤ} {β E : ℝ}
    (hE : ‖primeExpSum N (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖primeExpSum N (a / q + β) ^ 3 -
        ((μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3‖ ≤
      7 * (N : ℝ) ^ 2 * E := by
  set x := primeExpSum N (a / q + β)
  set y := (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)
  have hx : ‖x‖ ≤ 2 * N := norm_primeExpSum_le_two_mul N _
  have hy : ‖y‖ ≤ N := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_div_totient_le_one q)).trans
      (norm_sum_expTwoPiI_le_natCast N β)
  have hfac : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have hquad : ‖x ^ 2 + x * y + y ^ 2‖ ≤ 7 * (N : ℝ) ^ 2 := by
    have h1 : ‖x ^ 2‖ ≤ 4 * (N : ℝ) ^ 2 := by rw [norm_pow]; nlinarith [norm_nonneg x]
    have h2 : ‖x * y‖ ≤ 2 * (N : ℝ) ^ 2 := by
      rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]
    have h3 : ‖y ^ 2‖ ≤ (N : ℝ) ^ 2 := by rw [norm_pow]; nlinarith [norm_nonneg y]
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
  rw [hfac, norm_mul]
  calc ‖x - y‖ * ‖x ^ 2 + x * y + y ^ 2‖ ≤ E * (7 * (N : ℝ) ^ 2) :=
        mul_le_mul hE hquad (norm_nonneg _) ((norm_nonneg _).trans hE)
    _ = 7 * (N : ℝ) ^ 2 * E := by ring

private theorem setIntegral_majorArc_eq_mul_intervalIntegral {N q : ℕ} {Q : ℝ} {a : ℤ}
    (hQ : 0 < Q) (hN2 : 2 * Q ^ 2 ≤ N) (hp : (q, a) ∈ majorArcIndex Q) :
    ∫ α in majorArc N Q q a, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) =
      expTwoPiI (-((N : ℝ) * (a / q))) *
        ∫ β in -(Q / N)..Q / N,
          primeExpSum N (a / q + β) ^ 3 * expTwoPiI (-(N * β)) := by
  have hQN : 0 ≤ Q / N := by positivity
  have hlo : (a : ℝ) / q - Q / N = (a : ℝ) / q + -(Q / N) := by ring
  rw [majorArc_eq_Icc hN2 hp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - Q / N ≤ a / q + Q / N),
    hlo, ← intervalIntegral.integral_comp_add_left
      (fun α ↦ primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) ((a : ℝ) / q),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  have hexp : expTwoPiI (-((N : ℝ) * (a / q + β))) =
      expTwoPiI (-((N : ℝ) * (a / q))) * expTwoPiI (-(N * β)) := by
    rw [← expTwoPiI_add]
    congr 1
    ring
  rw [hexp]
  ring

private theorem norm_majorArc_replace_le {N q : ℕ} {Q E : ℝ} {a : ℤ}
    (hQ : 0 < Q) (hN : 1 ≤ N)
    (hE : ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖(∫ β in -(Q / N)..Q / N, primeExpSum N (a / q + β) ^ 3 * expTwoPiI (-(N * β))) -
        ((μ q : ℂ) / q.totient) ^ 3 *
          ∫ β in -(Q / N)..Q / N,
            (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))‖ ≤
      14 * Q * N * E := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hQN : 0 ≤ Q / N := by positivity
  have hcont1 : Continuous fun β : ℝ ↦
      primeExpSum N (a / q + β) ^ 3 * expTwoPiI (-(N * β)) := by fun_prop
  have hcont2 : Continuous fun β : ℝ ↦
      ((μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 *
        expTwoPiI (-(N * β)) := by fun_prop
  rw [← intervalIntegral.integral_const_mul]
  have hmul : ∀ β : ℝ,
      ((μ q : ℂ) / q.totient) ^ 3 *
        ((∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) =
      ((μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 *
        expTwoPiI (-(N * β)) := fun β ↦ by ring
  simp_rw [hmul]
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
    (hcont2.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 7 * (N : ℝ) ^ 2 * E)
    fun β hβ ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith)] at hβ
    have hβabs : |β| ≤ Q / N := abs_le.2 ⟨hβ.1.le, hβ.2⟩
    rw [← sub_mul, norm_mul, norm_expTwoPiI, mul_one]
    exact norm_cube_sub_cube_le (hE β hβabs)
  · rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
    have hcalc : 7 * (N : ℝ) ^ 2 * E * (Q / N + Q / N) = 14 * Q * N * E := by
      field_simp [hN0.ne']
      ring
    exact hcalc.le

private theorem norm_trunc_singularIntegral_sub_half_sq_le {N : ℕ} {Q : ℝ}
    (hQ : 1 ≤ Q) (hN : 2 * Q ^ 3 < N) :
    ‖(∫ β in -(Q / N)..Q / N,
        (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) -
      (N : ℂ) ^ 2 / 2‖ ≤ (N : ℝ) ^ 2 / Q ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hQ2 : 2 * Q ^ 2 < N := by nlinarith [pow_pos hQ0 2]
  have hQN : 2 * Q ≤ N := by nlinarith
  have h1 := norm_integral_sum_expTwoPiI_pow_three_mul_sub_le hQ0 hQN
  have h2 : ‖((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2‖ ≤ 3 / 2 * (N : ℝ) := by
    have heq : ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2 =
        -((3 * (N : ℝ) - 2 : ℝ) : ℂ) / 2 := by push_cast; ring
    rw [heq, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [pow_pos hQ0 3]), Complex.norm_ofNat]
    linarith
  have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 / (2 * Q ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < N by linarith [pow_pos hQ0 3]]
  have htri := norm_add_le
    ((∫ β in -(Q / N)..Q / N,
        (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) -
      ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2)
    (((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2)
  rw [sub_add_sub_cancel] at htri
  refine htri.trans ?_
  calc _ ≤ (N : ℝ) ^ 2 / (8 * Q ^ 2) + 3 / 2 * (N : ℝ) := add_le_add h1 h2
    _ ≤ (N : ℝ) ^ 2 / (8 * Q ^ 2) + 3 / 2 * ((N : ℝ) ^ 2 / (2 * Q ^ 2)) := by gcongr
    _ = 7 / 8 * ((N : ℝ) ^ 2 / Q ^ 2) := by ring
    _ ≤ (N : ℝ) ^ 2 / Q ^ 2 := by linarith [show (0 : ℝ) ≤ (N : ℝ) ^ 2 / Q ^ 2 by positivity]

private theorem setIntegral_majorArcs_eq_sum {N : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (hN : 2 * Q ^ 3 < N) :
    ∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) =
      ∑ p ∈ majorArcIndex Q,
        expTwoPiI (-((N : ℝ) * (p.2 / p.1))) *
          ∫ β in -(Q / N)..Q / N, primeExpSum N (p.2 / p.1 + β) ^ 3 * expTwoPiI (-(N * β)) := by
  have hQ0 : 0 < Q := by linarith
  have hN2 : 2 * Q ^ 2 ≤ N := by nlinarith [pow_pos hQ0 2]
  have hcont : Continuous fun α : ℝ ↦ primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) := by fun_prop
  have hint : ∀ p ∈ majorArcIndex Q,
      IntegrableOn (fun α : ℝ ↦ primeExpSum N α ^ 3 * expTwoPiI (-(N * α)))
        (majorArc N Q p.1 p.2) := fun p _ ↦ by
    have hsub : majorArc N Q p.1 p.2 ⊆ Set.Icc (Q / N) (1 + Q / N) := by
      rw [← arcInterval_eq_Icc]; exact majorArc_subset_arcInterval _ _
    exact hcont.integrableOn_Icc.mono_set hsub
  rw [majorArcs_eq_biUnion, integral_biUnion_finset _ (fun p _ ↦ measurableSet_majorArc p.1 p.2)
    (pairwiseDisjoint_majorArc hN) hint]
  exact sum_congr rfl fun p hp ↦ setIntegral_majorArc_eq_mul_intervalIntegral hQ0 hN2 hp

private theorem sum_majorArcIndex_mainTerm_eq (N : ℕ) (Q : ℝ) (z : ℂ) :
    ∑ p ∈ majorArcIndex Q,
      expTwoPiI (-((N : ℝ) * (p.2 / p.1))) * (((μ p.1 : ℂ) / p.1.totient) ^ 3 * z) =
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * z := by
  have hrw : ∀ p : ℕ × ℤ,
      expTwoPiI (-((N : ℝ) * (p.2 / p.1))) * (((μ p.1 : ℂ) / p.1.totient) ^ 3 * z) =
      (((μ p.1 : ℂ) / p.1.totient) ^ 3 * expTwoPiI (-((N : ℝ) * (p.2 / p.1)))) * z :=
    fun _ ↦ by ring
  simp_rw [hrw, ← sum_mul]
  rw [sum_majorArcIndex_eq_sum_ramanujanSum Q N (fun q ↦ ((μ q : ℂ) / q.totient) ^ 3)]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  rw [ofReal_singularSeriesTerm, div_pow, moebius_pow_three]

private theorem norm_setIntegral_majorArcs_sub_le {N : ℕ} {Q E : ℝ} (hQ : 1 ≤ Q)
    (hN : 2 * Q ^ 3 < N) (hE0 : 0 ≤ E)
    (hE : ∀ p ∈ majorArcIndex Q, ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (p.2 / p.1 + β) -
        (μ p.1 : ℂ) / p.1.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      14 * Q ^ 3 * N * E +
        ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ * ((N : ℝ) ^ 2 / Q ^ 2) := by
  have hQ0 : 0 < Q := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := by linarith [one_le_pow₀ hQ (n := 3)]
    exact_mod_cast this.le
  set I_sing : ℂ := ∫ β in -(Q / N)..Q / N,
    (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))
  have herr1 : ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing‖ ≤ 14 * Q ^ 3 * N * E := by
    rw [setIntegral_majorArcs_eq_sum hQ hN, ← sum_majorArcIndex_mainTerm_eq, ← sum_sub_distrib]
    calc _ ≤ ∑ p ∈ majorArcIndex Q, 14 * Q * N * E := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
          rw [← mul_sub, norm_mul, norm_expTwoPiI, one_mul]
          exact norm_majorArc_replace_le hQ0 hN1 (hE p hp)
      _ = ((majorArcIndex Q).card : ℝ) * (14 * Q * N * E) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (⌊Q⌋₊ : ℝ) ^ 2 * (14 * Q * N * E) := by gcongr; exact card_majorArcIndex_le_sq Q
      _ ≤ Q ^ 2 * (14 * Q * N * E) := by gcongr; exact Nat.floor_le hQ0.le
      _ = 14 * Q ^ 3 * N * E := by ring
  have herr2 : ‖(∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ * ((N : ℝ) ^ 2 / Q ^ 2) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_trunc_singularIntegral_sub_half_sq_le hQ hN)
      (norm_nonneg _)
  have htri := norm_add_le
    ((∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing)
    ((∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2))
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add herr1 herr2)

private theorem exists_norm_sum_singularSeriesTerm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℤ) (Q : ℝ),
      ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_singularSeries_le
  obtain ⟨C₂, hC₂⟩ := exists_abs_sum_singularSeriesTerm_sub_le
  refine ⟨max C₁ 0 + max C₂ 0, by positivity, fun N Q ↦ ?_⟩
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge Q 1 with hQ1 | hQ1
  · rw [Nat.floor_eq_zero.2 hQ1, Icc_eq_empty (by decide : ¬1 ≤ 0), sum_empty, abs_zero]
    positivity
  · have hQ0 : 0 < Q := by linarith
    have h1 := hC₁ N
    have h2 := (hC₂ N Q hQ0).trans <|
      div_le_self (le_trans (abs_nonneg _) (hC₂ N 1 one_pos) |>.trans_eq (by simp))
        (Real.one_le_sqrt.2 hQ1)
    have htri := abs_add_le (∑ q ∈ Icc 1 ⌊Q⌋₊, singularSeriesTerm N q - singularSeries N)
      (singularSeries N)
    rw [sub_add_cancel] at htri
    linarith [le_max_left C₁ 0, le_max_left C₂ 0]

private theorem norm_primeExpSum_cube_mul_le (N : ℕ) (α : ℝ) :
    ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 8 * (N : ℝ) ^ 3 := by
  rw [norm_mul, norm_pow, norm_expTwoPiI, mul_one]
  calc ‖primeExpSum N α‖ ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := by gcongr; exact norm_primeExpSum_le_two_mul N α
    _ = 8 * (N : ℝ) ^ 3 := by ring

private theorem norm_majorArcs_trivial_le (N : ℕ) (Q : ℝ) :
    ‖∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 8 * (N : ℝ) ^ 3 := by
  have hcont : Continuous fun α : ℝ ↦ ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ := by fun_prop
  have hsub : majorArcs N Q ⊆ Set.Icc (Q / N) (1 + Q / N) := by
    rw [← arcInterval_eq_Icc]; exact majorArcs_subset_arcInterval
  calc ‖∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖
      ≤ ∫ α in majorArcs N Q, ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ α in Set.Icc (Q / N) (1 + Q / N), ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ :=
        setIntegral_mono_set hcont.integrableOn_Icc (ae_of_all _ fun _ ↦ norm_nonneg _)
          (ae_of_all _ hsub)
    _ ≤ ∫ _α in Set.Icc (Q / N) (1 + Q / N), (8 * (N : ℝ) ^ 3) :=
        setIntegral_mono_on hcont.integrableOn_Icc integrableOn_const measurableSet_Icc
          fun α _ ↦ norm_primeExpSum_cube_mul_le N α
    _ = 8 * (N : ℝ) ^ 3 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : Q / N ≤ 1 + Q / N)]
        simp

private theorem majorArcs_zero_of_lt_one (N : ℕ) {Q : ℝ} (hQ : Q < 1) :
    (∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2) = 0 := by
  have hfl : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.2 hQ
  have hidx : majorArcIndex Q = ∅ := by
    ext p
    simp only [mem_majorArcIndex, notMem_empty, iff_false]
    rintro ⟨hq1, hqQ, -⟩
    linarith [show (1 : ℝ) ≤ p.1 by exact_mod_cast hq1]
  have hM : majorArcs N Q = ∅ := by
    rw [majorArcs_eq_biUnion, hidx]
    simp
  simp [hM, hfl]

private theorem norm_majorArcs_one_le {N : ℕ} (hN : 3 ≤ N) :
    ‖∫ α in majorArcs N 1, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 16 * (N : ℝ) ^ 2 := by
  have heq : majorArcs N 1 = majorArc N 1 1 1 := by
    have hidx : majorArcIndex 1 = {(1, 1)} := by
      ext ⟨q, a⟩
      simp only [mem_majorArcIndex, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hq1, hq, ha1, haq, -⟩
        have hq' : q ≤ 1 := by exact_mod_cast hq
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨le_rfl, by norm_num, le_rfl, le_rfl, by decide⟩
    rw [majorArcs_eq_biUnion, hidx]
    simp
  have hN2 : 2 * (1 : ℝ) ^ 2 ≤ (N : ℝ) := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hIcc : majorArc N 1 1 1 = Set.Icc ((1 : ℝ) - 1 / N) ((1 : ℝ) + 1 / N) := by
    simpa only [Int.cast_one, Nat.cast_one, div_one] using
      majorArc_eq_Icc (N := N) (Q := 1) hN2
        (mem_majorArcIndex.2 ⟨le_rfl, by norm_num, le_rfl, le_rfl, by decide⟩)
  have hcont : Continuous fun α : ℝ ↦ ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ := by fun_prop
  rw [heq, hIcc]
  calc _ ≤ ∫ α in Set.Icc ((1 : ℝ) - 1 / N) (1 + 1 / N),
        ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _α in Set.Icc ((1 : ℝ) - 1 / N) (1 + 1 / N), (8 * (N : ℝ) ^ 3) :=
        setIntegral_mono_on hcont.integrableOn_Icc integrableOn_const measurableSet_Icc
          fun α _ ↦ norm_primeExpSum_cube_mul_le N α
    _ = 16 * (N : ℝ) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le
          (by linarith [show (0 : ℝ) ≤ 1 / N by positivity]), smul_eq_mul]
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp [hN0]
        ring

private theorem norm_majorArcs_two_nonpos_le (A B : ℝ) {C_S : ℝ} (hCS0 : 0 ≤ C_S)
    (hCS : ∀ (N : ℤ) (Q : ℝ), ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ ≤ C_S) :
    ‖(∫ α in majorArcs 2 (Real.log ((2 : ℕ) : ℝ) ^ B),
        primeExpSum 2 α ^ 3 * expTwoPiI (-(((2 : ℕ) : ℝ) * α))) -
      (∑ q ∈ Icc 1 ⌊Real.log ((2 : ℕ) : ℝ) ^ B⌋₊, (singularSeriesTerm (2 : ℕ) q : ℂ)) *
        (((2 : ℕ) : ℂ) ^ 2 / 2)‖ ≤
      max (17 + C_S) ((16 + C_S) * (Real.log 2 ^ B) ^ 2) * ((2 : ℕ) : ℝ) ^ 2 *
        (1 / Real.log ((2 : ℕ) : ℝ) ^ A + 1 / (Real.log ((2 : ℕ) : ℝ) ^ B) ^ 2) := by
  have hQ2 : 0 < (Real.log 2 ^ B) ^ 2 := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  set C₂ : ℝ := (16 + C_S) * (Real.log 2 ^ B) ^ 2
  have h1 : ‖∫ α in majorArcs 2 (Real.log 2 ^ B),
      primeExpSum 2 α ^ 3 * expTwoPiI (-(2 * α))‖ ≤ 16 * (2 : ℝ) ^ 2 := by
    have htriv := norm_majorArcs_trivial_le 2 (Real.log 2 ^ B)
    simpa only [Nat.cast_ofNat] using htriv.trans (by norm_num)
  have h2 : ‖(∑ q ∈ Icc 1 ⌊Real.log 2 ^ B⌋₊, (singularSeriesTerm 2 q : ℂ)) *
      ((2 : ℂ) ^ 2 / 2)‖ ≤ C_S * (2 : ℝ) ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
    nlinarith [hCS 2 (Real.log 2 ^ B), hCS0]
  have hLHS : ‖(∫ α in majorArcs 2 (Real.log 2 ^ B),
      primeExpSum 2 α ^ 3 * expTwoPiI (-(2 * α))) -
      (∑ q ∈ Icc 1 ⌊Real.log 2 ^ B⌋₊, (singularSeriesTerm 2 q : ℂ)) * ((2 : ℂ) ^ 2 / 2)‖ ≤
      (16 + C_S) * (2 : ℝ) ^ 2 := (norm_sub_le _ _).trans (by linarith)
  simp only [Nat.cast_ofNat]
  calc _ ≤ (16 + C_S) * (2 : ℝ) ^ 2 := hLHS
    _ = C₂ * (2 : ℝ) ^ 2 * (1 / (Real.log 2 ^ B) ^ 2) := by
        simp only [C₂]; field_simp [hQ2.ne']
    _ ≤ max (17 + C_S) C₂ * (2 : ℝ) ^ 2 *
          (1 / Real.log 2 ^ A + 1 / (Real.log 2 ^ B) ^ 2) := by
        gcongr
        · exact le_max_right _ _
        · linarith [show 0 ≤ 1 / Real.log 2 ^ A by positivity]

private theorem exists_norm_setIntegral_majorArcs_sub_le_nonpos (A : ℝ) {B : ℝ} (hB : B ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(∫ α in majorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
        C * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  obtain ⟨C_S, hCS0, hCS⟩ := exists_norm_sum_singularSeriesTerm_le
  set C₂ : ℝ := (16 + C_S) * (Real.log 2 ^ B) ^ 2
  refine ⟨max (17 + C_S) C₂, by positivity, fun N ↦ ?_⟩
  rcases Nat.lt_or_ge N 3 with hN3 | hN3
  · interval_cases N
    · simp
    · rcases eq_or_lt_of_le hB with rfl | hBneg
      · have h0 : primeExpSum 1 = fun _ ↦ 0 := funext primeExpSum_one_left
        have hQ : Real.log ((1 : ℕ) : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
        rw [hQ]
        simp only [h0, zero_pow (by decide : 3 ≠ 0), zero_mul, integral_zero, zero_sub, norm_neg,
          Nat.floor_one, Icc_self, sum_singleton, Nat.cast_one, singularSeriesTerm_one_right,
          Complex.ofReal_one, one_mul, one_pow, norm_div, norm_one, Complex.norm_ofNat, div_one]
        have hpos : 0 ≤ 1 / Real.log 1 ^ A := by positivity
        nlinarith [le_max_left (17 + C_S) C₂, hCS0]
      · have hQ : Real.log ((1 : ℕ) : ℝ) ^ B = 0 := by
          rw [Nat.cast_one, Real.log_one, Real.zero_rpow hBneg.ne]
        rw [hQ, majorArcs_zero_of_lt_one 1 zero_lt_one, norm_zero]
        positivity
    · exact norm_majorArcs_two_nonpos_le A B hCS0 hCS
  · have hL1 : 1 < Real.log N := Real.one_lt_log_of_three_le (by exact_mod_cast hN3)
    rcases eq_or_lt_of_le hB with rfl | hBneg
    · simp only [Real.rpow_zero, Nat.floor_one, Icc_self, sum_singleton,
        singularSeriesTerm_one_right, Complex.ofReal_one, one_mul, one_pow, div_one]
      have htri := norm_sub_le
        (∫ α in majorArcs N 1, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) ((N : ℂ) ^ 2 / 2)
      have h2 : ‖(N : ℂ) ^ 2 / 2‖ = (N : ℝ) ^ 2 / 2 := by
        rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
      calc _ ≤ 16 * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 / 2 :=
            htri.trans (by linarith [norm_majorArcs_one_le hN3, h2])
        _ ≤ max (17 + C_S) C₂ * (N : ℝ) ^ 2 * 1 := by
            nlinarith [le_max_left (17 + C_S) C₂, hCS0,
              show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity]
        _ ≤ max (17 + C_S) C₂ * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1) := by
            gcongr; linarith [show 0 ≤ 1 / Real.log N ^ A by positivity]
    · rw [majorArcs_zero_of_lt_one N (Real.rpow_lt_one_of_one_lt_of_neg hL1 hBneg), norm_zero]
      positivity

private theorem norm_majorArcs_large_pos_le {A B C₁ C_S : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ (N q : ℕ) (a : ℤ) (β : ℝ),
      2 ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → Int.gcd a q = 1 →
        ‖primeExpSum N (a / q + β) -
            (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
          C₁ * (1 + |β| * N) * N / Real.log N ^ (max A 0 + 4 * B))
    (hCS : ∀ (N : ℤ) (Q : ℝ), ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ ≤ C_S)
    {N : ℕ} (hN3 : 3 ≤ N) (hL1 : 1 ≤ Real.log N)
    (hQ1 : 1 ≤ Real.log N ^ B) (hlarge : 2 * (Real.log N ^ B) ^ 3 < (N : ℝ)) :
    ‖(∫ α in majorArcs N (Real.log N ^ B),
        primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      max (28 * C₁) C_S * (N : ℝ) ^ 2 *
        (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  have hL : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL1
  set Q : ℝ := Real.log N ^ B
  set E : ℝ := C₁ * (2 * Q) * N / Real.log N ^ (max A 0 + 4 * B)
  have hE : ∀ p ∈ majorArcIndex Q, ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (p.2 / p.1 + β) -
        (μ p.1 : ℂ) / p.1.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E := by
    intro p hp β hβ
    obtain ⟨hq1, hqQ, -, -, hgcd⟩ := mem_majorArcIndex.1 hp
    have hβN : |β| * N ≤ Q := by
      have := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg N)
      rwa [div_mul_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)] at this
    refine (hC₁ N p.1 p.2 β (by omega) hq1 hqQ hgcd).trans ?_
    dsimp only [E]
    gcongr
    linarith
  have hQ4 : Q ^ 4 = Real.log N ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; ring
  have hterm1 : 14 * Q ^ 3 * N * E ≤ 28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ A) := by
    have hLA : Real.log N ^ A ≤ Real.log N ^ (max A 0) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left A 0)
    calc 14 * Q ^ 3 * N * E
        = 28 * C₁ * (N : ℝ) ^ 2 * (Q ^ 4 / Real.log N ^ (max A 0 + 4 * B)) := by
          simp only [E]; ring
      _ = 28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ (max A 0)) := by
          rw [hQ4, Real.rpow_add hL]
          have h4 : Real.log N ^ (4 * B) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
          field_simp [h4]
      _ ≤ 28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ A) := by gcongr
  have hmain := norm_setIntegral_majorArcs_sub_le hQ1 hlarge (by positivity) hE
  have hApos : 0 ≤ (N : ℝ) ^ 2 * (1 / Real.log N ^ A) := by positivity
  have hQpos : 0 ≤ (N : ℝ) ^ 2 / Q ^ 2 := by positivity
  calc _ ≤ 28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ A) + C_S * ((N : ℝ) ^ 2 / Q ^ 2) :=
        hmain.trans (add_le_add hterm1 (mul_le_mul_of_nonneg_right (hCS N Q) hQpos))
    _ ≤ max (28 * C₁) C_S * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / Q ^ 2) := by
        have : max (28 * C₁) C_S * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / Q ^ 2) =
            max (28 * C₁) C_S * ((N : ℝ) ^ 2 * (1 / Real.log N ^ A)) +
              max (28 * C₁) C_S * ((N : ℝ) ^ 2 / Q ^ 2) := by ring
        rw [this]
        nlinarith [le_max_left (28 * C₁) C_S, le_max_right (28 * C₁) C_S]

private theorem norm_majorArcs_small_pos_le {A B C_S : ℝ} (hB : 0 < B) (hCS0 : 0 ≤ C_S)
    (hCS : ∀ (N : ℤ) (Q : ℝ), ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ ≤ C_S)
    {N : ℕ} (hN3 : 3 ≤ N) (hL : 0 < Real.log N)
    (hsmall : (N : ℝ) ≤ 2 * (Real.log N ^ B) ^ 3) :
    let N₀ : ℝ := max 3 (4 * ((6 * B) ^ (3 * B)) ^ 2)
    ‖(∫ α in majorArcs N (Real.log N ^ B),
        primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      (8 * N₀ + C_S) * (Real.log N₀ ^ B) ^ 2 * (N : ℝ) ^ 2 *
        (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  intro N₀
  set K : ℝ := (6 * B) ^ (3 * B)
  set Q : ℝ := Real.log N ^ B
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNle : (N : ℝ) ≤ N₀ := by
    have h3B : Q ^ 3 = Real.log N ^ (3 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; ring
    have hpow := log_rpow_le_div_rpow_mul_rpow hN1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 0 ≤ 3 * B)
    rw [show 3 * B / (1 / 2 : ℝ) = 6 * B by ring, ← Real.sqrt_eq_rpow] at hpow
    have hsqrtN : √(N : ℝ) ≤ 2 * K := by
      have hsq : √(N : ℝ) * √(N : ℝ) ≤ (2 * K) * √(N : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
        calc (N : ℝ) ≤ 2 * Q ^ 3 := hsmall
          _ = 2 * Real.log N ^ (3 * B) := by rw [h3B]
          _ ≤ 2 * (K * √(N : ℝ)) := by gcongr
          _ = 2 * K * √(N : ℝ) := by ring
      exact le_of_mul_le_mul_right hsq (Real.sqrt_pos.2 (by positivity))
    calc (N : ℝ) = √(N : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
      _ ≤ (2 * K) ^ 2 := by gcongr
      _ = 4 * K ^ 2 := by ring
      _ ≤ N₀ := le_max_right 3 _
  have hQle : Q ≤ Real.log N₀ ^ B :=
    Real.rpow_le_rpow hL.le (Real.log_le_log (by positivity) hNle) hB.le
  have h1 : ‖∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤
      8 * N₀ * (N : ℝ) ^ 2 := by
    refine (norm_majorArcs_trivial_le N Q).trans ?_
    calc 8 * (N : ℝ) ^ 3 = 8 * N * (N : ℝ) ^ 2 := by ring
      _ ≤ 8 * N₀ * (N : ℝ) ^ 2 := by gcongr
  have h2 : ‖(∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      C_S * (N : ℝ) ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    nlinarith [hCS N Q, hCS0]
  have hQpos : 0 < Real.log N₀ ^ B := by
    have : 0 < Real.log N₀ := lt_of_lt_of_le hL (Real.log_le_log (by positivity) hNle)
    positivity
  have hinv : 1 / (Real.log N₀ ^ B) ^ 2 ≤ 1 / Q ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  calc _ ≤ (8 * N₀ + C_S) * (N : ℝ) ^ 2 := (norm_sub_le _ _).trans (by linarith)
    _ = (8 * N₀ + C_S) * (Real.log N₀ ^ B) ^ 2 * (N : ℝ) ^ 2 * (1 / (Real.log N₀ ^ B) ^ 2) := by
        field_simp [hQpos.ne']
    _ ≤ (8 * N₀ + C_S) * (Real.log N₀ ^ B) ^ 2 * (N : ℝ) ^ 2 *
          (1 / Real.log N ^ A + 1 / Q ^ 2) := by
        gcongr
        linarith [show 0 ≤ 1 / Real.log N ^ A by positivity]

private theorem SiegelWalfiszBound.exists_norm_setIntegral_majorArcs_sub_le_pos
    (hSW : SiegelWalfiszBound) (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(∫ α in majorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
        C * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hSW.primeExpSum_majorArc (max A 0 + 4 * B) B
  obtain ⟨C_S, hCS0, hCS⟩ := exists_norm_sum_singularSeriesTerm_le
  set N₀ : ℝ := max 3 (4 * ((6 * B) ^ (3 * B)) ^ 2)
  set C_big : ℝ := max (28 * C₁) C_S
  set C_small : ℝ := (8 * N₀ + C_S) * (Real.log N₀ ^ B) ^ 2
  refine ⟨max C_big C_small, by positivity, fun N ↦ ?_⟩
  rcases lt_or_ge (Real.log N ^ B) 1 with hQ1 | hQ1
  · rw [majorArcs_zero_of_lt_one N hQ1, norm_zero]
    positivity
  · have hN3 : 3 ≤ N := by
      by_contra hlt
      have hNle : N ≤ 2 := by omega
      have hQlt : Real.log N ^ B < 1 := by
        interval_cases N
        · simp [Real.zero_rpow hB.ne']
        · simp [Real.zero_rpow hB.ne']
        · rw [Nat.cast_ofNat]
          exact Real.rpow_lt_one (Real.log_nonneg one_le_two)
            (by linarith [Real.log_two_lt_d9]) hB
      linarith
    have hL1 : 1 ≤ Real.log N := (Real.one_lt_log_of_three_le (by exact_mod_cast hN3)).le
    have hL : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL1
    rcases lt_or_ge (2 * (Real.log N ^ B) ^ 3) (N : ℝ) with hlarge | hsmall
    · exact (norm_majorArcs_large_pos_le hC₁0 hC₁ hCS hN3 hL1 hQ1 hlarge).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C_big C_small) (by positivity)) (by positivity)
    · exact (norm_majorArcs_small_pos_le hB hCS0 hCS hN3 hL hsmall).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C_big C_small) (by positivity)) (by positivity)

/-- **Major-arc cubic integral bound.** Under `SiegelWalfiszBound`, for every real `A` and `B`,
there is `C ≥ 0` such that for every `N`, with `Q = (log N)^B`,
`‖∫_{𝔐} S(α)³ e(-Nα) dα - (∑_{q ≤ Q} singularSeriesTerm N q) · N² / 2‖` is at most
`C N² (1 / (log N)^A + 1 / Q²)`. -/
theorem SiegelWalfiszBound.exists_norm_setIntegral_majorArcs_sub_le
    (hSW : SiegelWalfiszBound) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(∫ α in majorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
        C * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  rcases le_or_gt B 0 with hB | hB
  · exact exists_norm_setIntegral_majorArcs_sub_le_nonpos A hB
  · exact hSW.exists_norm_setIntegral_majorArcs_sub_le_pos A hB

end TauCeti
