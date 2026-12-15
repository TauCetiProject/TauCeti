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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Data.ZMod.Ico
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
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
* `TauCeti.sum_majorArcIndex_eq_sum_ramanujanSum`: for every integer `N`, summing
  `f q * e(-N a / q)` over `(q, a) ∈ majorArcIndex Q` groups the reduced numerators into the
  Ramanujan sum `c_q(N)`.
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
open scoped Real ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace TauCeti

/-! ### Summation by parts for `S(a / q + β)` -/

-- proof-specific: rewrites `S(a/q + β) - (μ(q)/φ(q)) T(β)` into `range N` form for Abel summation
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
    have hsum : ∑ i ∈ range k, c i =
        (∑ n ∈ Ioc 0 k, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * k := by
      simp only [c, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (k : ℂ)]
      congr 1
      rw [← Icc_add_one_left_eq_Ioc, zero_add, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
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

-- proof-specific: trivial linear prefix bound for the major-arc summation-by-parts split
private theorem norm_prefix_trivial_le (m q : ℕ) (a : ℤ) :
    ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
      3 * (m : ℝ) := by
  have hsum : ∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q) = primeExpSum m (a / q) := by
    rw [primeExpSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
    refine sum_congr rfl fun n _ ↦ ?_
    congr 2
    ring
  have h1 : ‖∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)‖ ≤ 2 * (m : ℝ) := by
    rw [hsum]
    exact norm_primeExpSum_le_two_mul m (a / q)
  have h2 : ‖(μ q : ℂ) / q.totient * m‖ ≤ m := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left m.cast_nonneg (ArithmeticFunction.norm_moebius_div_totient_le_one q)
  exact (norm_sub_le _ _).trans (by linarith)

-- proof-specific: handles short prefixes `m ≤ √N` in `primeExpSum_majorArc_pos`
private theorem norm_prefix_small_m_le {A : ℝ} (hA : 0 ≤ A) {N q m : ℕ} {a : ℤ} (hN : 2 ≤ N)
    (hm : (m : ℝ) ≤ √N) :
    ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
      3 * (2 * A) ^ A * N / Real.log N ^ A := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hLA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hN)) A
  have hpow := log_rpow_le_mul_sqrt hN1 hA
  have hsqrt : 3 * √N ≤ 3 * (2 * A) ^ A * N / Real.log N ^ A := by
    rw [le_div_iff₀ hLA]
    calc 3 * √N * Real.log N ^ A ≤ 3 * √N * ((2 * A) ^ A * √N) := by gcongr
      _ = 3 * (2 * A) ^ A * (√N * √N) := by ring
      _ = 3 * (2 * A) ^ A * N := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
  exact (norm_prefix_trivial_le m q a).trans <|
    (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hsqrt

-- proof-specific: handles long prefixes `√N ≤ m ≤ N` in `primeExpSum_majorArc_pos`
private theorem norm_prefix_large_m_le {C₁ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC₁ : ∀ (x : ℝ) (q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (B + 1) →
      Int.gcd a q = 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x‖ ≤
          C₁ * x / Real.log x ^ A)
    {N q m : ℕ} {a : ℤ} (hlogN : 2 ^ (B + 1) ≤ Real.log N) (hq : 1 ≤ q)
    (hqB : (q : ℝ) ≤ Real.log N ^ B) (ha : Int.gcd a q = 1) (hm : √N ≤ (m : ℝ)) (hmN : m ≤ N) :
    ‖(∑ n ∈ Ioc 0 m, (Λ n : ℂ) * expTwoPiI (a * n / q)) - (μ q : ℂ) / q.totient * m‖ ≤
      max C₁ 0 * 2 ^ A * N / Real.log N ^ A := by
  have hL : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlogN
  have hN0 : N ≠ 0 := by rintro rfl; simp at hL
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have hm0 : (0 : ℝ) < m := (Real.sqrt_pos.2 hNpos).trans_le hm
  have hlogm_lo : Real.log N / 2 ≤ Real.log m := by
    have h1 : Real.log √N ≤ Real.log m := Real.log_le_log (Real.sqrt_pos.2 hNpos) hm
    rwa [Real.log_sqrt (Nat.cast_nonneg N)] at h1
  have h2B : (2 : ℝ) ^ B ≤ Real.log m := by
    rw [Real.rpow_add two_pos, Real.rpow_one] at hlogN
    linarith
  have hlogm_ge : Real.log 2 ≤ Real.log m :=
    Real.log_two_le_one.trans ((Real.one_le_rpow one_le_two hB).trans h2B)
  have hm2 : (2 : ℝ) ≤ m := by
    have h := Real.exp_le_exp.2 hlogm_ge
    rw [Real.exp_log two_pos, Real.exp_log hm0] at h
    exact h
  have hlogm0 : 0 < Real.log m := (Real.log_pos one_lt_two).trans_le hlogm_ge
  have hq_m : (q : ℝ) ≤ Real.log m ^ (B + 1) := by
    calc (q : ℝ) ≤ Real.log N ^ B := hqB
      _ ≤ (2 * Real.log m) ^ B := Real.rpow_le_rpow hL.le (by linarith) hB
      _ = (2 : ℝ) ^ B * Real.log m ^ B := Real.mul_rpow zero_le_two hlogm0.le
      _ ≤ Real.log m * Real.log m ^ B := by gcongr
      _ = Real.log m ^ (B + 1) := by rw [Real.rpow_add_one hlogm0.ne', mul_comm]
  have hsw := hC₁ (m : ℝ) q a hm2 hq hq_m ha
  rw [Nat.floor_natCast] at hsw
  have hL2 : 0 < Real.log N / 2 := by positivity
  have hpow_le : (Real.log N / 2) ^ A ≤ Real.log m ^ A :=
    Real.rpow_le_rpow hL2.le hlogm_lo hA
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

-- proof-specific: positive-exponent core of `SiegelWalfiszBound.primeExpSum_majorArc`
private theorem SiegelWalfiszBound.primeExpSum_majorArc_pos (hSW : SiegelWalfiszBound)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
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
      · exact (norm_prefix_small_m_le hA.le hN hm).trans <| by
          gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (norm_prefix_large_m_le hA.le hB hC₁ hlarge hq hqB ha hm.le hmN).trans <| by
          gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hβN : 0 ≤ |β| * (N : ℝ) := by positivity
  calc ‖primeExpSum N (a / q + β) - (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖
      ≤ (1 + 2 * π * |β| * N) * (C₀ * N / Real.log N ^ A) :=
        norm_primeExpSum_add_sub_le_of_prefix hpref
    _ ≤ (2 * π * (1 + |β| * N)) * (C₀ * N / Real.log N ^ A) := by
        gcongr; nlinarith [hβN]
    _ = 2 * π * C₀ * (1 + |β| * N) * N / Real.log N ^ A := by ring

-- proof-specific: `N = 2` base case for `SiegelWalfiszBound.primeExpSum_majorArc`
private theorem norm_primeExpSum_two_sub_le (q : ℕ) (a : ℤ) (β : ℝ) :
    ‖primeExpSum 2 (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc (1 : ℕ) 2, expTwoPiI ((n : ℝ) * β)‖ ≤ 6 := by
  have h1 : ‖primeExpSum 2 (a / q + β)‖ ≤ 4 := by
    have h := norm_primeExpSum_le_two_mul 2 (a / q + β)
    rw [Nat.cast_ofNat] at h
    linarith
  have h2 : ‖(μ q : ℂ) / q.totient * ∑ n ∈ Icc (1 : ℕ) 2, expTwoPiI ((n : ℝ) * β)‖ ≤ 2 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (ArithmeticFunction.norm_moebius_div_totient_le_one q)).trans ?_
    have h := norm_sum_expTwoPiI_le_natCast 2 β
    rw [Nat.cast_ofNat] at h
    exact h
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
    (lt_of_lt_of_le zero_lt_one (le_max_right A 1)) (zero_le_one.trans (le_max_right B 1))
  refine ⟨max C₁ (3 * Real.log 2 ^ A), le_trans hC₁0 (le_max_left _ _),
    fun N q a β hN hq hqB ha ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have hL2 : 0 < Real.log 2 ^ A := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) A
    have hβ2 : 0 ≤ |β| * (2 : ℝ) := by positivity
    calc _ ≤ 6 := norm_primeExpSum_two_sub_le q a β
      _ = 3 * Real.log 2 ^ A * 1 * 2 / Real.log 2 ^ A := by field_simp [hL2.ne']; ring
      _ ≤ max C₁ (3 * Real.log 2 ^ A) * (1 + |β| * ((2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) /
            Real.log ((2 : ℕ) : ℝ) ^ A := by
          rw [Nat.cast_ofNat]
          gcongr
          · exact le_max_right _ _
          · linarith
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

-- proof-specific: reindexes the `1 ≤ a ≤ q` coprime slice of `majorArcIndex` onto `ZMod q` units
private theorem sum_Icc_expTwoPiI_eq_ramanujanSum (q : ℕ) (N : ℤ) :
    ∑ a ∈ (Icc (1 : ℤ) q).filter (fun a ↦ Int.gcd a q = 1),
        expTwoPiI (-((N : ℝ) * (a / q))) = ramanujanSum q N := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have : NeZero q := ⟨hq.ne'⟩
  have hIcc : Icc (1 : ℤ) q = Ico (1 : ℤ) (1 + q) := by
    rw [← Ico_add_one_right_eq_Icc, add_comm]
  rw [← ramanujanSum_neg q N, ramanujanSum_eq_sum_isUnit q (-N), hIcc, sum_filter, sum_filter,
    ← ZMod.sum_Ico_intCast_eq_sum (1 : ℤ) fun b : ZMod q ↦
      if IsUnit b then (ZMod.toCircle (((-N : ℤ) : ZMod q) * b) : ℂ) else 0]
  refine sum_congr rfl fun a ha ↦ if_congr ?_ ?_ rfl
  · have ha0 : 0 ≤ a := by linarith [(mem_Ico.1 ha).1]
    rw [← Int.toNat_of_nonneg ha0, Int.gcd_natCast_natCast, Int.cast_natCast,
      ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  · have harg : -((N : ℝ) * ((a : ℝ) / q)) = ((-N * a : ℤ) : ℝ) / q := by push_cast; ring
    rw [harg, expTwoPiI_intCast_div q (-N * a), Int.cast_mul]

/-- Grouping `majorArcIndex Q` by denominator `q` turns the sum of `f q * e(-N a / q)` over
reduced fractions `a / q` (`1 ≤ a ≤ q ≤ Q`) into `∑_{1 ≤ q ≤ Q} f q * c_q(N)`. -/
theorem sum_majorArcIndex_eq_sum_ramanujanSum (Q : ℝ) (N : ℤ) (f : ℕ → ℂ) :
    ∑ p ∈ majorArcIndex Q, f p.1 * expTwoPiI (-((N : ℝ) * (p.2 / p.1))) =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, f q * ramanujanSum q N := by
  have hbij : majorArcIndex Q =
      ((Icc 1 ⌊Q⌋₊).sigma (fun q ↦ (Icc (1 : ℤ) q).filter (fun a ↦ Int.gcd a q = 1))).map
        (Equiv.sigmaEquivProd ℕ ℤ).toEmbedding := by
    ext ⟨q, a⟩
    simp only [mem_majorArcIndex, mem_map, mem_sigma, mem_Icc, mem_filter, Sigma.exists,
      Equiv.toEmbedding_apply, Equiv.sigmaEquivProd_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hq1, hqQ, ha1, haq, hgcd⟩
      exact ⟨q, a, ⟨⟨hq1, (Nat.le_floor_iff' (by omega)).2 hqQ⟩, ⟨ha1, haq⟩, hgcd⟩, rfl, rfl⟩
    · rintro ⟨q', a', ⟨⟨hq1, hqQ⟩, ⟨ha1, haq⟩, hgcd⟩, rfl, rfl⟩
      exact ⟨hq1, (Nat.le_floor_iff' (by omega : q' ≠ 0)).1 hqQ, ha1, haq, hgcd⟩
  rw [hbij, sum_map, sum_sigma]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [Equiv.toEmbedding_apply, Equiv.sigmaEquivProd_apply]
  rw [← mul_sum, sum_Icc_expTwoPiI_eq_ramanujanSum q N]

/-! ### The major-arc cubic integral -/

-- proof-specific: lifts the linear major-arc error `E` for `S(a/q + β)` to the cube `S³`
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
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (ArithmeticFunction.norm_moebius_div_totient_le_one q)).trans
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
    (hN2 : 2 * Q ^ 2 ≤ N) (hp : (q, a) ∈ majorArcIndex Q) :
    ∫ α in majorArc N Q q a, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) =
      expTwoPiI (-((N : ℝ) * (a / q))) *
        ∫ β in -(Q / N)..Q / N,
          primeExpSum N (a / q + β) ^ 3 * expTwoPiI (-(N * β)) := by
  obtain ⟨hq1, hqQ, -, -, -⟩ := mem_majorArcIndex.1 hp
  have hQ0 : 0 ≤ Q := le_trans (by positivity) ((Nat.cast_le.2 hq1).trans hqQ)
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

-- proof-specific: integrates the cubic replacement error on a shifted major arc `[-Q/N, Q/N]`
private theorem norm_majorArc_replace_le {N q : ℕ} {Q E : ℝ} {a : ℤ} (hQ : 0 ≤ Q)
    (hE : ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (a / q + β) -
        (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖(∫ β in -(Q / N)..Q / N, primeExpSum N (a / q + β) ^ 3 * expTwoPiI (-(N * β))) -
        ((μ q : ℂ) / q.totient) ^ 3 *
          ∫ β in -(Q / N)..Q / N,
            (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))‖ ≤
      14 * Q * N * E := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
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

-- proof-specific: replaces `(N - 1)(N - 2) / 2` by `N² / 2` in the truncated singular integral
private theorem norm_trunc_singularIntegral_sub_half_sq_le {N : ℕ} {Q : ℝ}
    (hQ : 0 < Q) (hN : 2 * Q ^ 2 ≤ N) :
    ‖(∫ β in -(Q / N)..Q / N,
        (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) -
      (N : ℂ) ^ 2 / 2‖ ≤ (N : ℝ) ^ 2 / Q ^ 2 := by
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hNpos)
  rcases le_or_gt (2 * Q) N with hQN | hQN
  · have h1 := norm_integral_sum_expTwoPiI_pow_three_mul_sub_le hQ hQN
    have h2 : ‖((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2‖ ≤ 3 / 2 * (N : ℝ) := by
      have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have heq : ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2 =
          -((3 * (N : ℝ) - 2 : ℝ) : ℂ) / 2 := by push_cast; ring
      rw [heq, norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Complex.norm_ofNat]
      linarith
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 / (2 * Q ^ 2) :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith)
    have hRHS0 : 0 ≤ (N : ℝ) ^ 2 / Q ^ 2 := by positivity
    calc _ ≤ ‖(∫ β in -(Q / N)..Q / N,
              (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) -
            ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2‖ +
          ‖((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ (N : ℝ) ^ 2 / (8 * Q ^ 2) + 3 / 2 * (N : ℝ) := add_le_add h1 h2
      _ ≤ (N : ℝ) ^ 2 / (8 * Q ^ 2) + 3 / 2 * ((N : ℝ) ^ 2 / (2 * Q ^ 2)) := by gcongr
      _ = 7 / 8 * ((N : ℝ) ^ 2 / Q ^ 2) := by ring
      _ ≤ (N : ℝ) ^ 2 / Q ^ 2 := by linarith
  · have hN_eq : N = 1 := by
      have : N < 2 := by exact_mod_cast (by nlinarith : (N : ℝ) < 2)
      omega
    subst hN_eq
    have hI : ‖∫ β in -(Q / (1 : ℕ))..Q / (1 : ℕ),
        (∑ n ∈ Icc (1 : ℕ) 1, expTwoPiI ((n : ℝ) * β)) ^ 3 *
          expTwoPiI (-(((1 : ℕ) : ℝ) * β))‖ ≤ 2 * Q := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        fun β _ ↦ by simp).trans ?_
      rw [Nat.cast_one, div_one, sub_neg_eq_add, abs_of_nonneg (by positivity)]
      linarith
    have hhalf : ‖((1 : ℕ) : ℂ) ^ 2 / 2‖ = 1 / 2 := by norm_num
    have hQ2_le : 2 * Q ^ 2 ≤ 1 := by simpa only [Nat.cast_one] using hN
    have hQ2 : (2 : ℝ) ≤ 1 / Q ^ 2 := (le_div_iff₀ (pow_pos hQ 2)).2 (by linarith)
    have hQle : Q ≤ 3 / 4 := by nlinarith
    refine (norm_sub_le _ _).trans ?_
    rw [Nat.cast_one, one_pow]
    linarith

private theorem setIntegral_majorArcs_eq_sum {N : ℕ} {Q : ℝ} (hN : 2 * Q ^ 3 < N) :
    ∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) =
      ∑ p ∈ majorArcIndex Q,
        expTwoPiI (-((N : ℝ) * (p.2 / p.1))) *
          ∫ β in -(Q / N)..Q / N, primeExpSum N (p.2 / p.1 + β) ^ 3 * expTwoPiI (-(N * β)) := by
  rcases lt_or_ge Q 1 with hQ1 | hQ1
  · rw [majorArcs_eq_empty_of_lt_one hQ1, majorArcIndex_eq_empty_of_lt_one hQ1]
    simp
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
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
  exact sum_congr rfl fun p hp ↦ setIntegral_majorArc_eq_mul_intervalIntegral hN2 hp

private theorem sum_majorArcIndex_mainTerm_eq (N : ℤ) (Q : ℝ) (z : ℂ) :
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
  rw [ofReal_singularSeriesTerm, div_pow, ArithmeticFunction.moebius_pow_three]

private theorem norm_setIntegral_majorArcs_sub_le {N : ℕ} {Q E : ℝ} (hQ : 1 ≤ Q)
    (hN : 2 * Q ^ 3 < N)
    (hE : ∀ p ∈ majorArcIndex Q, ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (p.2 / p.1 + β) -
        (μ p.1 : ℂ) / p.1.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      14 * Q ^ 3 * N * E +
        ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ * ((N : ℝ) ^ 2 / Q ^ 2) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hN2 : 2 * Q ^ 2 ≤ N := by nlinarith [pow_pos hQ0 2]
  have hE0 : 0 ≤ E := by
    have h11 : (1, (1 : ℤ)) ∈ majorArcIndex Q :=
      mem_majorArcIndex.2 ⟨le_rfl, by simpa only [Nat.cast_one] using hQ, le_rfl, le_rfl, by decide⟩
    exact (norm_nonneg _).trans (hE (1, 1) h11 0 (by rw [abs_zero]; positivity))
  set I_sing : ℂ := ∫ β in -(Q / N)..Q / N,
    (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))
  have herr1 : ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing‖ ≤ 14 * Q ^ 3 * N * E := by
    have hmain_eq : (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing =
        ∑ p ∈ majorArcIndex Q,
          expTwoPiI (-((N : ℝ) * (p.2 / p.1))) * (((μ p.1 : ℂ) / p.1.totient) ^ 3 * I_sing) := by
      simpa only [Int.cast_natCast] using (sum_majorArcIndex_mainTerm_eq (N : ℤ) Q I_sing).symm
    rw [setIntegral_majorArcs_eq_sum hN, hmain_eq, ← sum_sub_distrib]
    calc _ ≤ ∑ p ∈ majorArcIndex Q, 14 * Q * N * E := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
          rw [← mul_sub, norm_mul, norm_expTwoPiI, one_mul]
          exact norm_majorArc_replace_le hQ0.le (hE p hp)
      _ = ((majorArcIndex Q).card : ℝ) * (14 * Q * N * E) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (⌊Q⌋₊ : ℝ) ^ 2 * (14 * Q * N * E) := by
          gcongr
          exact_mod_cast card_majorArcIndex_le_sq Q
      _ ≤ Q ^ 2 * (14 * Q * N * E) := by gcongr; exact Nat.floor_le hQ0.le
      _ = 14 * Q ^ 3 * N * E := by ring
  have herr2 : ‖(∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      ‖∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)‖ * ((N : ℝ) ^ 2 / Q ^ 2) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_trunc_singularIntegral_sub_half_sq_le hQ0 hN2)
      (norm_nonneg _)
  have htri := norm_add_le
    ((∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing)
    ((∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * I_sing -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2))
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add herr1 herr2)

-- proof-specific: pointwise bound `‖S(α)³ e(-Nα)‖ ≤ 8 N³` for the cubic major-arc integrand
private theorem norm_primeExpSum_cube_mul_le (N : ℕ) (α : ℝ) :
    ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 8 * (N : ℝ) ^ 3 := by
  rw [norm_mul, norm_pow, norm_expTwoPiI, mul_one]
  calc ‖primeExpSum N α‖ ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := by gcongr; exact norm_primeExpSum_le_two_mul N α
    _ = 8 * (N : ℝ) ^ 3 := by ring

-- proof-specific: shared bound `‖∫_s S(α)³ e(-Nα) dα‖ ≤ 8 N³ (y - x)` for `s ⊆ [x, y]`
private theorem norm_setIntegral_primeExpSum_cube_le {N : ℕ} {s : Set ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hs : s ⊆ Set.Icc x y) :
    ‖∫ α in s, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 8 * (N : ℝ) ^ 3 * (y - x) := by
  have hcont : Continuous fun α : ℝ ↦ ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ := by fun_prop
  calc ‖∫ α in s, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖
      ≤ ∫ α in s, ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ α in Set.Icc x y, ‖primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ :=
        setIntegral_mono_set hcont.integrableOn_Icc (ae_of_all _ fun _ ↦ norm_nonneg _)
          (ae_of_all _ hs)
    _ ≤ ∫ _α in Set.Icc x y, (8 * (N : ℝ) ^ 3) :=
        setIntegral_mono_on hcont.integrableOn_Icc integrableOn_const measurableSet_Icc
          fun α _ ↦ norm_primeExpSum_cube_mul_le N α
    _ = 8 * (N : ℝ) ^ 3 * (y - x) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hxy, smul_eq_mul, mul_comm]

private theorem norm_majorArcs_trivial_le (N : ℕ) (Q : ℝ) :
    ‖∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 8 * (N : ℝ) ^ 3 := by
  have hsub : majorArcs N Q ⊆ Set.Icc (Q / N) (1 + Q / N) := by
    rw [← arcInterval_eq_Icc]
    exact majorArcs_subset_arcInterval
  have h := norm_setIntegral_primeExpSum_cube_le (N := N) (by linarith : Q / N ≤ 1 + Q / N) hsub
  linarith

private theorem majorArcs_zero_of_lt_one (N : ℕ) {Q : ℝ} (hQ : Q < 1) :
    (∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2) = 0 := by
  simp [majorArcs_eq_empty_of_lt_one hQ, Nat.floor_eq_zero.2 hQ]

private theorem norm_majorArcs_one_le (N : ℕ) :
    ‖∫ α in majorArcs N 1, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤ 16 * (N : ℝ) ^ 2 := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · interval_cases N
    · simp
    · simp
  · have hN2' : 2 * (1 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have h11 : (1, (1 : ℤ)) ∈ majorArcIndex 1 := by
      rw [majorArcIndex_one]
      exact mem_singleton_self _
    have hIcc : majorArcs N 1 = Set.Icc ((1 : ℝ) - 1 / N) ((1 : ℝ) + 1 / N) := by
      rw [majorArcs_one]
      simpa only [Int.cast_one, Nat.cast_one, div_one] using majorArc_eq_Icc hN2' h11
    have hinv0 : (0 : ℝ) ≤ 1 / N := by positivity
    have hbound := norm_setIntegral_primeExpSum_cube_le (N := N)
      (by linarith : (1 : ℝ) - 1 / N ≤ 1 + 1 / N) (hIcc.subset)
    refine hbound.trans_eq ?_
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN0]
    ring

-- proof-specific: derives `0 ≤ C_S` from a uniform singular-series partial-sum bound
private theorem nonneg_of_abs_sum_singularSeriesTerm_le {C_S : ℝ}
    (hCS : ∀ (N : ℤ) (s : Finset ℕ), |∑ q ∈ s, singularSeriesTerm N q| ≤ C_S) : 0 ≤ C_S := by
  simpa only [sum_empty, abs_zero] using hCS 0 ∅

-- proof-specific: lifts a real partial-sum bound on `singularSeriesTerm` to its complex norm
private theorem norm_sum_singularSeriesTerm_le {C_S : ℝ}
    (hCS : ∀ (N : ℤ) (s : Finset ℕ), |∑ q ∈ s, singularSeriesTerm N q| ≤ C_S)
    (N : ℤ) (s : Finset ℕ) :
    ‖∑ q ∈ s, (singularSeriesTerm N q : ℂ)‖ ≤ C_S := by
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact hCS N s

private theorem norm_majorArcs_sub_le_of_le {A C_S Q Q₀ N₀ : ℝ} {N : ℕ}
    (hCS : ∀ (N : ℤ) (s : Finset ℕ), |∑ q ∈ s, singularSeriesTerm N q| ≤ C_S)
    (hQQ₀ : Q ≤ Q₀) (hNN₀ : (N : ℝ) ≤ N₀) :
    ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      (8 * N₀ + C_S) * Q₀ ^ 2 * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / Q ^ 2) := by
  have hCS0 : 0 ≤ C_S := nonneg_of_abs_sum_singularSeriesTerm_le hCS
  have hN₀ : 0 ≤ N₀ := le_trans (Nat.cast_nonneg N) hNN₀
  rcases le_or_gt Q 0 with hQ0 | hQ0
  · rw [majorArcs_zero_of_lt_one N (hQ0.trans_lt zero_lt_one), norm_zero]
    positivity
  have hQ₀ : 0 < Q₀ := hQ0.trans_le hQQ₀
  have h1 : ‖∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤
      8 * N₀ * (N : ℝ) ^ 2 := by
    refine (norm_majorArcs_trivial_le N Q).trans ?_
    calc 8 * (N : ℝ) ^ 3 = 8 * N * (N : ℝ) ^ 2 := by ring
      _ ≤ 8 * N₀ * (N : ℝ) ^ 2 := by gcongr
  have h2 : ‖(∑ q ∈ Icc 1 ⌊Q⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      C_S * (N : ℝ) ^ 2 := by
    have hS := norm_sum_singularSeriesTerm_le hCS N (Icc 1 ⌊Q⌋₊)
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    nlinarith
  have hinv : 1 / Q₀ ^ 2 ≤ 1 / Q ^ 2 := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hA0 : 0 ≤ 1 / Real.log N ^ A := by positivity
  calc _ ≤ (8 * N₀ + C_S) * (N : ℝ) ^ 2 := (norm_sub_le _ _).trans (by linarith)
    _ = (8 * N₀ + C_S) * Q₀ ^ 2 * (N : ℝ) ^ 2 * (1 / Q₀ ^ 2) := by field_simp [hQ₀.ne']
    _ ≤ (8 * N₀ + C_S) * Q₀ ^ 2 * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / Q ^ 2) := by
        gcongr
        linarith

private theorem exists_norm_setIntegral_majorArcs_sub_le_nonpos (A : ℝ) {B : ℝ} (hB : B ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(∫ α in majorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
        C * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  rcases eq_or_lt_of_le hB with rfl | hBneg
  · refine ⟨17, by norm_num, fun N ↦ ?_⟩
    simp only [Real.rpow_zero, Nat.floor_one, Icc_self, sum_singleton,
      singularSeriesTerm_one_right, Complex.ofReal_one, one_mul, one_pow, div_one]
    have h2 : ‖(N : ℂ) ^ 2 / 2‖ = (N : ℝ) ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    have hA0 : 0 ≤ 1 / Real.log N ^ A := by positivity
    calc _ ≤ 16 * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 / 2 :=
          (norm_sub_le _ _).trans (by linarith [norm_majorArcs_one_le N, h2])
      _ ≤ 17 * (N : ℝ) ^ 2 * 1 := by nlinarith [sq_nonneg (N : ℝ)]
      _ ≤ 17 * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1) := by gcongr; linarith
  · obtain ⟨C_S, hCS⟩ := exists_abs_sum_singularSeriesTerm_le
    have hCS0 : 0 ≤ C_S := nonneg_of_abs_sum_singularSeriesTerm_le hCS
    refine ⟨(16 + C_S) * (Real.log 2 ^ B) ^ 2, by positivity, fun N ↦ ?_⟩
    rcases Nat.lt_or_ge N 3 with hN3 | hN3
    · interval_cases N
      · simp
      · have hQ : Real.log ((1 : ℕ) : ℝ) ^ B = 0 := by
          rw [Nat.cast_one, Real.log_one, Real.zero_rpow hBneg.ne]
        rw [hQ, majorArcs_zero_of_lt_one 1 zero_lt_one, norm_zero]
        positivity
      · have h2 : (8 * (2 : ℝ) + C_S) * (Real.log ((2 : ℕ) : ℝ) ^ B) ^ 2 =
            (16 + C_S) * (Real.log 2 ^ B) ^ 2 := by rw [Nat.cast_ofNat]; ring
        rw [← h2]
        exact norm_majorArcs_sub_le_of_le (A := A) (N₀ := 2) hCS le_rfl Nat.cast_ofNat.le
    · have hL1 : 1 < Real.log N := Real.one_lt_log_of_three_le (by exact_mod_cast hN3)
      rw [majorArcs_zero_of_lt_one N (Real.rpow_lt_one_of_one_lt_of_neg hL1 hBneg), norm_zero]
      positivity

-- proof-specific: cancels `(log N)^(4 B)` against `Real.log N ^ (max A 0 + 4 * B)` on major arcs
private theorem mul_log_rpow_cube_div_le {A B C₁ : ℝ} {N : ℕ} (hC₁ : 0 ≤ C₁)
    (hL1 : 1 ≤ Real.log N) :
    14 * (Real.log N ^ B) ^ 3 * N *
        (C₁ * (2 * Real.log N ^ B) * N / Real.log N ^ (max A 0 + 4 * B)) ≤
      28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ A) := by
  have hL : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL1
  have hQ4 : (Real.log N ^ B) ^ 4 = Real.log N ^ (4 * B) := by
    rw [← Real.rpow_mul_natCast hL.le, Nat.cast_ofNat, mul_comm]
  have hLA : Real.log N ^ A ≤ Real.log N ^ (max A 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left A 0)
  calc 14 * (Real.log N ^ B) ^ 3 * N *
          (C₁ * (2 * Real.log N ^ B) * N / Real.log N ^ (max A 0 + 4 * B))
      = 28 * C₁ * (N : ℝ) ^ 2 * ((Real.log N ^ B) ^ 4 / Real.log N ^ (max A 0 + 4 * B)) := by ring
    _ = 28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ (max A 0)) := by
        rw [hQ4, Real.rpow_add hL]
        field_simp [(Real.rpow_pos_of_pos hL (4 * B)).ne']
    _ ≤ 28 * C₁ * (N : ℝ) ^ 2 * (1 / Real.log N ^ A) := by gcongr

private theorem norm_majorArcs_large_pos_le {A B C₁ C_S : ℝ}
    (hC₁ : ∀ (N q : ℕ) (a : ℤ) (β : ℝ),
      2 ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → Int.gcd a q = 1 →
        ‖primeExpSum N (a / q + β) -
            (μ q : ℂ) / q.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤
          C₁ * (1 + |β| * N) * N / Real.log N ^ (max A 0 + 4 * B))
    (hCS : ∀ (N : ℤ) (s : Finset ℕ), |∑ q ∈ s, singularSeriesTerm N q| ≤ C_S)
    {N : ℕ} (hQ1 : 1 ≤ Real.log N ^ B) (hlarge : 2 * (Real.log N ^ B) ^ 3 < (N : ℝ)) :
    ‖(∫ α in majorArcs N (Real.log N ^ B),
        primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      max (28 * C₁) C_S * (N : ℝ) ^ 2 *
        (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  have h2 : (2 : ℝ) < N := lt_of_le_of_lt (by nlinarith [one_le_pow₀ hQ1 (n := 3)]) hlarge
  have hN3 : 3 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast h2)
  have hL1 : 1 ≤ Real.log N := (Real.one_lt_log_of_three_le (by exact_mod_cast hN3)).le
  have hL : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL1
  set Q : ℝ := Real.log N ^ B
  set E : ℝ := C₁ * (2 * Q) * N / Real.log N ^ (max A 0 + 4 * B)
  have hC₁0 : 0 ≤ C₁ := by
    have h := hC₁ N 1 1 0 (by omega) le_rfl (by simpa only [Nat.cast_one] using hQ1) (by decide)
    have hden : 0 < Real.log N ^ (max A 0 + 4 * B) := Real.rpow_pos_of_pos hL _
    have hnum : 0 ≤ C₁ * (N : ℝ) := by
      simpa only [abs_zero, zero_mul, add_zero, mul_one] using
        (mul_nonneg (norm_nonneg _) hden.le).trans ((le_div_iff₀ hden).1 h)
    exact nonneg_of_mul_nonneg_left hnum (by positivity)
  have hE : ∀ p ∈ majorArcIndex Q, ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (p.2 / p.1 + β) -
        (μ p.1 : ℂ) / p.1.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E := by
    intro p hp β hβ
    obtain ⟨hq1, hqQ, -, -, hgcd⟩ := mem_majorArcIndex.1 hp
    have hβN : |β| * N ≤ Q :=
      (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg N)).trans_eq
        (div_mul_cancel₀ Q (by positivity))
    refine (hC₁ N p.1 p.2 β (by omega) hq1 hqQ hgcd).trans ?_
    dsimp only [E]
    gcongr
    linarith
  have hS := norm_sum_singularSeriesTerm_le hCS N (Icc 1 ⌊Q⌋₊)
  calc _ ≤ 28 * C₁ * ((N : ℝ) ^ 2 * (1 / Real.log N ^ A)) + C_S * ((N : ℝ) ^ 2 / Q ^ 2) := by
        have h := (norm_setIntegral_majorArcs_sub_le hQ1 hlarge hE).trans
          (add_le_add (mul_log_rpow_cube_div_le hC₁0 hL1)
            (mul_le_mul_of_nonneg_right hS (by positivity)))
        linarith
    _ ≤ max (28 * C₁) C_S * ((N : ℝ) ^ 2 * (1 / Real.log N ^ A)) +
          max (28 * C₁) C_S * ((N : ℝ) ^ 2 / Q ^ 2) := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max (28 * C₁) C_S * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / Q ^ 2) := by ring

-- proof-specific: bounds `N ≤ N₀(B)` for the small-`N` branch `N ≤ 2 ((log N)^B)³`
private theorem natCast_le_of_le_two_mul_log_rpow_cube {B : ℝ} {N : ℕ}
    (hsmall : (N : ℝ) ≤ 2 * (Real.log N ^ B) ^ 3) :
    (N : ℝ) ≤ max 3 (4 * ((6 * B) ^ (3 * B)) ^ 2) := by
  rcases Nat.lt_or_ge N 3 with hN3 | hN3
  · have h2 : (N : ℝ) ≤ 3 := by exact_mod_cast (by omega : N ≤ 3)
    exact h2.trans (le_max_left _ _)
  have hL1 : 1 < Real.log N := Real.one_lt_log_of_three_le (by exact_mod_cast hN3)
  have hB : 0 < B := by
    by_contra hle
    have hQ : Real.log N ^ B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1.le (not_lt.1 hle)
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    nlinarith [pow_le_one₀ (Real.rpow_nonneg (zero_le_one.trans hL1.le) B) hQ (n := 3)]
  set K : ℝ := (6 * B) ^ (3 * B)
  have h3B : (Real.log N ^ B) ^ 3 = Real.log N ^ (3 * B) := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hL1.le), Nat.cast_ofNat, mul_comm]
  have hpow : Real.log N ^ (3 * B) ≤ K * √(N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h := log_rpow_le_mul_sqrt hN1 (by linarith : 0 ≤ 3 * B)
    have h6 : 2 * (3 * B) = 6 * B := by ring
    rwa [h6] at h
  have hsqrtN : √(N : ℝ) ≤ 2 * K := by
    have hsq : √(N : ℝ) * √(N : ℝ) ≤ (2 * K) * √(N : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      calc (N : ℝ) ≤ 2 * (Real.log N ^ B) ^ 3 := hsmall
        _ = 2 * Real.log N ^ (3 * B) := by rw [h3B]
        _ ≤ 2 * (K * √(N : ℝ)) := by gcongr
        _ = 2 * K * √(N : ℝ) := by ring
    exact le_of_mul_le_mul_right hsq (Real.sqrt_pos.2 (by positivity))
  calc (N : ℝ) = √(N : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
    _ ≤ (2 * K) ^ 2 := by gcongr
    _ = 4 * K ^ 2 := by ring
    _ ≤ max 3 (4 * K ^ 2) := le_max_right 3 _

private theorem norm_majorArcs_small_pos_le {A B C_S : ℝ} (hB : 0 < B)
    (hCS : ∀ (N : ℤ) (s : Finset ℕ), |∑ q ∈ s, singularSeriesTerm N q| ≤ C_S)
    {N : ℕ} (hsmall : (N : ℝ) ≤ 2 * (Real.log N ^ B) ^ 3) :
    let N₀ : ℝ := max 3 (4 * ((6 * B) ^ (3 * B)) ^ 2)
    ‖(∫ α in majorArcs N (Real.log N ^ B),
        primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
      (8 * N₀ + C_S) * (Real.log N₀ ^ B) ^ 2 * (N : ℝ) ^ 2 *
        (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  intro N₀
  have hCS0 : 0 ≤ C_S := nonneg_of_abs_sum_singularSeriesTerm_le hCS
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · interval_cases N
    · simp
    · have hQ0 : Real.log ((1 : ℕ) : ℝ) ^ B = 0 := by
        rw [Nat.cast_one, Real.log_one, Real.zero_rpow hB.ne']
      rw [hQ0, majorArcs_zero_of_lt_one 1 zero_lt_one, norm_zero]
      have : 0 ≤ N₀ := by positivity
      positivity
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hNle : (N : ℝ) ≤ N₀ := natCast_le_of_le_two_mul_log_rpow_cube hsmall
  have hQle : Real.log N ^ B ≤ Real.log N₀ ^ B :=
    Real.rpow_le_rpow hL.le (Real.log_le_log (by positivity) hNle) hB.le
  exact norm_majorArcs_sub_le_of_le hCS hQle hNle

private theorem SiegelWalfiszBound.exists_norm_setIntegral_majorArcs_sub_le_pos
    (hSW : SiegelWalfiszBound) (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(∫ α in majorArcs N (Real.log N ^ B),
          primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (singularSeriesTerm N q : ℂ)) * ((N : ℂ) ^ 2 / 2)‖ ≤
        C * (N : ℝ) ^ 2 * (1 / Real.log N ^ A + 1 / (Real.log N ^ B) ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hSW.primeExpSum_majorArc (max A 0 + 4 * B) B
  obtain ⟨C_S, hCS⟩ := exists_abs_sum_singularSeriesTerm_le
  have : 0 ≤ C_S := nonneg_of_abs_sum_singularSeriesTerm_le hCS
  set N₀ : ℝ := max 3 (4 * ((6 * B) ^ (3 * B)) ^ 2)
  set C_big : ℝ := max (28 * C₁) C_S
  set C_small : ℝ := (8 * N₀ + C_S) * (Real.log N₀ ^ B) ^ 2
  refine ⟨max C_big C_small, by positivity, fun N ↦ ?_⟩
  rcases lt_or_ge (Real.log N ^ B) 1 with hQ1 | hQ1
  · rw [majorArcs_zero_of_lt_one N hQ1, norm_zero]
    positivity
  · rcases lt_or_ge (2 * (Real.log N ^ B) ^ 3) (N : ℝ) with hlarge | hsmall
    · exact (norm_majorArcs_large_pos_le hC₁ hCS hQ1 hlarge).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C_big C_small) (by positivity)) (by positivity)
    · exact (norm_majorArcs_small_pos_le hB hCS hsmall).trans <|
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
