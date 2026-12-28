/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.Arcs
public import TauCeti.NumberTheory.CircleMethod.MajorArc
public import TauCeti.NumberTheory.CircleMethod.SingularSeries
public import TauCeti.NumberTheory.CircleMethod.ThreePrimeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.CircleMethod.CubicMoment
import TauCeti.NumberTheory.CircleMethod.SingularIntegral

/-!
# The asymptotic formula for the weighted number of representations by three primes

Let `r(N) = ∑_{n₁ + n₂ + n₃ = N} Λ(n₁) Λ(n₂) Λ(n₃)` (`TauCeti.threePrimeWeight`), let `𝔖(N)` be the
singular series (`TauCeti.singularSeries`) and assume the Siegel–Walfisz bound
(`TauCeti.SiegelWalfiszBound`). This file proves the asymptotic formula of the circle method,
`r(N) = ½ 𝔖(N) N² + O_A(N² (log N)^(-A))` for every `A`. Since `𝔖(N) ≥ 1` for odd `N`, it shows
that `r(N)` is of exact order `N²` on the odd integers.

Write `S(α)` for the exponential sum over primes (`TauCeti.primeExpSum`),
`T(β) = ∑_{n=1}^N e(nβ)`, and `Q = (log N)^B`. By the integral representation, `r(N)` is the
integral of `S(α)³ e(-Nα)` over the major arcs and the minor arcs with parameter `Q`.

* `TauCeti.SiegelWalfiszBound.exists_norm_setIntegral_majorArcs_sub_le`: the **major arcs**
  contribute `(∑_{q ≤ Q} μ(q) c_q(N) / φ(q)³) N² / 2` up to `O(N² ((log N)^(-A) + Q^(-2)))`. On the
  arc around `a/q` one replaces `S(a/q + β)` by `(μ(q) / φ(q)) T(β)`; the sum over `a` of the phases
  `e(-aN/q)` is the Ramanujan sum `c_q(N)`, and the integral over `β` is the truncated singular
  integral. The error `N² Q^(-2)` is the cost of this truncation.
* `TauCeti.SiegelWalfiszBound.threePrimeWeight_asymptotic`: the **asymptotic formula**, by adding
  the bound for the minor arcs and completing the singular series, with `B = 2 max(A, 0) + 10`.

The implied constants depend only on the exponents. They are existential because the constant in
`TauCeti.SiegelWalfiszBound` is.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery, GTM 74,
  Springer, 2000, Chapter 26 (Sums of Three Primes).
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  §19.4.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-- The integrand `S(α)³ e(-Nα)` of the circle method is integrable over the arcs. -/
private theorem integrableOn_primeExpSum_pow_three_mul {N : ℕ} {Q : ℝ} {s : Set ℝ}
    (hs : s ⊆ arcInterval N Q) :
    IntegrableOn (fun α ↦ primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) s := by
  refine IntegrableOn.mono_set ?_ hs
  rw [arcInterval_eq_Icc]
  exact Continuous.integrableOn_Icc (by fun_prop)

/-! ### The major arcs -/

/-- One major arc. If `S(x + β)` is within `E` of `κ T(β)` for `|β| ≤ c`, with `|κ| ≤ 1`, then the
integral of `S(α)³ e(-Nα)` over `[x - c, x + c]` is within `24 c N² E` of
`κ³ e(-Nx) ∫_{|β| ≤ c} T(β)³ e(-Nβ) dβ`. -/
private theorem norm_integral_primeExpSum_pow_three_sub_le {N : ℕ} {x c E : ℝ} {κ : ℂ}
    (hc : 0 ≤ c) (hκ : ‖κ‖ ≤ 1)
    (hE : ∀ β : ℝ, |β| ≤ c →
      ‖primeExpSum N (x + β) - κ * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖(∫ α in (x - c)..(x + c), primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      κ ^ 3 * expTwoPiI (-(N * x)) *
        ∫ β in -c..c, (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))‖ ≤
      24 * c * N ^ 2 * E := by
  have hshift : ∫ α in (x - c)..(x + c), primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) =
      ∫ β in -c..c, primeExpSum N (x + β) ^ 3 * expTwoPiI (-(N * (x + β))) := by
    rw [intervalIntegral.integral_comp_add_left
      (fun α ↦ primeExpSum N α ^ 3 * expTwoPiI (-(N * α))), sub_eq_add_neg]
  rw [hshift, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 12 * N ^ 2 * E)
    fun β hβ ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le (by linarith)] at hβ
    have hS : ‖primeExpSum N (x + β)‖ ≤ 2 * N :=
      ((norm_primeExpSum_le_psi N _).trans (Chebyshev.psi_le_mul_log_four N.cast_nonneg)).trans
        (by rw [mul_comm]; gcongr; exact log_four_le_two)
    have hT : ‖κ * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ 2 * N := by
      rw [norm_mul]
      have := mul_le_mul hκ (norm_sum_expTwoPiI_le_natCast N β) (norm_nonneg _) zero_le_one
      linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have hphase : expTwoPiI (-(N * (x + β))) = expTwoPiI (-(N * x)) * expTwoPiI (-(N * β)) := by
      rw [← expTwoPiI_add]
      ring_nf
    calc _ = ‖(primeExpSum N (x + β) ^ 3 - (κ * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3) *
            (expTwoPiI (-(N * x)) * expTwoPiI (-(N * β)))‖ := by
          rw [hphase]
          ring_nf
      _ = ‖primeExpSum N (x + β) ^ 3 - (κ * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3‖ := by
          simp only [norm_mul, norm_expTwoPiI, mul_one]
      _ ≤ (3 : ℕ) * (2 * N) ^ 2 * E :=
          (norm_pow_sub_pow_le hS hT 3).trans
            (mul_le_mul_of_nonneg_left (hE β (abs_le.2 ⟨hβ.1.le, hβ.2⟩)) (by positivity))
      _ = 12 * N ^ 2 * E := by
          push_cast
          ring
  · rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    ring

/-- The phases of the major arcs assemble to the truncated singular series:
`∑_{(q, a)} (μ(q) / φ(q))³ e(-Na/q) = ∑_{q ≤ Q} μ(q) c_q(N) / φ(q)³`. -/
private theorem sum_majorArcIndex_moebius_div_totient_pow_three (N : ℕ) (Q : ℝ) :
    ∑ p ∈ majorArcIndex Q,
        ((μ p.1 : ℂ) / p.1.totient) ^ 3 * expTwoPiI (-(N * (p.2 / p.1))) =
      ((∑ q ∈ Icc 1 ⌊Q⌋₊, singularSeriesTerm N q : ℝ) : ℂ) := by
  rw [sum_majorArcIndex Q fun q a ↦ ((μ q : ℂ) / q.totient) ^ 3 * expTwoPiI (-(N * (a / q)))]
  push_cast
  refine sum_congr rfl fun q _ ↦ ?_
  have hμ : (μ q : ℂ) ^ 3 = μ q := by
    rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> simp [h]
    norm_num
  rw [← mul_sum, ofReal_singularSeriesTerm, div_pow, hμ, ← ramanujanSum_neg,
    ramanujanSum_eq_sum_Icc]
  refine congrArg _ (sum_congr rfl fun a _ ↦ congrArg _ ?_)
  push_cast
  ring

/-- The major arcs with a uniform approximation error. If `S(a/q + β)` is within `E` of
`(μ(q) / φ(q)) T(β)` on every major arc, then the integral of `S(α)³ e(-Nα)` over the major arcs is
within `24 Q³ N E + N² Q^(-2) ∑_q |μ(q) c_q(0) / φ(q)³|` of the truncated singular series times
`N² / 2`. -/
private theorem norm_setIntegral_majorArcs_sub_le_of_forall {N : ℕ} {Q E : ℝ} (hQ : 1 ≤ Q)
    (hN : 2 * Q ^ 3 < N) (hE : 0 ≤ E)
    (h : ∀ p ∈ majorArcIndex Q, ∀ β : ℝ, |β| ≤ Q / N →
      ‖primeExpSum N (p.2 / p.1 + β) -
        μ p.1 / p.1.totient * ∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ≤ E) :
    ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
      ((∑ q ∈ Icc 1 ⌊Q⌋₊, singularSeriesTerm N q : ℝ) : ℂ) * (N ^ 2 / 2)‖ ≤
      24 * Q ^ 3 * N * E + (∑' q, |singularSeriesTerm 0 q|) * (N ^ 2 / Q ^ 2) := by
  have hN0 : (0 : ℝ) < N := by linarith [pow_pos (zero_lt_one.trans_le hQ) 3]
  have hQ2 : 2 * Q ^ 2 ≤ N := by linarith [pow_le_pow_right₀ hQ (by decide : 2 ≤ 3)]
  set J := ∫ β in -(Q / N)..Q / N,
    (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))
  set P := ∑ q ∈ Icc 1 ⌊Q⌋₊, singularSeriesTerm N q with hP
  have harcs : ‖(∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) - P * J‖ ≤
      24 * Q ^ 3 * N * E := by
    rw [setIntegral_majorArcs hN
        (integrableOn_primeExpSum_pow_three_mul majorArcs_subset_arcInterval), hP,
      ← sum_majorArcIndex_moebius_div_totient_pow_three N Q, sum_mul, ← sum_sub_distrib]
    calc _ ≤ ∑ _p ∈ majorArcIndex Q, 24 * (Q / N) * N ^ 2 * E := by
          refine norm_sum_le_of_le _ fun p hp ↦
            norm_integral_primeExpSum_pow_three_sub_le (by positivity) ?_ (h p hp)
          rw [norm_div, Complex.norm_natCast, ← ramanujanSum_one_right]
          exact div_le_one_of_le₀ (norm_ramanujanSum_le_totient p.1 1) (Nat.cast_nonneg _)
      _ = (majorArcIndex Q).card * (24 * (Q / N) * N ^ 2 * E) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ Q ^ 2 * (24 * (Q / N) * N ^ 2 * E) := by
          gcongr
          exact card_majorArcIndex_le (by linarith)
      _ = 24 * Q ^ 3 * N * E := by
          field_simp
  have hPle : ‖(P : ℂ)‖ ≤ ∑' q, |singularSeriesTerm 0 q| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_abs_singularSeriesTerm_le_tsum_abs_singularSeriesTerm_zero_left N _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P * J) _).trans (add_le_add harcs ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul hPle (norm_integral_sum_expTwoPiI_pow_three_mul_sub_sq_div_two_le hQ hQ2)
    (norm_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)

/-- **The major arcs.** Assume Siegel–Walfisz. For all real `A` and `B` there is a constant `C > 0`
such that, with `Q = (log N)^B`, for every `N` with `2 Q³ < N`,
`|∫_𝔐 S(α)³ e(-Nα) dα - (∑_{q ≤ Q} μ(q) c_q(N) / φ(q)³) N² / 2| ≤ C N² ((log N)^(-A) + Q^(-2))`,
where `𝔐` is the union of the major arcs `|α - a/q| ≤ Q/N` with `q ≤ Q`. -/
theorem SiegelWalfiszBound.exists_norm_setIntegral_majorArcs_sub_le
    (hSW : SiegelWalfiszBound) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 * (log N ^ B) ^ 3 < N →
      ‖(∫ α in majorArcs N (log N ^ B), primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        ((∑ q ∈ Icc 1 ⌊log N ^ B⌋₊, singularSeriesTerm N q : ℝ) : ℂ) * (N ^ 2 / 2)‖ ≤
        C * N ^ 2 * (1 / log N ^ A + 1 / (log N ^ B) ^ 2) := by
  -- The approximation on the arcs is used with the exponent `A + 4 B`: there are at most `Q²`
  -- arcs, each of length `2Q/N`, and the approximation error grows by a factor `1 + Q`.
  obtain ⟨K, hK, hmajor⟩ := hSW.primeExpSum_majorArc (A + 4 * B) (max B 1)
    (zero_lt_one.trans_le (le_max_right B 1))
  set M := ∑' q, |singularSeriesTerm 0 q|
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨48 * K + M, by positivity, fun N hN ↦ ?_⟩
  set Q := log N ^ B with hQdef
  rcases lt_or_ge Q 1 with hQ | hQ
  · -- There are no major arcs, and the truncated series is empty.
    rw [majorArcs_eq_empty_of_lt_one hQ, Nat.floor_eq_zero.2 hQ]
    simp only [Measure.restrict_empty, integral_zero_measure, Icc_eq_empty_of_lt zero_lt_one,
      sum_empty, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
    positivity
  have hN3 : 3 ≤ N := by
    have : (2 : ℝ) < N := by linarith [one_le_pow₀ hQ (n := 3)]
    exact_mod_cast this
  have hL1 : 1 ≤ log N := (one_lt_log_of_three_le (by exact_mod_cast hN3)).le
  have hL : 0 < log N := by linarith
  have hN0 : (0 : ℝ) < N := by positivity
  have hE : 0 ≤ K * (2 * Q) * N / log N ^ (A + 4 * B) := by positivity
  refine (norm_setIntegral_majorArcs_sub_le_of_forall hQ hN hE fun p hp β hβ ↦ ?_).trans ?_
  · obtain ⟨hq1, hqQ, -, -, hgcd⟩ := mem_majorArcIndex.1 hp
    refine (hmajor N N p.1 p.2 β le_rfl hq1
      (hqQ.trans (rpow_le_rpow_of_exponent_le hL1 (le_max_left B 1))) hgcd).trans ?_
    have : |β| * N ≤ Q := by rwa [← le_div_iff₀ hN0]
    gcongr
    linarith
  · have hpow : log N ^ (A + 4 * B) = log N ^ A * Q ^ 4 := by
      rw [rpow_add hL, mul_comm 4 B, rpow_mul hL.le, ← hQdef]
      norm_cast
    calc _ = 48 * K * N ^ 2 * (1 / log N ^ A) + M * N ^ 2 * (1 / Q ^ 2) := by
          rw [hpow]
          field_simp
          ring
      _ ≤ (48 * K + M) * N ^ 2 * (1 / log N ^ A) + (48 * K + M) * N ^ 2 * (1 / Q ^ 2) := by
          gcongr <;> linarith
      _ = _ := by ring

/-! ### The asymptotic formula -/

/-- `r(N)` is the sum of the integrals of `S(α)³ e(-Nα)` over the major and the minor arcs. -/
theorem threePrimeWeight_eq_setIntegral_majorArcs_add_minorArcs (N : ℕ) (Q : ℝ) :
    (threePrimeWeight N : ℂ) =
      (∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) +
        ∫ α in minorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α)) := by
  have hper : Function.Periodic (fun α ↦ primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) 1 :=
    fun α ↦ by
      have h : -(N * (α + 1)) = -(N * α) + ((-N : ℤ) : ℝ) := by
        push_cast
        ring
      simp only [primeExpSum_periodic N α, h, expTwoPiI_add_intCast]
  rw [threePrimeWeight_eq_integral, ← setIntegral_arcInterval (N := N) (Q := Q) hper,
    ← majorArcs_union_minorArcs, setIntegral_union disjoint_majorArcs_minorArcs
      measurableSet_minorArcs
      (integrableOn_primeExpSum_pow_three_mul majorArcs_subset_arcInterval)
      (integrableOn_primeExpSum_pow_three_mul minorArcs_subset_arcInterval)]

/-- For every real `B`, `2 (log N)^(3B) < N` for all large `N`. -/
private theorem eventually_two_mul_log_rpow_pow_three_lt (B : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, 2 * (log N ^ B) ^ 3 < N := by
  have h := ((isLittleO_log_rpow_rpow_atTop (B * 3) one_pos).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [h, Filter.eventually_gt_atTop 0] with N hN hN0
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  simp only [Function.comp_apply, rpow_one] at hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hN0'.le,
    rpow_mul (log_natCast_nonneg N)] at hN
  norm_cast at hN ⊢
  linarith

/-- The asymptotic formula with a nonnegative exponent `D`, for the `N` with `2 Q³ < N`, where
`Q = (log N)^(2 D + 10)`. The error is the sum of the errors of the major arcs, of the minor arcs
and of the truncation of the singular series, each `O(N² (log N)^(-D))`. -/
private theorem SiegelWalfiszBound.exists_abs_threePrimeWeight_sub_le_of_lt
    (hSW : SiegelWalfiszBound) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → 2 * (log N ^ (2 * D + 10)) ^ 3 < N →
      |threePrimeWeight N - singularSeries N / 2 * N ^ 2| ≤ C * (N ^ 2 / log N ^ D) := by
  obtain ⟨C₁, hC₁, hmajor⟩ := hSW.exists_norm_setIntegral_majorArcs_sub_le D (2 * D + 10)
  obtain ⟨C₂, hseries⟩ := exists_abs_sum_singularSeriesTerm_sub_le
  refine ⟨2 * C₁ + 2688 * log 4 + C₂ / 2, fun N hN3 hN ↦ ?_⟩
  have hL1 : 1 ≤ log N := (one_lt_log_of_three_le (by exact_mod_cast hN3)).le
  have hL : 0 < log N := by linarith
  have hsave {s : ℝ} (hs : s ≤ -D) : log N ^ s ≤ 1 / log N ^ D := by
    rw [one_div, ← rpow_neg hL.le]
    exact rpow_le_rpow_of_exponent_le hL1 hs
  have h₁ := hmajor N hN
  have h₃ := hseries N (log N ^ (2 * D + 10)) (by positivity)
  have hC₂ : 0 ≤ C₂ := by
    simpa using (le_div_iff₀ (by positivity)).1 ((abs_nonneg _).trans h₃)
  set Q := log N ^ (2 * D + 10) with hQ
  set P := ∑ q ∈ Icc 1 ⌊Q⌋₊, singularSeriesTerm N q
  have h₂ : ‖∫ α in minorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))‖ ≤
      2688 * log 4 * N ^ 2 * (1 / log N ^ D) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, norm_pow, norm_expTwoPiI, mul_one]
    refine (setIntegral_norm_primeExpSum_pow_three_minorArcs_le hN.le).trans ?_
    gcongr
    exact hsave (by linarith)
  have hQ2 : 1 / Q ^ 2 ≤ 1 / log N ^ D := by
    rw [hQ, ← rpow_mul_natCast hL.le, one_div, ← rpow_neg hL.le]
    exact hsave (by push_cast; linarith)
  have hsqrt : 1 / √Q ≤ 1 / log N ^ D := by
    rw [hQ, sqrt_eq_rpow, ← rpow_mul hL.le, one_div, ← rpow_neg hL.le]
    exact hsave (by linarith)
  have hsplit : ((threePrimeWeight N - singularSeries N / 2 * N ^ 2 : ℝ) : ℂ) =
      ((∫ α in majorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) -
        (P : ℂ) * (N ^ 2 / 2)) +
      (∫ α in minorArcs N Q, primeExpSum N α ^ 3 * expTwoPiI (-(N * α))) +
      ((P - singularSeries N : ℝ) : ℂ) * ((N ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, threePrimeWeight_eq_setIntegral_majorArcs_add_minorArcs N Q]
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit]
  calc _ ≤ C₁ * N ^ 2 * (1 / log N ^ D + 1 / log N ^ D) +
        2688 * log 4 * N ^ 2 * (1 / log N ^ D) + C₂ * (1 / log N ^ D) * (N ^ 2 / 2) := by
        refine norm_add₃_le.trans (add_le_add (add_le_add (h₁.trans (by gcongr)) h₂) ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity)]
        gcongr
        exact h₃.trans (by rw [div_eq_mul_one_div]; gcongr)
    _ = _ := by ring

/-- **The asymptotic formula for `r(N)`.** Assume Siegel–Walfisz. For every real `A` there is a
constant `C > 0` such that for every `N ≥ 2`,
`|r(N) - ½ 𝔖(N) N²| ≤ C N² (log N)^(-A)`. -/
theorem SiegelWalfiszBound.threePrimeWeight_asymptotic (hSW : SiegelWalfiszBound) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |threePrimeWeight N - singularSeries N / 2 * N ^ 2| ≤ C * N ^ 2 / log N ^ A := by
  obtain ⟨C₀, hC₀⟩ := hSW.exists_abs_threePrimeWeight_sub_le_of_lt (le_max_right A 0)
  -- The finitely many `N` that are not large are absorbed in the constant.
  have h : (fun N : ℕ ↦ threePrimeWeight N - singularSeries N / 2 * N ^ 2) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ 2 / log N ^ A := by
    refine Asymptotics.IsBigO.of_bound |C₀| ?_
    filter_upwards [eventually_two_mul_log_rpow_pow_three_lt (2 * max A 0 + 10),
      Filter.eventually_ge_atTop 3] with N hN hN3
    have hL1 : 1 ≤ log N := (one_lt_log_of_three_le (by exact_mod_cast hN3)).le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine (hC₀ N hN3 hN).trans ?_
    gcongr
    · exact le_abs_self C₀
    · exact le_max_left A 0
  obtain ⟨C, hC, hle⟩ := Asymptotics.bound_of_isBigO_nat_atTop h
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hL : 0 < log N := log_pos (by exact_mod_cast hN)
  have hpos : 0 < (N : ℝ) ^ 2 / log N ^ A := by positivity
  simpa only [Real.norm_eq_abs, abs_of_pos hpos, mul_div_assoc] using hle hpos.ne'

end TauCeti
