/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LawOfTheIteratedLogarithm.TruncationRemainder
public import TauCeti.Probability.Moments.Bernstein.Maximal
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.LawOfTheIteratedLogarithm.BoundedParts

/-!
# The upper half of the Hartman–Wintner law of the iterated logarithm

Let `X 0, X 1, …` be independent real random variables with mean `0`, let
`S n = ∑ k < n, X k` and `a n = √(2 * n * log (log n))`. This file proves the upper half of the
law of the iterated logarithm in two steps.

*Bounded summands.* Let `B` be a monotone sequence with `B n → ∞`, the clock, such that
`∑ k < n, E[X k ^ 2] ≤ v * B n`, and suppose that, for large `n`, every summand `X k` with
`k < n` is at most `η * √(B n / log (log (B n)))`. If `c > 0` satisfies
`v + √2 / 3 * η * c < c ^ 2`, then almost surely `S n < c * √(2 * B n * log (log (B n)))` for all
large `n`. The proof is Kolmogorov's: for `θ > 1` close to `1`, all `n` in the block
`θ ^ j ≤ B n ≤ θ ^ (j + 1)` are at most the last index `N` with `B N ≤ θ ^ (j + 1)`, the maximal
Bernstein inequality bounds the probability that some `S k` with `k ≤ N` reaches
`c * √(2 * θ ^ j * log (log (θ ^ j)))` by `(j * log θ) ^ (-ρ)` for some `ρ > 1`, and the first
Borel–Cantelli lemma shows that almost surely this happens for only finitely many `j`. As `η → 0`
the admissible `c` approach `√v`; summands bounded by `o(√(B n / log (log (B n))))` satisfy the
hypothesis for every `η > 0`, so for them every `c > √v` is admissible. The clock `B n = n` serves
summands with `E[X k ^ 2] ≤ v`; the clock `B n = ∑ k < n, E[X k ^ 2]` gives Kolmogorov's law of
the iterated logarithm.

*Identically distributed summands.* If the `X k` are moreover identically distributed with
`E[X 0 ^ 2] = σ ^ 2 < ∞`, no bound on the summands is needed: truncating `X k` at
`η * √(k / log (log k))` and recentring (`TauCeti.Probability.centeredTruncation`) gives
bounded parts to which the first step applies with `B n = n` and `v = σ ^ 2`, while the partial
sums of the remainders are almost surely `o(a n)`
(`TauCeti.Probability.ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log`).
Letting `η → 0` shows that almost surely the upper limit of `S n / a n` is at most `σ`, and,
applied to `-X`, that the lower limit is at least `-σ`. Upper and lower limits are taken in
`EReal`, where an unbounded sequence has upper limit `⊤`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_two_mul_log_log`: the bound for
  bounded summands along a clock `B`;
* `TauCeti.Probability.ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib`: almost surely
  `limsup S n / a n ≤ σ` for independent identically distributed summands;
* `TauCeti.Probability.ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib`: almost
  surely `-σ ≤ liminf S n / a n`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §2, pp. 132–133.
* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology NNReal ENNReal
open TauCeti.Probability (partialSum partialSum_apply)

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The Bernstein bound for one block.** Let `X k`, `k < N`, be independent with mean `0`,
`∑ k < N, E[X k ^ 2] ≤ v * y` and `X k ≤ η * √(y / log (log y))`, where `η > 0` and `c ≥ 0`,
and let `D ≥ v + √2 / 3 * η * c`. For `1 ≤ x ≤ y`, the probability that some `S k`, `k ≤ N`, reaches
`c * √(2 * x * log (log x))` is at most `exp (-(c ^ 2 / D * (x / y) * log (log x)))`. -/
private theorem measureReal_exists_partialSum_ge_le (h_indep : iIndepFun X P) {N : ℕ}
    (hX : ∀ k < N, MemLp (X k) 2 P) (hmean : ∀ k < N, P[X k] = 0) {v η c D x y : ℝ}
    (hv : ∑ k ∈ range N, ∫ ω, X k ω ^ 2 ∂P ≤ v * y) (hη : 0 < η) (hc : 0 ≤ c)
    (hD : v + √2 / 3 * η * c ≤ D) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hb : ∀ k < N, ∀ᵐ ω ∂P, X k ω ≤ η * √(y / log (log y))) :
    P.real {ω | ∃ k ≤ N, c * √(2 * x * log (log x)) ≤ partialSum X k ω} ≤
      exp (-(c ^ 2 / D * (x / y) * log (log x))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  set V := ∑ k ∈ range N, ∫ ω, X k ω ^ 2 ∂P
  have hV0 : 0 ≤ V := sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_left (hV0.trans hv) hy0
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  -- If `c = 0` or `log (log x) ≤ 0`, the bound is at least `1`.
  by_cases h : 0 < c ∧ 0 < log (log x)
  swap
  · refine measureReal_le_one.trans (one_le_exp (neg_nonneg.2 ?_))
    rcases not_and_or.1 h with h | h
    · simp [(not_lt.1 h).antisymm hc]
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
  obtain ⟨hcpos, hLx⟩ := h
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hlx : 0 < log x := (log_nonneg hx).lt_of_ne fun h ↦ by simp [← h] at hLx
  have hLy : log (log x) ≤ log (log y) := log_le_log hlx (log_le_log hx0 hxy)
  have hLy0 : 0 < log (log y) := hLx.trans_le hLy
  set b := η * √(y / log (log y))
  set ε := c * √(2 * x * log (log x)) with hε_def
  have hε0 : 0 < ε := mul_pos hcpos (sqrt_pos.2 (mul_pos (mul_pos two_pos hx0) hLx))
  -- `b * ε ≤ √2 * η * c * y`, since `x * log (log x) ≤ y * log (log y)`.
  have hbε : b * ε ≤ √2 * η * c * y := by
    have hsq : √(y / log (log y)) * √(2 * x * log (log x)) ≤ √2 * y := by
      rw [← sqrt_mul (by positivity)]
      calc √(y / log (log y) * (2 * x * log (log x)))
          ≤ √(y / log (log y) * (2 * y * log (log y))) :=
            sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul
              (mul_le_mul_of_nonneg_left hxy zero_le_two) hLy hLx.le (by positivity))
              (by positivity))
        _ = √2 * y := by
            rw [show y / log (log y) * (2 * y * log (log y)) = 2 * y ^ 2 by
              field_simp, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq hy0.le]
    calc b * ε = η * c * (√(y / log (log y)) * √(2 * x * log (log x))) := by ring
      _ ≤ η * c * (√2 * y) := by gcongr
      _ = √2 * η * c * y := by ring
  have hden : 2 * (V + b * ε / 3) ≤ 2 * (y * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hD hy0.le]
  have hε2 : ε ^ 2 = c ^ 2 * (2 * x * log (log x)) := by
    rw [hε_def, mul_pow, sq_sqrt (by positivity)]
  refine (h_indep.measureReal_exists_partialSum_ge_le_of_ae_le hX hmean hb hε0.le).trans
    (exp_le_exp.2 ?_)
  rw [neg_div, neg_le_neg_iff]
  calc c ^ 2 / D * (x / y) * log (log x) = ε ^ 2 / (2 * (y * D)) := by
        rw [hε2]
        field_simp
    _ ≤ ε ^ 2 / (2 * (V + b * ε / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden

/-- **One block of Kolmogorov's upper bound.** Let `X` be independent with mean `0`, let `B` be
monotone with `B n → ∞` and `∑ k < n, E[X k ^ 2] ≤ v * B n`, and let `η > 0`, `c ≥ 0`,
`D ≥ v + √2 / 3 * η * c` and `θ > 1`. Suppose that `X k ≤ η * √(B n / log (log (B n)))` for
`k < n` whenever `n ≥ n₀`, and that `B n₀ ≤ θ ^ j` with `j ≥ 1`. Then the probability that some
`n` with `θ ^ j ≤ B n ≤ θ ^ (j + 1)` has `c * √(2 * B n * log (log (B n))) ≤ S n` is at most
`(j * log θ) ^ (-(c ^ 2 / D / θ))`. -/
private theorem measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) {B : ℕ → ℝ} (hBmono : Monotone B)
    (hBtop : Tendsto B atTop atTop) {v η c D θ : ℝ}
    (hv : ∀ n, ∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P ≤ v * B n) (hη : 0 < η) (hc : 0 ≤ c)
    (hD : v + √2 / 3 * η * c ≤ D) (hθ : 1 < θ) {n₀ j : ℕ}
    (hb : ∀ n ≥ n₀, ∀ k < n, ∀ᵐ ω ∂P, X k ω ≤ η * √(B n / log (log (B n))))
    (hjn₀ : B n₀ ≤ θ ^ j) (hj : 1 ≤ j) :
    P.real {ω | ∃ n, θ ^ j ≤ B n ∧ B n ≤ θ ^ (j + 1) ∧
        c * √(2 * B n * log (log (B n))) ≤ ∑ k ∈ range n, X k ω} ≤
      ((j : ℝ) * log θ) ^ (-(c ^ 2 / D / θ)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hθj1 : θ ^ j ≤ θ ^ (j + 1) := pow_le_pow_right₀ hθ.le (Nat.le_succ j)
  have hjθ : 0 < (j : ℝ) * log θ := mul_pos (by exact_mod_cast hj) (log_pos hθ)
  -- `N` is the last index with `B N ≤ θ ^ (j + 1)`; it bounds every `n` of the block.
  obtain ⟨N, -, hNu, hN⟩ := hBtop.exists_le_lt_succ (a := 0) (x := θ ^ (j + 1))
    ((hBmono (Nat.zero_le n₀)).trans (hjn₀.trans hθj1))
  have hnN (n : ℕ) (hn : B n ≤ θ ^ (j + 1)) : n ≤ N :=
    not_lt.1 fun h ↦ (hN.trans_le (hBmono h)).not_ge hn
  -- If `B N < θ ^ j`, the block is empty.
  rcases lt_or_ge (B N) (θ ^ j) with hNx | hxN
  · refine (measureReal_mono (s₂ := ∅) ?_).trans
      (by rw [measureReal_empty]; exact rpow_nonneg hjθ.le _)
    rintro ω ⟨n, hjn, hnu, -⟩
    exact hNx.not_ge (hjn.trans (hBmono (hnN n hnu)))
  have hx1 : 1 ≤ θ ^ j := one_le_pow₀ hθ.le
  have hBN : 0 < B N := zero_lt_one.trans_le (hx1.trans hxN)
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X k ω)).trans (hv N)) hBN
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  -- If `j * log θ ≤ 1`, the bound is at least `1`.
  rcases le_or_gt ((j : ℝ) * log θ) 1 with hj1 | hj1
  · exact measureReal_le_one.trans
      (one_le_rpow_of_pos_of_le_one_of_nonpos hjθ hj1 (neg_nonpos.2 (by positivity)))
  have hsub : {ω | ∃ n, θ ^ j ≤ B n ∧ B n ≤ θ ^ (j + 1) ∧
      c * √(2 * B n * log (log (B n))) ≤ ∑ k ∈ range n, X k ω} ⊆
        {ω | ∃ k ≤ N, c * √(2 * θ ^ j * log (log (θ ^ j))) ≤ partialSum X k ω} := by
    rintro ω ⟨n, hjn, hnu, hn⟩
    refine ⟨n, hnN n hnu, le_trans (mul_le_mul_of_nonneg_left ?_ hc)
      (by rwa [partialSum_apply])⟩
    have hx1' : exp (-1) ≤ θ ^ j := (exp_le_one_iff.2 (by norm_num)).trans hx1
    simpa only [TauCeti.iteratedLogScale_def] using
      TauCeti.monotoneOn_iteratedLogScale hx1' (Set.mem_Ici.2 (hx1'.trans hjn)) hjn
  refine (measureReal_mono hsub).trans ((measureReal_exists_partialSum_ge_le h_indep
    (fun k _ ↦ hX k) (fun k _ ↦ hmean k) (hv N) hη hc hD hx1 hxN
    (hb N (hnN n₀ (hjn₀.trans hθj1)))).trans ?_)
  -- Since `B N ≤ θ * θ ^ j`, the exponent is at least `c ^ 2 / D / θ * log (log (θ ^ j))`.
  have hratio : θ⁻¹ ≤ θ ^ j / B N := by
    rw [le_div_iff₀ hBN, inv_mul_le_iff₀ (by linarith), ← pow_succ']
    exact hNu
  have hρle : c ^ 2 / D / θ ≤ c ^ 2 / D * (θ ^ j / B N) := by
    rw [div_eq_mul_inv (c ^ 2 / D) θ]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  rw [rpow_def_of_pos hjθ, ← log_pow, exp_le_exp]
  have hL : 0 ≤ log (log (θ ^ j)) := by
    rw [log_pow]
    exact log_nonneg hj1.le
  nlinarith [mul_le_mul_of_nonneg_right hρle hL]

/-- **Kolmogorov's upper bound for bounded summands.** Let `X` be an independent family of
square-integrable real random variables with mean `0`, and let `B` be monotone with `B n → ∞` and
`∑ k < n, E[X k ^ 2] ≤ v * B n`. Suppose that for large `n` every `X k` with `k < n` is almost
surely at most `η * √(B n / log (log (B n)))`. If `c > 0` and `v + √2 / 3 * η * c < c ^ 2`,
then almost surely `∑ k < n, X k < c * √(2 * B n * log (log (B n)))` for all large `n`. -/
theorem ae_eventually_sum_lt_mul_sqrt_two_mul_log_log (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) {B : ℕ → ℝ} (hBmono : Monotone B)
    (hBtop : Tendsto B atTop atTop) {v η c : ℝ}
    (hv : ∀ n, ∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P ≤ v * B n)
    (hb : ∀ᶠ n in atTop, ∀ k < n, ∀ᵐ ω ∂P, X k ω ≤ η * √(B n / log (log (B n))))
    (hc : 0 < c) (hcv : v + √2 / 3 * η * c < c ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∑ k ∈ range n, X k ω < c * √(2 * B n * log (log (B n))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  -- `η ≥ 0`, since otherwise `X 0` would be almost surely negative with mean `0`.
  have hη : 0 ≤ η := by
    obtain ⟨n, hn, hn1, hBn⟩ := (hb.and ((eventually_gt_atTop 0).and
      (hBtop.eventually_gt_atTop (exp 1)))).exists
    have hBn0 : 0 < B n := (exp_pos 1).trans hBn
    have h0 := integral_mono_ae ((hX 0).integrable one_le_two) (integrable_const _) (hn 0 hn1)
    rw [hmean 0, integral_const, probReal_univ, one_smul] at h0
    exact nonneg_of_mul_nonneg_left h0
      (sqrt_pos.2 (div_pos hBn0 (log_pos ((lt_log_iff_exp_lt hBn0).2 hBn))))
  -- Enlarge `η` to `η + t > 0`, keeping `v + √2 / 3 * (η + t) * c ≤ D < c ^ 2` for some `D > 0`.
  set t := (c ^ 2 - (v + √2 / 3 * η * c)) / c
  have ht : t * c = c ^ 2 - (v + √2 / 3 * η * c) := div_mul_cancel₀ _ hc.ne'
  have ht0 : 0 < t := div_pos (by linarith) hc
  have hsqrt2 : √2 / 3 < 1 := by
    rw [div_lt_one three_pos, sqrt_lt' three_pos]
    norm_num
  set D := max (v + √2 / 3 * (η + t) * c) (c ^ 2 / 2)
  have hD : 0 < D := lt_max_of_lt_right (by positivity)
  have hcD : 1 < c ^ 2 / D := (one_lt_div hD).2 (max_lt (by nlinarith) (by nlinarith))
  -- Blocks `θ ^ j ≤ B n ≤ θ ^ (j + 1)` of ratio `θ` with `1 < θ < c ^ 2 / D`, so that the
  -- exponent `ρ = c ^ 2 / D / θ` exceeds `1`.
  set θ := (1 + c ^ 2 / D) / 2 with hθ_def
  have hθ : 1 < θ := by linarith
  set ρ := c ^ 2 / D / θ
  have hρ : 1 < ρ := (one_lt_div (by linarith)).2 (by linarith)
  set E : ℕ → Set Ω := fun j ↦ {ω | ∃ n, θ ^ j ≤ B n ∧ B n ≤ θ ^ (j + 1) ∧
    c * √(2 * B n * log (log (B n))) ≤ ∑ k ∈ range n, X k ω}
  have hsum : Summable fun j : ℕ ↦ ((j : ℝ) * log θ) ^ (-ρ) := by
    simp_rw [mul_rpow (Nat.cast_nonneg _) (log_pos hθ).le]
    exact (summable_nat_rpow.2 (by linarith)).mul_right _
  have hθj : Tendsto (fun j : ℕ ↦ θ ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hθ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hb
  replace hn₀ (n : ℕ) (hn : n ≥ n₀) (k : ℕ) (hk : k < n) :
      ∀ᵐ ω ∂P, X k ω ≤ (η + t) * √(B n / log (log (B n))) := (hn₀ n hn k hk).mono fun ω hω ↦
    hω.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have hE : ∀ᶠ j : ℕ in atTop, P.real (E j) ≤ ((j : ℝ) * log θ) ^ (-ρ) := by
    filter_upwards [hθj.eventually_ge_atTop (B n₀), eventually_ge_atTop 1] with j hjn₀ hj
    exact measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le h_indep hX hmean hBmono hBtop hv
      (by positivity) hc.le (le_max_left _ _) hθ hn₀ hjn₀ hj
  -- First Borel–Cantelli lemma: almost surely only finitely many blocks fail.
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum hE]
    with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
  filter_upwards [hBtop.eventually_ge_atTop (θ ^ J)] with n hn
  obtain ⟨j, hjn, hnj⟩ := exists_nat_pow_near ((one_le_pow₀ hθ.le).trans hn) hθ
  have hJj : J ≤ j := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hθ).1 (hn.trans_lt hnj))
  exact not_le.1 fun h ↦ hJ j hJj ⟨n, hjn, hnj.le, h⟩

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The bounded parts in the Hartman–Wintner law.** Let `X` be independent and identically
distributed with `E[X 0 ^ 2] = v < ∞`, truncate `X k` at `η * √(k / log (log k))` and recentre.
If `η, c > 0` and `v + √2 / 3 * (2 * η) * c < c ^ 2`, then almost surely the partial sums of the
truncations are at most `c * √(2 * n * log (log n))` for all large `n`. -/
private theorem ae_eventually_sum_centeredTruncation_le (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hcv : ∫ ω, X 0 ω ^ 2 ∂P + √2 / 3 * (2 * η) * c < c ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∑ k ∈ range n,
      centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω ≤
        c * √(2 * n * log (log n)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set r : ℕ → ℝ≥0 := fun k ↦ (η * √(k / log (log k))).toNNReal
  have hXk (k : ℕ) : MemLp (X k) 2 P := (hident k).memLp_iff.2 hX
  have hYv (k : ℕ) : ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P ≤ ∫ ω, X 0 ω ^ 2 ∂P := by
    have h := (hXk k).integral_norm_centeredTruncation_sq_le (r k)
    simp only [Real.norm_eq_abs, sq_abs] at h
    refine h.trans_eq ?_
    simpa only [Function.comp_def, id] using
      ((hident k).comp (measurable_id.pow_const 2)).integral_eq
  -- For large `n`, the truncations with `k < n` are bounded by `2 * η * √(n / log (log n))`.
  have hYb : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P,
      centeredTruncation (X k) P (r k) ω ≤ 2 * η * √(n / log (log n)) := by
    filter_upwards [eventually_forall_lt_abs_centeredTruncation_le (X := X) (P := P) hη.le]
      with n hn k hk
    exact .of_forall fun ω ↦ (le_abs_self _).trans (hn k hk ω)
  -- Apply Kolmogorov's bound with the clock `B n = n`.
  have hYsum (n : ℕ) : ∑ k ∈ range n, ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P ≤
      (∫ ω, X 0 ω ^ 2 ∂P) * n :=
    (sum_le_sum fun k _ ↦ hYv k).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul, mul_comm])
  filter_upwards [(hindep.centeredTruncation r).ae_eventually_sum_lt_mul_sqrt_two_mul_log_log
    (fun k ↦ (hXk k).aestronglyMeasurable.memLp_centeredTruncation (r k))
    (fun k ↦ (hXk k).aestronglyMeasurable.integral_centeredTruncation (r k)) Nat.mono_cast
    tendsto_natCast_atTop_atTop hYsum hYb hc hcv] with ω hω
  exact hω.mono fun n hn ↦ hn.le

/-- For independent identically distributed summands with mean `0` and second moment `v` and for
`δ > 0`, almost surely `S n / √(2 * n * log (log n)) ≤ √v + 2 * δ` for all large `n`. -/
private theorem ae_eventually_sum_div_le_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) ≤
      √(∫ ω, X 0 ω ^ 2 ∂P) + 2 * δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set v := ∫ ω, X 0 ω ^ 2 ∂P
  have hv0 : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg _
  -- Truncate at level `η * √(k / log (log k))` with `2 * η * c = δ ^ 2`, `c = √v + δ`.
  set c := √v + δ with hc_def
  have hc : 0 < c := by positivity
  set η := δ ^ 2 / (2 * c) with hη_def
  have hη : 0 < η := by positivity
  have hcv : v + √2 / 3 * (2 * η) * c < c ^ 2 := by
    have hsqrt2 : √2 / 3 < 1 := by
      rw [div_lt_one three_pos, sqrt_lt' three_pos]
      norm_num
    have h2 : 2 * η * c = δ ^ 2 := by
      rw [hη_def]
      field_simp
    have hsq : √v ^ 2 = v := sq_sqrt hv0
    rw [mul_assoc, h2, hc_def]
    nlinarith [sqrt_nonneg v, sq_pos_of_pos hδ]
  -- The bounded parts are at most `c * √(2 * n * log (log n))`, and the remainders have partial
  -- sums `o(√(n * log (log n)))`.
  have hA := ae_eventually_sum_centeredTruncation_le hident hX hindep hη hc hcv
  have hR := ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log hident hX hη
  have hint (k : ℕ) : ∫ ω, X k ω ∂P = 0 := (hident k).integral_eq.trans hmean
  filter_upwards [hA, hR] with ω hAω hRω
  simp only [hint, sub_zero] at hRω
  filter_upwards [hAω, hRω.eventually (gt_mem_nhds hδ),
    TauCeti.tendsto_sqrt_mul_log_log.eventually_gt_atTop 0] with n hAn hRn hpos
  have hnL : 0 < (n : ℝ) * log (log n) := sqrt_pos.1 hpos
  have ha : √(n * log (log n)) ≤ √(2 * n * log (log n)) :=
    sqrt_le_sqrt (by nlinarith)
  have hapos : 0 < √(2 * n * log (log n)) := hpos.trans_le ha
  rw [div_lt_iff₀ hpos, sum_sub_distrib] at hRn
  rw [div_le_iff₀ hapos, ← sub_add_cancel (∑ k ∈ range n, X k ω)
    (∑ k ∈ range n, centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω)]
  nlinarith [mul_le_mul_of_nonneg_left ha hδ.le]

/-- **The upper half of the Hartman–Wintner law of the iterated logarithm.** Let `X 0, X 1, …`
be independent and identically distributed with `E[X 0] = 0` and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then
almost surely the upper limit of `(∑ k < n, X k) / √(2 * n * log (log n))`, taken in `EReal`, is
at most `σ`. -/
theorem ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop ≤
        (√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) := by
  set σ := √(∫ ω, X 0 ω ^ 2 ∂P)
  have h := ae_all_iff.2 fun m : ℕ ↦ ae_eventually_sum_div_le_of_identDistrib hident hX hmean
    hindep (δ := 1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun m : ℕ ↦ ((σ + 2 * (1 / ((m : ℝ) + 1)) : ℝ) : EReal)) atTop
      (𝓝 (σ : EReal)) := by
    have h0 := tendsto_const_nhds (x := σ) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
    rw [mul_zero, add_zero] at h0
    exact (continuous_coe_real_ereal.tendsto σ).comp h0
  exact ge_of_tendsto' hlim fun m ↦ limsup_le_of_le (by isBoundedDefault)
    ((hω m).mono fun n hn ↦ EReal.coe_le_coe_iff.2 hn)

/-- **The lower limit in the Hartman–Wintner law is at least `-σ`.** Let `X 0, X 1, …` be
independent and identically distributed with `E[X 0] = 0` and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then
almost surely the lower limit of `(∑ k < n, X k) / √(2 * n * log (log n))`, taken in `EReal`, is
at least `-σ`. -/
theorem ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, -(√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) ≤ liminf (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop := by
  have h := ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib (X := -X)
    (fun k ↦ (hident k).comp measurable_neg) hX.neg (by simpa [integral_neg] using hmean)
    (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div, EReal.coe_neg, neg_sq] at hω
  rw [EReal.neg_le, ← EReal.limsup_neg]
  exact hω

end TauCeti.Probability
