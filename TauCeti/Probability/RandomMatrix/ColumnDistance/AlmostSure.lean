/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SingularValues.RowDistance
public import TauCeti.Analysis.Matrix.SpectralMeasure.SingularValues
public import TauCeti.Probability.RandomMatrix.ColumnDistance.Truncation
public import TauCeti.Probability.RandomMatrix.ShiftedMatrix
import TauCeti.Analysis.Matrix.SpectralMeasure.LogarithmicTail
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Almost-sure row distances of shifted matrices with i.i.d. entries

Let `Y n` be an `(n + 1) × (n + 1)` array of independent entries with a common law `μ` on `ℂ`, of
variance `v = ∫ ‖w - ∫ w dμ‖² dμ`, and let `A n = D n + (n + 1)^(-1/2) • Y n` for deterministic
matrices `D n`, as in `Matrix.addInvSqrtCardSmulEntries`. The arrays of different sizes may be
coupled arbitrarily. This file shows that almost surely, for all large `n` and every
`k ≥ 2 ⌈(n + 1)^(7/8)⌉₊`, each of the first `n + 1 - k` rows of `A n` has distance at least
`√v / 8 · √((k + 1) / (n + 1))` from the span of the other rows among them. By
`Matrix.le_singularValues_rev_of_le_infDist_row_span` the singular values of `A n`, counted from
the smallest, are then eventually at least `√v / 16 · (i + 1) / (n + 1)` from index
`i ≥ 4 ⌈(n + 1)^(7/8)⌉₊` on.

The row distances discharge the hypothesis `hrow` of `Matrix.log_tail_zero_of_row_distances`, and
the intermediate singular values discharge the linear lower bound in the hypothesis `hbound` of
`Matrix.log_tail_zero_of_singularValues_lower_bounds`. Since
`(n + 1)^(7/8) log (n + 1) / (n + 1) → 0`, the only further input needed for the logarithmic tails
at zero of the singular-value measures of `A n` to vanish, as Girko's hermitization requires, is
a polynomial lower bound `(n + 1)^(-B)` on the least singular value. The file proves this
reduction both for an almost-sure eventual bound and for a summable bound on the probabilities
that the least singular value is smaller, the form given by least-singular-value tail estimates.

No moment of `μ` is assumed. If `‖w‖²` is not `μ`-integrable, the Bochner integral `v` is zero and
the bounds are trivial; the content is for laws of finite nonzero variance.

## Main results

* `TauCeti.Probability.ae_eventually_le_infDist_row_span_addInvSqrtCardSmulEntries`: almost surely,
  for all large `n` and every `k ≥ 2 ⌈(n + 1)^(7/8)⌉₊`, each of the first `n + 1 - k` rows of `A n`
  is at distance at least `√v / 8 · √((k + 1) / (n + 1))` from the span of the other ones.
* `TauCeti.Probability.ae_eventually_le_singularValues_rev_addInvSqrtCardSmulEntries`: almost
  surely, for all large `n`, the singular value of `A n` at index `i` counted from the smallest is
  at least `√v / 16 · (i + 1) / (n + 1)` whenever `i ≥ 4 ⌈(n + 1)^(7/8)⌉₊`.
* `TauCeti.Probability.ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries`: if
  `v > 0` and almost surely the least singular value of `A n` is eventually at least
  `(n + 1)^(-B)`, then almost surely, for every `ε > 0` there is `a > 0` such that the integral
  of `-log` over `(0, a)` against the singular-value measure of `A n` is eventually at most `ε`.
* `ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries_of_measureReal_le`, in the
  same namespace: the same conclusion when `v > 0` and the probability that the least singular
  value of `A n` is less than `(n + 1)^(-B)` is eventually at most `b n` for a summable
  sequence `b`.

## Implementation notes

For each size the bound
`ProbabilityTheory.HasLaw.measureReal_exists_infDist_row_span_add_smul_lt_le_of_pi` is applied to
the conditional law `μ[|S]` on the closed ball `S` of radius `R = (n + 1)^(1/8)` about the mean of
`μ`, with deviation bound `2R`, `M + 1 = ⌈R ^ 7⌉₊` and `ε = 1/2`. Chebyshev's inequality gives
`μ Sᶜ ≤ v / R²`, so the binomial term is at most `(e (n + 1) μ Sᶜ / (M + 1))^(M + 1)`, which is at
most `2^(-(M + 1))`. The conditional variances tend to `v`
(`MeasureTheory.MemLp.tendsto_integral_norm_sub_integral_sq_cond`), so the exponent of the
concentration term is of order `v² R³`. Both terms are eventually at most `(n + 1)^(-4)`, the
bad events have probabilities at most `3 / (n + 1)²`, and the Borel–Cantelli lemma concludes. The
summation over the numbers of deleted rows and the passage to singular values follow the complex
Ginibre case `TauCeti.Probability.ae_eventually_le_singularValues_rev_shifted_ginibreComplex`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Communications in Contemporary
  Mathematics 10 (2008), Proposition 5.1.
* C. Bordenave and D. Chafaï, *Around the circular law*, Probability Surveys 9 (2012),
  Lemma 4.13 and §4.2.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Module Set Submodule WithLp ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℂ} [IsProbabilityMeasure μ]

/-- The binomial term of the truncation bound: if `R ^ 8 = n + 1`, `p ≤ v / R²` and `R ^ 7 ≤ q`,
then `(n + 1).choose q * p ^ q ≤ (n + 1)⁻⁴` once `R` is large compared with `v`. -/
private theorem choose_mul_pow_le {n q : ℕ} {R v p : ℝ} (hN : R ^ 8 = n + 1) (hR : 2 ≤ R)
    (hRv : 2 * Real.exp 1 * v ≤ R) (hq : R ^ 7 ≤ q) (hp₀ : 0 ≤ p) (hp : p ≤ v / R ^ 2) :
    ((n + 1).choose q : ℝ) * p ^ q ≤ (((n : ℝ) + 1) ^ 4)⁻¹ := by
  have hR₀ : 0 < R := by linarith
  have hq₀ : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hfac := Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q
  -- The binomial term is at most `(e (n + 1) p / q) ^ q ≤ (1 / 2) ^ q`.
  have hratio : Real.exp 1 * ((n : ℝ) + 1) * p / q ≤ 1 / 2 := by
    rw [div_le_iff₀ hq₀]
    calc Real.exp 1 * ((n : ℝ) + 1) * p ≤ Real.exp 1 * R ^ 8 * (v / R ^ 2) := by
          rw [hN]; gcongr
      _ = Real.exp 1 * v * R ^ 6 := by field_simp
      _ ≤ 1 / 2 * R ^ 7 := by nlinarith [pow_pos hR₀ 6]
      _ ≤ 1 / 2 * q := by gcongr
  have hhalf : ((n + 1).choose q : ℝ) * p ^ q ≤ (1 / 2) ^ q := by
    calc ((n + 1).choose q : ℝ) * p ^ q ≤ ((n : ℝ) + 1) ^ q / q.factorial * p ^ q := by
          gcongr
          exact_mod_cast Nat.choose_le_pow_div q (n + 1)
      _ = (((n : ℝ) + 1) * p / q) ^ q * ((q : ℝ) ^ q / q.factorial) := by
          rw [div_pow, mul_pow]
          field_simp
      _ ≤ (((n : ℝ) + 1) * p / q) ^ q * Real.exp 1 ^ q := by
          rw [Real.exp_one_pow]; gcongr
      _ = (Real.exp 1 * ((n : ℝ) + 1) * p / q) ^ q := by rw [← mul_pow]; ring_nf
      _ ≤ (1 / 2) ^ q := by gcongr
  refine hhalf.trans ?_
  -- `(n + 1) ^ 4 = R ^ 32 ≤ 2 ^ q`, since `32 log R ≤ 32 R ≤ R ^ 7 / 2 ≤ q log 2`.
  have hlog : Real.log (R ^ 32) ≤ Real.log (2 ^ q) := by
    rw [Real.log_pow, Real.log_pow]
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hR6 : (64 : ℝ) ≤ R ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ R ^ 6 := by gcongr
    calc ((32 : ℕ) : ℝ) * Real.log R ≤ 32 * R := by
          push_cast; linarith [Real.log_le_self hR₀.le]
      _ ≤ R ^ 7 * (1 / 2) := by nlinarith [hR6]
      _ ≤ q * Real.log 2 := mul_le_mul hq h2 (by norm_num) hq₀.le
  have hpow := (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog
  rw [_root_.one_div_pow, ← hN, ← pow_mul, one_div]
  exact inv_anti₀ (by positivity) hpow

/-- The concentration term of the truncation bound with `ε = 1 / 2` and `K = 16 R² / v`: if
`R ^ 8 = n + 1` and `R ^ 7 ≤ q ≤ d`, its exponential is at most `(n + 1)⁻⁴` once `R` is large
compared with `v` and `1 / v`. -/
private theorem exp_neg_min_le {n q d : ℕ} {R v K : ℝ} (hN : R ^ 8 = n + 1) (hR : 2 ≤ R)
    (hv : 0 < v) (hK : K = 16 * R ^ 2 / v) (hvR : v ≤ 16 * R)
    (hvR' : 4932501504 ≤ v ^ 2 * R) (hq : R ^ 7 ≤ q) (hd : q ≤ d) :
    Real.exp (-(1 / 150528) * min ((1 / 2) ^ 2 * d / K ^ 2) (1 / 2 * d / K)) ≤
      (((n : ℝ) + 1) ^ 4)⁻¹ := by
  have hR₀ : 0 < R := by linarith
  have hK₀ : 0 < K := by rw [hK]; positivity
  have hdq : (q : ℝ) ≤ d := by exact_mod_cast hd
  -- Both arguments of the minimum are at least `X = v² R³ / 1024`.
  set X := v ^ 2 * R ^ 3 / 1024
  have hX₁ : X ≤ (1 / 2) ^ 2 * d / K ^ 2 := by
    have h : X * K ^ 2 = R ^ 7 / 4 := by rw [hK]; field_simp; ring
    rw [le_div_iff₀ (by positivity), h]
    linarith
  have hX₂ : X ≤ 1 / 2 * d / K := by
    have h : X * K = v * R ^ 5 / 64 := by rw [hK]; field_simp; ring
    rw [le_div_iff₀ hK₀, h]
    have : v * R ^ 5 ≤ 32 * R ^ 7 := by
      have hR2 : v ≤ 32 * R ^ 2 := by nlinarith
      calc v * R ^ 5 ≤ 32 * R ^ 2 * R ^ 5 := by gcongr
        _ = 32 * R ^ 7 := by ring
    linarith
  -- Moreover `X / 150528 ≥ 32 R ≥ 32 log R = 4 log (n + 1)`.
  have hlog : 32 * Real.log R ≤ 1 / 150528 * X := by
    have h : 32 * R ≤ 1 / 150528 * X := by
      have : 4932501504 * R ^ 2 ≤ v ^ 2 * R ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hvR' (sq_nonneg R)]
      simp only [X]
      nlinarith
    linarith [Real.log_le_self hR₀.le]
  calc Real.exp (-(1 / 150528) * min ((1 / 2) ^ 2 * d / K ^ 2) (1 / 2 * d / K))
      ≤ Real.exp (-(32 * Real.log R)) := by
        gcongr
        nlinarith [le_min hX₁ hX₂]
    _ = (((n : ℝ) + 1) ^ 4)⁻¹ := by
        rw [Real.exp_neg, ← hN, ← pow_mul, show (32 : ℝ) = ((8 * 4 : ℕ) : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]

/-- The threshold of the truncation bound with `ε = 1 / 2`, `σ = √v / 2` and scale
`(n + 1)^(-1/2)` is at least `√v / 8 · √((k + 1) / (n + 1))` when `1 ≤ q` and `2 q ≤ k`. -/
private theorem sqrt_div_le_threshold {n k q : ℕ} {v : ℝ} (hq : 1 ≤ q) (hk : 2 * q ≤ k) :
    √v / 8 * √(((k : ℝ) + 1) / (n + 1)) ≤
      ‖Complex.ofReal (√((n : ℝ) + 1))⁻¹‖ * ((1 - 1 / 2) * (√v / 2) * √((k - q : ℕ) : ℝ)) := by
  have hk4 : ((k : ℝ) + 1) ≤ 4 * ((k - q : ℕ) : ℝ) := by
    have h₁ : (2 * q : ℝ) ≤ k := by exact_mod_cast hk
    have h₂ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [Nat.cast_sub (by omega)]
    linarith
  have hsqrt : √((k : ℝ) + 1) ≤ 2 * √((k - q : ℕ) : ℝ) := by
    calc √((k : ℝ) + 1) ≤ √(4 * ((k - q : ℕ) : ℝ)) := Real.sqrt_le_sqrt hk4
      _ = 2 * √((k - q : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.sqrt_div (by positivity)]
  calc √v / 8 * (√((k : ℝ) + 1) / √((n : ℝ) + 1))
      ≤ √v / 8 * (2 * √((k - q : ℕ) : ℝ) / √((n : ℝ) + 1)) := by gcongr
    _ = (√((n : ℝ) + 1))⁻¹ * ((1 - 1 / 2) * (√v / 2) * √((k - q : ℕ) : ℝ)) := by ring

/-- The finite-size bound: with the truncation radius `R`, `R ^ 8 = n + 1`, large compared with
`v` and `1 / v`, the probability that one of the first `n + 1 - k` rows of
`D + (n + 1)^(-1/2) • Y` is closer than `√v / 8 · √((k + 1) / (n + 1))` to the span of the other
ones is at most `3 / (n + 1)³` for every `k` from `2 ⌈R ^ 7⌉₊` to `n + 1`. -/
private theorem measureReal_exists_infDist_row_span_lt_le {n : ℕ}
    {Y : Ω → Fin (n + 1) × Fin (n + 1) → ℂ} (hY : HasLaw Y (Measure.pi fun _ ↦ μ) P)
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {v R : ℝ} (hv : 0 < v) (hN : R ^ 8 = n + 1)
    (hR : 2 ≤ R) (hRv : 2 * Real.exp 1 * v ≤ R) (hvR : v ≤ 16 * R)
    (hvR' : 4932501504 ≤ v ^ 2 * R)
    (htail : μ.real (closedBall (∫ w, w ∂μ) R)ᶜ ≤ v / R ^ 2)
    (hvar : v / 4 ≤ ∫ w, ‖w - ∫ x, x ∂μ[|closedBall (∫ w, w ∂μ) R]‖ ^ 2
      ∂μ[|closedBall (∫ w, w ∂μ) R])
    {k : ℕ} (hk : 2 * ⌈R ^ 7⌉₊ ≤ k) (hkn : k ≤ n + 1) :
    let A (ω : Ω) := D.addInvSqrtCardSmulEntries (Y ω)
    let e : Fin (n + 1 - k) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.sub_le _ _)
    P.real {ω | ∃ j, infDist (toLp 2 (A ω (e j)))
      (span ℂ ((fun l ↦ toLp 2 (A ω (e l))) '' {j}ᶜ) : Set (EuclideanSpace ℂ (Fin (n + 1)))) <
        √v / 8 * √(((k : ℝ) + 1) / (n + 1))} ≤ 3 / ((n : ℝ) + 1) ^ 3 := by
  intro A e
  set m := ∫ w, w ∂μ
  set S := closedBall m R
  set q := ⌈R ^ 7⌉₊
  have hq : R ^ 7 ≤ q := Nat.le_ceil _
  have hq₁ : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨b, hb₀⟩ : ∃ b : ℝ≥0, (b : ℝ) = 2 * R := ⟨⟨2 * R, by positivity⟩, rfl⟩
  obtain ⟨σ, hσ₀⟩ : ∃ σ : ℝ≥0, (σ : ℝ) = √v / 2 := ⟨⟨√v / 2, by positivity⟩, rfl⟩
  -- Under `μ[|S]` the conditional mean lies in `S`, so deviations from it are at most `2 R`.
  have hb : ∀ᵐ w ∂μ[|S], ‖w - ∫ x, x ∂μ[|S]‖ ≤ b := by
    rcases eq_or_ne (μ S) 0 with h0 | h0
    · simp [cond_eq_zero_of_meas_eq_zero h0]
    have := cond_isProbabilityMeasure (μ := μ) h0
    have hmem : ∫ x, x ∂μ[|S] ∈ S := (convex_closedBall m R).integral_mem isClosed_closedBall
      (ae_cond_mem measurableSet_closedBall)
      (integrable_cond_of_norm_le aestronglyMeasurable_id fun x hx ↦ norm_le_of_mem_closedBall hx)
    filter_upwards [ae_cond_mem measurableSet_closedBall] with w hw
    rw [← dist_eq_norm, hb₀, two_mul]
    exact (dist_triangle_right w _ m).trans (add_le_add hw hmem)
  have hσ : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ x, x ∂μ[|S]‖ ^ 2 ∂μ[|S] := by
    rw [hσ₀, div_pow, Real.sq_sqrt hv.le]
    linarith
  have key := hY.measureReal_exists_infDist_row_span_add_smul_lt_le_of_pi measurableSet_closedBall
    hb hσ D (Complex.ofReal (√((n : ℝ) + 1))⁻¹) e (q - 1) (1 / 2)
  have hA (ω : Ω) :
      D + Complex.ofReal (√((n : ℝ) + 1))⁻¹ • Matrix.of (fun i l ↦ Y ω (i, l)) = A ω := by
    ext i l
    simp [A, Complex.real_smul]
  have hd : n + 1 - (n + 1 - k) - q = k - q := by omega
  simp only [hA, Fintype.card_fin, Nat.sub_add_cancel hq₁, hd] at key
  have := hY.isProbabilityMeasure
  refine (measureReal_mono ?_).trans (key.trans ?_)
  · rintro ω ⟨j, hj⟩
    exact ⟨j, hj.trans_le ((sqrt_div_le_threshold hq₁ hk).trans_eq (by rw [hσ₀]))⟩
  · -- Each of the two terms is at most `(n + 1)⁻⁴`, and at most `n + 1` rows are chosen.
    have hK : ((b : ℝ) / σ) ^ 2 = 16 * R ^ 2 / v := by
      rw [hb₀, hσ₀, div_pow, div_pow, Real.sq_sqrt hv.le]
      field_simp
      ring
    have hβ := choose_mul_pow_le (n := n) hN hR hRv hq measureReal_nonneg htail
    have hγ := exp_neg_min_le (d := k - q) hN hR hv hK hvR hvR' hq (by omega)
    have hcard : ((n + 1 - k : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.sub_le (n + 1) k
    calc _ ≤ ((n : ℝ) + 1) * ((((n : ℝ) + 1) ^ 4)⁻¹ + 2 * (((n : ℝ) + 1) ^ 4)⁻¹) := by
          gcongr
      _ = 3 / ((n : ℝ) + 1) ^ 3 := by field_simp; ring

/-- For a law `μ` of mean `m` and positive variance `v`, and truncation radii `R n` tending to
infinity, the hypotheses of the finite-size bound eventually hold: `R n` is large compared with
`v` and `1 / v`, the mass of `μ` outside the ball of radius `R n` about `m` is at most
`v / R n ^ 2`, and the variance of `μ` conditioned on that ball is at least `v / 4`. -/
private theorem eventually_truncation_conditions {m : ℂ} {v : ℝ} (hm : ∫ x, x ∂μ = m)
    (hvdef : ∫ w, ‖w - m‖ ^ 2 ∂μ = v) (hv : 0 < v) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, 2 ≤ R n ∧ 2 * Real.exp 1 * v ≤ R n ∧ v ≤ 16 * R n ∧
      4932501504 ≤ v ^ 2 * R n ∧ μ.real (closedBall m (R n))ᶜ ≤ v / R n ^ 2 ∧
      v / 4 ≤ ∫ w, ‖w - ∫ x, x ∂μ[|closedBall m (R n)]‖ ^ 2 ∂μ[|closedBall m (R n)] := by
  -- A nonzero variance forces a finite second moment.
  have hint : Integrable (fun w ↦ ‖w - m‖ ^ 2) μ := by
    by_contra h
    rw [integral_undef h] at hvdef
    exact hv.ne' hvdef.symm
  have hL2 : MemLp (fun w : ℂ ↦ w) 2 μ := by
    have h := ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hint).add (memLp_const m)
    simpa only [Pi.add_def, sub_add_cancel] using h
  -- Chebyshev's inequality bounds the mass outside the balls `closedBall m (R n)`, so their
  -- masses tend to one and the variances of `μ` conditioned on them tend to `v`.
  have htail : ∀ᶠ n in atTop, μ.real (closedBall m (R n))ᶜ ≤ v / R n ^ 2 := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    have h := TauCeti.meas_gt_le_div_sq_of_integral_sq_le (Y := fun w ↦ ‖w - m‖) hint
      hvdef.le hn
    have hset : (closedBall m (R n))ᶜ = {w | R n < ‖w - m‖} := by
      ext w
      simp [dist_eq_norm]
    rw [hset, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hmass : Tendsto (fun n ↦ μ.real (closedBall m (R n))) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun n ↦ v / R n ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hR)
    have hc := squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) htail h₀
    simpa [probReal_compl_eq_one_sub measurableSet_closedBall] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  have hcond := hL2.tendsto_integral_norm_sub_integral_sq_cond hmass
  rw [hm, hvdef] at hcond
  filter_upwards [hR.eventually_ge_atTop 2, hR.eventually_ge_atTop (2 * Real.exp 1 * v),
    hR.eventually_ge_atTop (v / 16), hR.eventually_ge_atTop (4932501504 / v ^ 2), htail,
    hcond.eventually (lt_mem_nhds (by linarith : v / 4 < v))] with n h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨h₁, h₂, by linarith, ?_, h₅, h₆.le⟩
  rwa [div_le_iff₀ (by positivity), mul_comm] at h₄

/-- **Almost-sure row distances of shifted matrices with i.i.d. entries.** Let `Y n` have i.i.d.
entries of law `μ` on `ℂ`, of variance `v = ∫ ‖w - ∫ w dμ‖² dμ`, and let
`A n = D n + (n + 1)^(-1/2) • Y n` for deterministic matrices `D n`; the arrays of different sizes
may be coupled arbitrarily. Almost surely, for all large `n` and every `k ≥ 2 ⌈(n + 1)^(7/8)⌉₊`,
each of the first `n + 1 - k` rows of `A n` has distance at least
`√v / 8 · √((k + 1) / (n + 1))` from the span of the other rows among them. No moment of `μ` is
assumed: without a finite second moment the Bochner integral `v` is zero and the bound is
trivial. -/
theorem ae_eventually_le_infDist_row_span_addInvSqrtCardSmulEntries
    {Y : (n : ℕ) → Ω → Fin (n + 1) × Fin (n + 1) → ℂ}
    (hY : ∀ n, HasLaw (Y n) (Measure.pi fun _ ↦ μ) P)
    (D : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    let A (n : ℕ) (ω : Ω) := (D n).addInvSqrtCardSmulEntries (Y n ω)
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 * ⌈((n : ℝ) + 1) ^ (7 / 8 : ℝ)⌉₊ ≤ k →
      ∀ j : Fin (n + 1 - k),
        √(∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ) / 8 * √(((k : ℝ) + 1) / (n + 1)) ≤
          infDist (toLp 2 (A n ω (Fin.castLE (Nat.sub_le _ _) j)))
            (span ℂ ((fun l ↦ toLp 2 (A n ω (Fin.castLE (Nat.sub_le _ _) l))) '' {j}ᶜ) :
              Set (EuclideanSpace ℂ (Fin (n + 1)))) := by
  intro A
  have := (hY 0).isProbabilityMeasure
  set m := ∫ x, x ∂μ with hm
  set v := ∫ w, ‖w - m‖ ^ 2 ∂μ with hvdef
  rcases (integral_nonneg fun w ↦ sq_nonneg ‖w - m‖ : 0 ≤ v).eq_or_lt with hv | hv
  · refine ae_of_all _ fun ω ↦ Eventually.of_forall fun n k _ j ↦ ?_
    have hv₀ : v = 0 := hv.symm
    rw [hv₀, Real.sqrt_zero, zero_div, zero_mul]
    exact infDist_nonneg
  -- Truncate at the radii `R n = (n + 1) ^ (1 / 8)`.
  set R : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 / 8 : ℝ)
  have hRpow (n j : ℕ) : R n ^ j = ((n : ℝ) + 1) ^ ((j : ℝ) / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hR8 (n : ℕ) : R n ^ 8 = n + 1 := by rw [hRpow]; norm_num
  have hR7 (n : ℕ) : R n ^ 7 = ((n : ℝ) + 1) ^ (7 / 8 : ℝ) := by rw [hRpow]; norm_num
  have hRtend : Tendsto R atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  -- Sum the bad events over the numbers `k` of deleted rows, then apply Borel–Cantelli.
  let e (n k : ℕ) : Fin (n + 1 - k) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.sub_le _ _)
  let bad (n : ℕ) (k : Fin (n + 1)) : Set Ω := {ω | 2 * ⌈R n ^ 7⌉₊ ≤ (k : ℕ) ∧
    ∃ j, infDist (toLp 2 (A n ω (e n k j))) (span ℂ ((fun l ↦ toLp 2 (A n ω (e n k l))) '' {j}ᶜ) :
      Set (EuclideanSpace ℂ (Fin (n + 1)))) < √v / 8 * √(((k : ℝ) + 1) / (n + 1))}
  have hE : ∀ᶠ n in atTop, P.real (⋃ k, bad n k) ≤ 3 / ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [eventually_truncation_conditions hm.symm hvdef.symm hv hRtend]
      with n ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    have hbad (k : Fin (n + 1)) : P.real (bad n k) ≤ 3 / ((n : ℝ) + 1) ^ 3 := by
      by_cases hk : 2 * ⌈R n ^ 7⌉₊ ≤ (k : ℕ)
      · exact (measureReal_mono (s₁ := bad n k) fun ω hω ↦ hω.2).trans
          (measureReal_exists_infDist_row_span_lt_le (hY n) (D n) hv (hR8 n) h₁ h₂ h₃ h₄ h₅ h₆
            hk (by omega))
      · simp only [bad, hk, false_and, ofPred_false, measureReal_empty]
        positivity
    calc _ ≤ ((n : ℝ) + 1) * (3 / ((n : ℝ) + 1) ^ 3) := by
          simpa using P.measureReal_iUnion_fintype_le_card_mul hbad
      _ = 3 / ((n : ℝ) + 1) ^ 2 := by field_simp
  have hsum : Summable (fun n : ℕ ↦ 3 / ((n : ℝ) + 1) ^ 2) := by
    simpa (disch := positivity) only [abs_of_nonneg, Real.rpow_ofNat, one_div, div_eq_mul_inv,
      one_mul] using ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).mul_left 3
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum hE]
    with ω hω
  filter_upwards [hω] with n hn k hk j
  have hkn : k < n + 1 := by
    have := j.isLt
    omega
  refine le_of_not_gt fun hj ↦ hn (mem_iUnion.2 ⟨⟨k, hkn⟩, ?_, j, hj⟩)
  rwa [hR7]

/-- **Intermediate singular values of shifted matrices with i.i.d. entries.** Let `Y n` have
i.i.d. entries of law `μ` on `ℂ`, of variance `v = ∫ ‖w - ∫ w dμ‖² dμ`, and let
`A n = D n + (n + 1)^(-1/2) • Y n` for deterministic matrices `D n`; the arrays of different sizes
may be coupled arbitrarily. Count the singular values of `A n` from the smallest, starting at zero.
Almost surely, for all large `n`, the one at index `i` is at least `√v / 16 · (i + 1) / (n + 1)`
whenever `i ≥ 4 ⌈(n + 1)^(7/8)⌉₊`. -/
theorem ae_eventually_le_singularValues_rev_addInvSqrtCardSmulEntries
    {Y : (n : ℕ) → Ω → Fin (n + 1) × Fin (n + 1) → ℂ}
    (hY : ∀ n, HasLaw (Y n) (Measure.pi fun _ ↦ μ) P)
    (D : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    let A (n : ℕ) (ω : Ω) := (D n).addInvSqrtCardSmulEntries (Y n ω)
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ i : Fin (n + 1),
      4 * ⌈((n : ℝ) + 1) ^ (7 / 8 : ℝ)⌉₊ ≤ (i : ℕ) →
        √(∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ) / 16 * ((i : ℝ) + 1) / (n + 1) ≤
          (A n ω).toEuclideanLin.singularValues i.rev := by
  intro A
  filter_upwards [ae_eventually_le_infDist_row_span_addInvSqrtCardSmulEntries hY D] with ω hrow
  filter_upwards [hrow] with n hn i hi
  have h := (A n ω).le_singularValues_rev_of_le_infDist_row_span i
    (Fin.castLEEmb (Nat.sub_le _ _))
    (by simpa only [Nat.cast_succ, Fin.castLEEmb_apply] using hn ((i : ℕ) / 2) (by omega))
  generalize √(∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ) = c at h ⊢
  calc c / 16 * ((i : ℝ) + 1) / (n + 1) = c / 8 * ((i : ℝ) + 1) / (2 * (n + 1)) := by
        field_simp; ring
    _ ≤ _ := by simpa only [Nat.cast_succ] using h

/-- **Logarithmic tails at zero for shifted matrices with i.i.d. entries.** Let `Y n` have i.i.d.
entries of a law `μ` on `ℂ` of nonzero variance `v = ∫ ‖w - ∫ w dμ‖² dμ`, and let
`A n = D n + (n + 1)^(-1/2) • Y n` for deterministic matrices `D n`; the arrays of different sizes
may be coupled arbitrarily. Suppose that for some real `B`, almost surely the least singular value
of `A n` is at least `(n + 1)^(-B)` for all large `n`. Then almost surely the logarithmic tails at
zero of the singular-value measures of `A n` vanish: for every `ε > 0` there is `a > 0` such that
`∫_{(0, a)} -log x` against the singular-value measure of `A n` is at most `ε` for all large `n`. -/
theorem ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries
    {Y : (n : ℕ) → Ω → Fin (n + 1) × Fin (n + 1) → ℂ}
    (hY : ∀ n, HasLaw (Y n) (Measure.pi fun _ ↦ μ) P)
    (D : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hv : 0 < ∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ)
    {B : ℝ} (hmin : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ (-B) ≤
      ((D n).addInvSqrtCardSmulEntries (Y n ω)).toEuclideanLin.singularValues n) :
    let A (n : ℕ) (ω : Ω) := (D n).addInvSqrtCardSmulEntries (Y n ω)
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∫⁻ x in Ioo 0 a, ENNReal.ofReal (-Real.log x)
        ∂((A n ω).singularValueMeasure : Measure ℝ) ≤ ENNReal.ofReal ε := by
  intro A
  -- The cutoff `2 ⌈(n + 1)^(7/8)⌉₊` of the row distances is `o((n + 1) / log (n + 1))`.
  have hcut : Tendsto (fun n : ℕ ↦ ((2 * ⌈((n : ℝ) + 1) ^ (7 / 8 : ℝ)⌉₊ : ℕ) : ℝ) / (n + 1) *
      Real.log (n + 1)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_natCeil_rpow_div_mul_log_atTop_nhds_zero (s := 7 / 8)
      (by norm_num)).comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    ring
  filter_upwards [hmin, ae_eventually_le_infDist_row_span_addInvSqrtCardSmulEntries hY D]
    with ω hmin hrow
  refine log_tail_zero_of_row_distances (fun n ↦ A n ω)
    (c := √(∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ) / 8) (by positivity) hcut hmin ?_
  filter_upwards [hrow] with n hn k hk _
  exact ⟨Fin.castLEEmb (Nat.sub_le _ _), by simpa only [Fin.castLEEmb_apply] using hn k hk⟩

/-- **Logarithmic tails at zero from a least-singular-value tail bound.** Let `Y n` have i.i.d.
entries of a law `μ` on `ℂ` of nonzero variance `v = ∫ ‖w - ∫ w dμ‖² dμ`, and let
`A n = D n + (n + 1)^(-1/2) • Y n` for deterministic matrices `D n`; the arrays of different sizes
may be coupled arbitrarily. Suppose that for some real `B` and a summable sequence `b`, the
probability that the least singular value of `A n` is less than `(n + 1)^(-B)` is at most `b n`
for all large `n`; for instance `b n = (n + 1)^(-A)` with `A > 1`. Then almost surely the
logarithmic tails at zero of the singular-value measures of `A n` vanish: for every `ε > 0` there
is `a > 0` such that `∫_{(0, a)} -log x` against the singular-value measure of `A n` is at most
`ε` for all large `n`. -/
theorem ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries_of_measureReal_le
    {Y : (n : ℕ) → Ω → Fin (n + 1) × Fin (n + 1) → ℂ}
    (hY : ∀ n, HasLaw (Y n) (Measure.pi fun _ ↦ μ) P)
    (D : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hv : 0 < ∫ w, ‖w - ∫ x, x ∂μ‖ ^ 2 ∂μ)
    {B : ℝ} {b : ℕ → ℝ} (hb : Summable b)
    (hmin : ∀ᶠ n : ℕ in atTop, P.real {ω | ((D n).addInvSqrtCardSmulEntries
      (Y n ω)).toEuclideanLin.singularValues n < ((n : ℝ) + 1) ^ (-B)} ≤ b n) :
    let A (n : ℕ) (ω : Ω) := (D n).addInvSqrtCardSmulEntries (Y n ω)
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∫⁻ x in Ioo 0 a, ENNReal.ofReal (-Real.log x)
        ∂((A n ω).singularValueMeasure : Measure ℝ) ≤ ENNReal.ofReal ε := by
  have := (hY 0).isProbabilityMeasure
  refine ae_log_tail_zero_singularValueMeasure_addInvSqrtCardSmulEntries hY D hv (B := B) ?_
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hb hmin]
    with ω hω
  filter_upwards [hω] with n hn
  exact not_lt.1 hn

end TauCeti.Probability
