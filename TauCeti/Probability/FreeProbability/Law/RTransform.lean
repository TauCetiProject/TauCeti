/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support.Bounded
import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.Probability.FreeProbability.Cumulant.Exponential
import TauCeti.Probability.Moments.Bounded

/-!
# The R-transform of a compactly supported measure

Let `μ` be a probability measure on `ℝ` concentrated on `[-r, r]`, and let
`G(ζ) = ∫ (ζ - x)⁻¹ dμ(x) = -m_μ(ζ)` be its Cauchy transform, the negative of its resolvent
transform. The *R-transform* of `μ` is the value of its formal R-series,

`R_μ(w) = ∑ₙ κ_{n+1}(μ) wⁿ`,

whose coefficients are the free cumulants of `μ`. The free cumulants grow at most like
`|κₙ(μ)| ≤ (16 r) ^ n`, so the series converges for `16 r |w| < 1` and `R_μ` is analytic there,
with the formal R-series as its Taylor series at `0`. This is the analytic-germ bridge between
the formal and the analytic R-transforms.

Voiculescu's characterization of the R-transform holds: `K(w) = w⁻¹ + R_μ(w)` is the inverse of
`G` near infinity. Explicitly, `K(G(ζ)) = ζ` for every `|ζ| > 17 r`, and `G(K(w)) = w` for every
`w ≠ 0` near `0`.

Since the R-transform is analytic with the free cumulants as Taylor coefficients, it determines a
compactly supported law. Free cumulants linearize free additive convolution, so R-transforms are
additive: `R_{μ ⊞ ν}(w) = R_μ(w) + R_ν(w)` wherever the R-series of `μ` and `ν` both converge, in
particular near `0`, and `R_{μ^{⊞N}} = N R_μ`. The semicircle law of centre `c` and variance `v`
has `R(w) = c + v w`, a point mass `δ_a` has `R(w) = a`, dilating `μ` by `c` gives
`R(w) = c R_μ(c w)`, and translating it by `c` adds `c` to `R_μ(w)` wherever the R-series of `μ`
converges. The R-transforms of the free Poisson and Marchenko–Pastur laws are in
`TauCeti.Probability.FreeProbability.FreePoisson.Law`.

## Main definitions

* `MeasureTheory.Measure.rTransform μ`: the R-transform `R_μ(w) = ∑ₙ κ_{n+1}(μ) wⁿ`.

## Main results

* `MeasureTheory.Measure.rTransform_def`, `MeasureTheory.Measure.rTransform_eq_tsum`,
  `MeasureTheory.Measure.rTransform_zero` and `MeasureTheory.Measure.rTransform_zero_measure`:
  the R-transform is the evaluation of the formal R-series, its value at `0` is the mean, and the
  R-transform of the zero measure vanishes.
* `MeasureTheory.Measure.hasSum_rTransform`, `MeasureTheory.Measure.norm_rTransform_le` and
  `MeasureTheory.Measure.hasFPowerSeriesOnBall_rTransform`: the series converges for
  `16 r |w| < 1`, and its Taylor series at `0` is the formal R-series.
* `MeasureTheory.Measure.hasFPowerSeriesAt_rTransform` and
  `MeasureTheory.Measure.analyticAt_rTransform`: the R-transform of a compactly supported
  probability measure is analytic at `0`, with the formal R-series as its Taylor series.
* `MeasureTheory.Measure.ext_of_rTransform_eventuallyEq`: R-transforms that agree near `0`
  determine compactly supported laws.
* `MeasureTheory.Measure.inv_neg_resolventTransform_add_rTransform`: `K(G(ζ)) = ζ` for
  `|ζ| > 17 r`.
* `MeasureTheory.Measure.tendsto_neg_resolventTransform_cobounded_nhdsNE` and
  `MeasureTheory.Measure.tendsto_inv_add_rTransform`: `G` maps a neighbourhood of infinity into a
  punctured neighbourhood of `0`, and `K` maps a punctured neighbourhood of `0` into a
  neighbourhood of infinity.
* `MeasureTheory.Measure.eventually_neg_resolventTransform_inv_add_rTransform`: `G(K(w)) = w` for
  `w ≠ 0` near `0`.
* `MeasureTheory.Measure.rTransform_freeConv` and
  `MeasureTheory.Measure.rTransform_freeConv_eventuallyEq`: `R_{μ ⊞ ν}(w) = R_μ(w) + R_ν(w)`
  wherever both R-series converge, and so on a neighbourhood of `0`.
* `MeasureTheory.Measure.rTransform_freeConvPow`: `R_{μ^{⊞N}} = N R_μ`.
* `MeasureTheory.Measure.rTransform_semicircleReal`, `MeasureTheory.Measure.rTransform_dirac` and
  `MeasureTheory.Measure.rTransform_map_const_mul`: R-transforms of semicircle laws, point masses
  and dilations.
* `MeasureTheory.Measure.rTransform_map_add_const`: translating `μ` by `c` adds `c` to `R_μ(w)`
  wherever the R-series of `μ` converges.

## References

* D. Voiculescu, *Addition of certain noncommuting random variables*, J. Funct. Anal. 66 (1986),
  323–346.
* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lectures 12 and 16.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §5.3.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial PowerSeries TauCeti TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {r : ℝ}

/-- The **R-transform** `R_μ(w) = ∑ₙ κ_{n+1}(μ) wⁿ` of a measure `μ` on `ℝ`: the value at `w ∈ ℂ`
of the formal R-series of `x` for the moment functional `p ↦ ∫ p dμ`. For a probability measure
`μ` concentrated on `[-r, r]` the series converges when `16 r |w| < 1`
(`MeasureTheory.Measure.hasSum_rTransform`), and `w⁻¹ + R_μ(w)` inverts the Cauchy transform of
`μ` near infinity. Where the series diverges, `R_μ(w)` is the junk value `0`. -/
def rTransform (μ : Measure ℝ) (w : ℂ) : ℂ :=
  (rSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X).evalAt w

/-- The R-transform of `μ` at `w` is the value at `w` of the formal R-series of `x` for the moment
functional `p ↦ ∫ p dμ`. -/
theorem rTransform_def (μ : Measure ℝ) (w : ℂ) :
    μ.rTransform w = (rSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X).evalAt w := (rfl)

/-- The R-transform is the sum `∑ₙ κ_{n+1}(μ) wⁿ`. -/
theorem rTransform_eq_tsum (μ : Measure ℝ) (w : ℂ) :
    μ.rTransform w = ∑' n, (μ.freeCumulant (n + 1) : ℂ) * w ^ n := by
  rw [rTransform, evalAt_def]
  exact tsum_congr fun n ↦ by rw [coeff_rSeries_eq_freeCumulant, Complex.real_smul]

/-- The value of the R-transform at `0` is the mean `κ₁(μ) = ∫ x dμ`. -/
@[simp]
theorem rTransform_zero (μ : Measure ℝ) : μ.rTransform 0 = ((∫ x, x ∂μ : ℝ) : ℂ) := by
  simp [rTransform, evalAt_at_zero, constantCoeff_rSeries]

/-- The moment functional of a probability measure concentrated on `[-r, r]` satisfies
`‖∫ xᵏ dμ‖ ≤ r ^ k`. -/
private theorem norm_moment_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (k : ℕ) :
    ‖(fun p : ℝ[X] => ∫ x, p.eval x ∂μ) (Polynomial.X ^ k)‖ ≤ r ^ k := by
  simpa using abs_integral_pow_le hμ k

/-- The terms of the R-series of `μ` at `w` are absolutely summable when `16 r |w| < 1`. -/
private theorem summable_norm_coeff_rSeries_smul_pow [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {w : ℂ} (hw : 16 * r * ‖w‖ < 1) :
    Summable fun n ↦ ‖coeff n (rSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X) • w ^ n‖ :=
  (summable_norm_coeff_rSeries_mul_pow (fun k _ ↦ norm_moment_le hμ k) (z := ‖w‖)
    (by rwa [norm_norm])).congr fun n ↦ by rw [norm_mul, norm_pow, norm_norm, norm_smul, norm_pow]

/-- **Convergence of the R-transform.** For a probability measure `μ` concentrated on `[-r, r]`
and `16 r |w| < 1`, `R_μ(w) = ∑ₙ κ_{n+1}(μ) wⁿ` as a convergent series. -/
theorem hasSum_rTransform [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {w : ℂ}
    (hw : 16 * r * ‖w‖ < 1) :
    HasSum (fun n ↦ (μ.freeCumulant (n + 1) : ℂ) * w ^ n) (μ.rTransform w) :=
  (hasSum_evalAt_of_summable_norm (summable_norm_coeff_rSeries_smul_pow hμ hw)).congr_fun
    fun n ↦ by rw [coeff_rSeries_eq_freeCumulant, Complex.real_smul]

/-- **Bound on the R-transform.** For a probability measure `μ` concentrated on `[-r, r]` and
`16 r |w| < 1`, `|R_μ(w)| ≤ 16 r / (1 - 16 r |w|)`. -/
theorem norm_rTransform_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {w : ℂ}
    (hw : 16 * r * ‖w‖ < 1) : ‖μ.rTransform w‖ ≤ 16 * r / (1 - 16 * r * ‖w‖) := by
  have hr := nonneg_of_ae_abs_le hμ
  rw [div_eq_mul_inv]
  refine (hasSum_rTransform hμ hw).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (by positivity) hw).mul_left (16 * r)) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |μ.freeCumulant (n + 1)| * ‖w‖ ^ n ≤ (16 * r) ^ (n + 1) * ‖w‖ ^ n :=
        mul_le_mul_of_nonneg_right (abs_freeCumulant_le hμ (n + 1)) (by positivity)
    _ = 16 * r * (16 * r * ‖w‖) ^ n := by ring

/-- **The analytic-germ bridge.** For a probability measure `μ` concentrated on `[-r, r]`, the
R-transform is analytic on the disc `16 r |w| < 1`, and its power series at `0` is the formal
R-series `∑ₙ κ_{n+1}(μ) wⁿ`. -/
theorem hasFPowerSeriesOnBall_rTransform [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) :
    HasFPowerSeriesOnBall μ.rTransform
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (μ.freeCumulant (n + 1) : ℂ)) 0
      (ENNReal.ofReal (16 * r))⁻¹ := by
  refine hasFPowerSeriesOnBall_of_hasSum_mul_pow (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top)
    fun w hw ↦ hasSum_rTransform hμ ?_
  rcases (mul_nonneg (by norm_num) (nonneg_of_ae_abs_le hμ) : (0 : ℝ) ≤ 16 * r).eq_or_lt
    with h0 | hpos
  · rw [← h0, zero_mul]
    exact one_pos
  rw [mem_eball_zero_iff, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hpos)] at hw
  calc 16 * r * ‖w‖ < 16 * r * (16 * r)⁻¹ := mul_lt_mul_of_pos_left hw hpos
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- The R-transform of a compactly supported probability measure has the formal R-series
`∑ₙ κ_{n+1}(μ) wⁿ` as its power series at `0`. -/
theorem hasFPowerSeriesAt_rTransform [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    HasFPowerSeriesAt μ.rTransform
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (μ.freeCumulant (n + 1) : ℂ)) 0 := by
  obtain ⟨r, hr⟩ := exists_ae_norm_le_of_isBounded_support hμ.isBounded
  exact (hasFPowerSeriesOnBall_rTransform (r := r) (by simpa only [Real.norm_eq_abs] using hr))
    |>.hasFPowerSeriesAt

/-- The R-transform of a compactly supported probability measure is analytic at `0`. -/
theorem analyticAt_rTransform [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    AnalyticAt ℂ μ.rTransform 0 :=
  (hasFPowerSeriesAt_rTransform hμ).analyticAt

/-- **R-transforms determine compactly supported laws.** Two compactly supported probability
measures whose R-transforms agree near `0` are equal. -/
theorem ext_of_rTransform_eventuallyEq {ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : μ.rTransform =ᶠ[𝓝 0] ν.rTransform) : μ = ν := by
  have heq : (fun n ↦ (μ.freeCumulant (n + 1) : ℂ)) = fun n ↦ (ν.freeCumulant (n + 1) : ℂ) :=
    FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) (E := ℂ)
      ((hasFPowerSeriesAt_rTransform hμ).eq_formalMultilinearSeries_of_eventually
        (hasFPowerSeriesAt_rTransform hν) h)
  refine ext_of_forall_freeCumulant_eq hμ hν fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  exact_mod_cast congrFun heq m

/-- The terms `m_n ζ^{-(n+1)}` of `z M(z)` at `z = ζ⁻¹` sum to `-m_μ(ζ)` when `r < |ζ|`. -/
private theorem hasSum_coeff_X_mul_momentSeries_smul_pow [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {ζ : ℂ} (hζ : r < ‖ζ‖) :
    HasSum (fun n ↦ coeff n (PowerSeries.X *
        momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) • ζ⁻¹ ^ n)
      (-resolventTransform μ ζ) := by
  have h2 := (hasSum_resolventTransform_of_ae_norm_le (μ := μ) (c := 0) (R := r)
    (hμ.mono fun x hx ↦ by simpa [Complex.norm_real] using hx) (by rwa [sub_zero])).neg
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, coeff_zero_X_mul, zero_smul, sub_zero]
  refine h2.congr_fun fun n ↦ ?_
  rw [coeff_succ_X_mul, coeff_momentSeries]
  simp only [sub_zero, eval_pow, eval_X, Complex.real_smul, neg_mul, neg_neg]
  rw [← integral_complex_ofReal]
  push_cast
  rfl

/-- The terms of the moment series of `μ` at `z` satisfy `‖m_n zⁿ‖ ≤ (r |z|) ^ n`. -/
private theorem norm_coeff_momentSeries_smul_pow_le [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (z : ℂ) (n : ℕ) :
    ‖coeff n (momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) • z ^ n‖ ≤
      (r * ‖z‖) ^ n := by
  rw [norm_smul, norm_pow, Real.norm_eq_abs, coeff_momentSeries, mul_pow]
  exact mul_le_mul_of_nonneg_right (by simpa using abs_integral_pow_le hμ n) (by positivity)

/-- For `r |z| < 1`, the terms of the moment series of `μ` at `z` are absolutely summable. -/
private theorem summable_norm_coeff_momentSeries_smul_pow [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {z : ℂ} (hz : r * ‖z‖ < 1) :
    Summable fun n ↦
      ‖coeff n (momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) • z ^ n‖ :=
  (summable_geometric_of_lt_one (mul_nonneg (nonneg_of_ae_abs_le hμ) (norm_nonneg z))
    hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_coeff_momentSeries_smul_pow_le hμ z)

/-- For `17 r |z| < 1`, the terms of `z M(z)` at `z` are absolutely summable, with absolute sum at
most `(17 / 16) |z|`. -/
private theorem tsum_norm_coeff_X_mul_momentSeries_smul_pow_le [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {z : ℂ} (hz : 17 * r * ‖z‖ < 1) :
    (Summable fun n ↦ ‖coeff n (PowerSeries.X *
        momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) • z ^ n‖) ∧
      ∑' n, ‖coeff n (PowerSeries.X *
        momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) • z ^ n‖ ≤ 17 / 16 * ‖z‖ := by
  have hr := nonneg_of_ae_abs_le hμ
  have hle : ∀ n, ‖coeff n (momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) •
      z ^ n‖ ≤ (1 / 17) ^ n := fun n ↦ (norm_coeff_momentSeries_smul_pow_le hμ z n).trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z]) n)
  have hX : Summable fun n ↦ ‖coeff n (PowerSeries.X : ℝ⟦X⟧) • z ^ n‖ := by
    simpa using summable_norm_coeff_coe_smul_pow (Polynomial.X : ℝ[X]) z
  have hMs := summable_norm_coeff_momentSeries_smul_pow hμ (z := z) (by nlinarith [norm_nonneg z])
  have hX1 : ∑' n, ‖coeff n (PowerSeries.X : ℝ⟦X⟧) • z ^ n‖ = ‖z‖ := by
    rw [tsum_eq_single 1 fun n hn ↦ by simp [PowerSeries.coeff_X, hn]]
    simp
  refine ⟨summable_norm_coeff_mul_smul_pow hX hMs,
    (tsum_norm_coeff_mul_smul_pow_le hX hMs).trans ?_⟩
  rw [hX1, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hMs.tsum_le_tsum hle (summable_geometric_of_lt_one
    (by norm_num) (by norm_num))).trans_eq ?_) (norm_nonneg z)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- For `16 r |u| < 1`, the free cumulant series `C(u) = 1 + u R(u)` of `μ` evaluates at `u` to
`1 + u R_μ(u)`. -/
private theorem evalAt_freeCumulantSeries [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r)
    {u : ℂ} (hu : 16 * r * ‖u‖ < 1) :
    (freeCumulantSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X).evalAt u =
      1 + u * μ.rTransform u := by
  have hRu := summable_norm_coeff_rSeries_smul_pow hμ hu
  have hXu : Summable fun n ↦ ‖coeff n (PowerSeries.X : ℝ⟦X⟧) • u ^ n‖ := by
    simpa using summable_norm_coeff_coe_smul_pow (Polynomial.X : ℝ[X]) u
  have h1u : Summable fun n ↦ ‖coeff n (1 : ℝ⟦X⟧) • u ^ n‖ := by
    simpa using summable_norm_coeff_coe_smul_pow (1 : ℝ[X]) u
  rw [freeCumulantSeries_eq_one_add_X_mul_rSeries,
    evalAt_add_of_summable_norm h1u (summable_norm_coeff_mul_smul_pow hXu hRu),
    evalAt_mul_of_summable_norm hXu hRu, evalAt_one, evalAt_X, rTransform]

/-- If `u = ζ⁻¹ (1 + u R)` with `ζ ≠ 0`, then `u⁻¹ + R = ζ`. -/
private theorem inv_add_eq_of_eq_inv_mul {u ζ R : ℂ} (hζ : ζ ≠ 0) (h : u = ζ⁻¹ * (1 + u * R)) :
    u⁻¹ + R = ζ := by
  have hu0 : u ≠ 0 := fun h0 ↦ inv_ne_zero hζ (by simpa [h0] using h.symm)
  refine mul_left_cancel₀ hu0 ?_
  have h2 : ζ * u = 1 + u * R := by
    conv_lhs => rw [h]
    rw [← mul_assoc, mul_inv_cancel₀ hζ, one_mul]
  rw [mul_add, mul_inv_cancel₀ hu0]
  linear_combination -h2

/-- **The R-transform inverts the Cauchy transform near infinity.** For a probability measure `μ`
concentrated on `[-r, r]` and `|ζ| > 17 r`, the Cauchy transform `G(ζ) = -m_μ(ζ)` satisfies
`G(ζ)⁻¹ + R_μ(G(ζ)) = ζ`. -/
theorem inv_neg_resolventTransform_add_rTransform [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {ζ : ℂ} (hζ : 17 * r < ‖ζ‖) :
    (-resolventTransform μ ζ)⁻¹ + μ.rTransform (-resolventTransform μ ζ) = ζ := by
  have hr := nonneg_of_ae_abs_le hμ
  have hζ0 : 0 < ‖ζ‖ := lt_of_le_of_lt (by positivity) hζ
  have hz : 17 * r * ‖ζ⁻¹‖ < 1 := by
    rw [norm_inv, ← div_eq_mul_inv, div_lt_one hζ0]
    exact hζ
  obtain ⟨hgs, hS⟩ := tsum_norm_coeff_X_mul_momentSeries_smul_pow_le hμ hz
  have hgsum := hasSum_coeff_X_mul_momentSeries_smul_pow hμ (ζ := ζ) (by linarith)
  have hMs := summable_norm_coeff_momentSeries_smul_pow hμ (z := ζ⁻¹)
    (by nlinarith [norm_nonneg ζ⁻¹])
  obtain ⟨M, hM⟩ : ∃ M, M = momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X :=
    ⟨_, rfl⟩
  rw [← hM] at hgs hS hgsum hMs
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑' n, ‖coeff n (PowerSeries.X * M) • ζ⁻¹ ^ n‖ := ⟨_, rfl⟩
  rw [← hSdef] at hS
  have hS0 : 0 ≤ S := hSdef ▸ tsum_nonneg fun _ ↦ norm_nonneg _
  have hrS : 16 * r * S < 1 := by nlinarith [norm_nonneg ζ⁻¹]
  -- Evaluate the functional equation `C(z M(z)) = M(z)` at `z = ζ⁻¹`.
  have hsub := evalAt_subst
    (f := freeCumulantSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X)
    (g := PowerSeries.X * M) (HasSubst.of_constantCoeff_zero' (by simp)) hgs (by
      rw [← hSdef]
      refine (summable_norm_coeff_freeCumulantSeries_mul_pow
        (φ := fun p : ℝ[X] => ∫ x, p.eval x ∂μ) (a := Polynomial.X)
        (fun k _ ↦ norm_moment_le hμ k) (z := S) (by rwa [Real.norm_of_nonneg hS0])).congr
        fun k ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hS0])
  have hu : (PowerSeries.X * M).evalAt ζ⁻¹ = -resolventTransform μ ζ := by
    rw [evalAt_def]
    exact hgsum.tsum_eq
  have hru : 16 * r * ‖-resolventTransform μ ζ‖ < 1 := by
    rw [← hu, evalAt_def]
    exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hgs).trans_eq hSdef.symm)
      (by positivity)).trans_lt hrS
  rw [hM, freeCumulantSeries_subst_X_mul_momentSeries Polynomial.X (by simp), ← hM, hu,
    evalAt_freeCumulantSeries hμ hru] at hsub
  have hXz : Summable fun n ↦ ‖coeff n (PowerSeries.X : ℝ⟦X⟧) • ζ⁻¹ ^ n‖ := by
    simpa using summable_norm_coeff_coe_smul_pow (Polynomial.X : ℝ[X]) ζ⁻¹
  have hMz : -resolventTransform μ ζ = ζ⁻¹ * M.evalAt ζ⁻¹ := by
    rw [← hu, evalAt_mul_of_summable_norm hXz hMs, evalAt_X]
  rw [hsub] at hMz
  exact inv_add_eq_of_eq_inv_mul (norm_pos_iff.1 hζ0) hMz

/-- The Cauchy transform `G = -m_μ` of a compactly supported probability measure `μ` tends to `0`
at infinity through nonzero values. -/
theorem tendsto_neg_resolventTransform_cobounded_nhdsNE [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    Tendsto (fun ζ ↦ -resolventTransform μ ζ) (Bornology.cobounded ℂ) (𝓝[≠] 0) := by
  obtain ⟨r, hr⟩ := exists_ae_norm_le_of_isBounded_support hμ.isBounded
  simp only [Real.norm_eq_abs] at hr
  have h0 := (tendsto_resolventTransform_cobounded hr).neg
  rw [neg_zero] at h0
  refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
  -- If `G(ζ) = 0`, then `K(G(ζ)) = ζ` reads `R_μ(0) = ζ`.
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (17 * r),
    Bornology.eventually_ne_cobounded (μ.rTransform 0)] with ζ hζ hne
  refine Set.mem_compl_singleton_iff.2 fun h ↦ hne ?_
  have hspec := inv_neg_resolventTransform_add_rTransform hr hζ
  rw [h, inv_zero, zero_add] at hspec
  exact hspec.symm

/-- `K(w) = w⁻¹ + R_μ(w)` tends to infinity as `w → 0`, for a compactly supported probability
measure `μ`. -/
theorem tendsto_inv_add_rTransform [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    Tendsto (fun w ↦ w⁻¹ + μ.rTransform w) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hb : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w⁻¹‖ - (‖μ.rTransform 0‖ + 1) ≤
      ‖w⁻¹ + μ.rTransform w‖ := by
    have hc := (analyticAt_rTransform hμ).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖μ.rTransform 0‖))
    filter_upwards [nhdsWithin_le_nhds hc] with w hw
    have := norm_sub_le (w⁻¹ + μ.rTransform w) (μ.rTransform w)
    rw [add_sub_cancel_right] at this
    linarith
  exact tendsto_atTop_mono' _ hb (tendsto_atTop_add_const_right _ _
    (tendsto_norm_atTop_iff_cobounded.2 tendsto_inv₀_nhdsNE_zero))

/-- **The Cauchy transform inverts `w⁻¹ + R_μ(w)` near `0`.** For a compactly supported
probability measure `μ` and every `w ≠ 0` close enough to `0`, the Cauchy transform `G = -m_μ`
satisfies `G(w⁻¹ + R_μ(w)) = w`. -/
theorem eventually_neg_resolventTransform_inv_add_rTransform [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), -resolventTransform μ (w⁻¹ + μ.rTransform w) = w := by
  obtain ⟨r, hr⟩ := exists_ae_norm_le_of_isBounded_support hμ.isBounded
  simp only [Real.norm_eq_abs] at hr
  obtain ⟨L, t, ht, hL⟩ := ((analyticAt_rTransform hμ).contDiffAt (n := 1)).exists_lipschitzOnWith
  have hK := tendsto_inv_add_rTransform hμ
  have hu : Tendsto (fun w ↦ -resolventTransform μ (w⁻¹ + μ.rTransform w)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    (tendsto_neg_resolventTransform_cobounded_nhdsNE hμ).comp hK
  have hu' := hu.mono_right nhdsWithin_le_nhds
  have hpos : (0 : ℝ) < L + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  filter_upwards [self_mem_nhdsWithin,
    hK.eventually (tendsto_norm_cobounded_atTop.eventually_gt_atTop (17 * r)),
    hu.eventually_mem self_mem_nhdsWithin, hu'.eventually_mem ht,
    hu'.eventually_mem (Metric.closedBall_mem_nhds 0 one_pos),
    nhdsWithin_le_nhds ht, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hpos))]
    with w hw0 hζ hu0 hut hu1 hwt hwL
  rw [Metric.mem_closedBall, dist_zero_right] at hu1
  have hw0' := Set.mem_compl_singleton_iff.mp hw0
  have hu0 := Set.mem_compl_singleton_iff.mp hu0
  have hspec := inv_neg_resolventTransform_add_rTransform hr hζ
  obtain ⟨u, hudef⟩ : ∃ u, u = -resolventTransform μ (w⁻¹ + μ.rTransform w) := ⟨_, rfl⟩
  rw [← hudef] at hspec hut hu1 hu0 ⊢
  -- `u⁻¹ + R(u) = w⁻¹ + R(w)` gives `w - u = u w (R(w) - R(u))`.
  have hdiff : w - u = u * w * (μ.rTransform w - μ.rTransform u) := by
    have h := (eq_div_iff (mul_ne_zero hu0 hw0')).1 (inv_sub_inv hu0 hw0')
    linear_combination -h + u * w * hspec
  have hwL' : ‖w‖ * L < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hwL
    have := mul_lt_mul_of_pos_right hwL hpos
    rw [inv_mul_cancel₀ hpos.ne'] at this
    nlinarith [norm_nonneg w]
  have key : ‖w - u‖ ≤ ‖w‖ * L * ‖w - u‖ := by
    calc ‖w - u‖ = ‖u‖ * ‖w‖ * ‖μ.rTransform w - μ.rTransform u‖ := by
          rw [hdiff, norm_mul, norm_mul]
      _ ≤ 1 * ‖w‖ * (L * ‖w - u‖) := by gcongr; exact hL.norm_sub_le hwt hut
      _ = ‖w‖ * L * ‖w - u‖ := by ring
  have : ‖w - u‖ = 0 := by nlinarith [norm_nonneg (w - u)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- **Additivity of the R-transform.** For compactly supported probability measures `μ` and `ν`
and a point `w` at which both R-series `∑ₙ κ_{n+1} wⁿ` converge, `R_{μ ⊞ ν}(w) = R_μ(w) + R_ν(w)`.
-/
theorem rTransform_freeConv {ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) {w : ℂ}
    (hsμ : Summable fun n ↦ (μ.freeCumulant (n + 1) : ℂ) * w ^ n)
    (hsν : Summable fun n ↦ (ν.freeCumulant (n + 1) : ℂ) * w ^ n) :
    (μ.freeConv ν).rTransform w = μ.rTransform w + ν.rTransform w := by
  rw [rTransform_eq_tsum, rTransform_eq_tsum, rTransform_eq_tsum,
    ← (hsμ.hasSum.add hsν.hasSum).tsum_eq]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_freeConv hμ hν n.succ_ne_zero]
    push_cast
    ring

/-- **Additivity of the R-transform near `0`.** For compactly supported probability measures `μ`
and `ν`, `R_{μ ⊞ ν} = R_μ + R_ν` on a neighbourhood of `0`. -/
theorem rTransform_freeConv_eventuallyEq {ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support) :
    (μ.freeConv ν).rTransform =ᶠ[𝓝 0] μ.rTransform + ν.rTransform := by
  obtain ⟨r₁, h₁⟩ := exists_ae_norm_le_of_isBounded_support hμ.isBounded
  obtain ⟨r₂, h₂⟩ := exists_ae_norm_le_of_isBounded_support hν.isBounded
  simp only [Real.norm_eq_abs] at h₁ h₂
  have hsmall (r : ℝ) : ∀ᶠ w : ℂ in 𝓝 0, 16 * r * ‖w‖ < 1 :=
    (by fun_prop : Continuous fun w : ℂ ↦ 16 * r * ‖w‖).continuousAt.eventually_lt
      continuousAt_const (by simp)
  filter_upwards [hsmall r₁, hsmall r₂] with w hw₁ hw₂
  exact rTransform_freeConv hμ hν (hasSum_rTransform h₁ hw₁).summable
    (hasSum_rTransform h₂ hw₂).summable

/-- The R-transform of a free convolution power: `R_{μ^{⊞N}} = N R_μ` for a compactly supported
probability measure `μ`. -/
theorem rTransform_freeConvPow [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) (N : ℕ)
    (w : ℂ) : (μ.freeConvPow N).rTransform w = N * μ.rTransform w := by
  rw [rTransform_eq_tsum, rTransform_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_freeConvPow hμ n.succ_ne_zero]
    push_cast
    ring

/-- The R-transform of the semicircle law of centre `c` and variance `v` is `R(w) = c + v w`. -/
@[simp]
theorem rTransform_semicircleReal (c : ℝ) (v : NNReal) (w : ℂ) :
    (semicircleReal c v).rTransform w = c + v * w := by
  rw [rTransform_eq_tsum, tsum_eq_sum (s := Finset.range 2) fun n hn ↦ ?_]
  · simp [Finset.sum_range_succ, freeCumulant_semicircleReal]
  · rw [freeCumulant_semicircleReal _ _ n.succ_ne_zero]
    simp only [Finset.mem_range, not_lt] at hn
    split_ifs <;> first | omega | simp

/-- The R-transform of the point mass `δ_a` is the constant `a`. -/
@[simp]
theorem rTransform_dirac (a : ℝ) (w : ℂ) : (dirac a).rTransform w = a := by
  rw [← semicircleReal_zero_var, rTransform_semicircleReal]
  simp

/-- Translating a measure by `c` adds `c` to its R-transform: for a compactly supported
probability measure `μ` and a point `w` at which its R-series converges,
`R_{μ ∘ (· + c)⁻¹}(w) = R_μ(w) + c`. -/
theorem rTransform_map_add_const [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) (c : ℝ)
    {w : ℂ} (hsμ : Summable fun n ↦ (μ.freeCumulant (n + 1) : ℂ) * w ^ n) :
    (μ.map (· + c)).rTransform w = μ.rTransform w + c := by
  rw [← freeConv_dirac μ hμ c, rTransform_freeConv hμ (isCompact_support_dirac c) hsμ
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_), rTransform_dirac]
  rw [freeCumulant_dirac c n.succ_ne_zero]
  split_ifs <;> simp_all

/-- Dilating a measure by `c` dilates its R-transform: `R_{μ ∘ (c ·)⁻¹}(w) = c R_μ(c w)`. -/
@[simp]
theorem rTransform_map_const_mul (μ : Measure ℝ) (c : ℝ) (w : ℂ) :
    (μ.map (c * ·)).rTransform w = c * μ.rTransform (c * w) := by
  rw [rTransform_eq_tsum, rTransform_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_map_const_mul]
    push_cast
    ring

/-- The R-transform of the zero measure vanishes. -/
@[simp]
theorem rTransform_zero_measure (w : ℂ) : (0 : Measure ℝ).rTransform w = 0 := by
  have h := rTransform_map_const_mul (0 : Measure ℝ) 0 w
  rwa [Measure.map_zero, Complex.ofReal_zero, zero_mul] at h

end MeasureTheory.Measure
