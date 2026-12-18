/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
public import TauCeti.Probability.FreeProbability.FreePoisson.Law
public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.RingTheory.PowerSeries.EvalAt
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Probability.FreeProbability.Cumulant.Exponential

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
`w ≠ 0` near `0`. The first identity is the evaluation, at `z = ζ⁻¹`, of the formal functional
equation `C(z M(z)) = M(z)` relating the free cumulant series `C(z) = 1 + z R(z)` to the moment
series `M(z)`; here `z M(z) = G(ζ)`, and the evaluation of the formal substitution is justified by
absolute convergence (`PowerSeries.evalAt_subst`). The second follows from the first because `K`
is injective on a punctured neighbourhood of `0`, where `R_μ` is Lipschitz.

Since the R-transform is analytic with the free cumulants as Taylor coefficients, it determines a
compactly supported law. Free cumulants linearize free additive convolution, so R-transforms are
additive: `R_{μ ⊞ ν} = R_μ + R_ν` near `0`, and `R_{μ^{⊞N}} = N R_μ`. The semicircle law of
centre `c` and variance `v` has `R(w) = c + v w`, a point mass `δ_a` has `R(w) = a`, the free
Poisson law of rate `s` and jump size `c` has `R(w) = s c / (1 - c w)`, the Marchenko–Pastur law
`MP_y` has `R(w) = 1/(1 - y w)`, dilating `μ` by `c` gives `R(w) = c R_μ(c w)`, and translating it
by `c` adds `c`.

## Main definitions

* `MeasureTheory.Measure.rTransform μ`: the R-transform `R_μ(w) = ∑ₙ κ_{n+1}(μ) wⁿ`.

## Main results

* `MeasureTheory.Measure.abs_freeCumulant_le`: `|κₙ(μ)| ≤ (16 r) ^ n` for `μ` on `[-r, r]`.
* `MeasureTheory.Measure.hasSum_rTransform`, `MeasureTheory.Measure.norm_rTransform_le` and
  `MeasureTheory.Measure.hasFPowerSeriesOnBall_rTransform`: the series converges for
  `16 r |w| < 1`, and its Taylor series at `0` is the formal R-series.
* `MeasureTheory.Measure.ext_of_rTransform_eventuallyEq`: R-transforms that agree near `0`
  determine compactly supported laws.
* `MeasureTheory.Measure.inv_neg_resolventTransform_add_rTransform`: `K(G(ζ)) = ζ` for
  `|ζ| > 17 r`.
* `MeasureTheory.Measure.eventually_neg_resolventTransform_inv_add_rTransform`: `G(K(w)) = w` for
  `w ≠ 0` near `0`.
* `MeasureTheory.Measure.rTransform_freeConv` and `MeasureTheory.Measure.rTransform_freeConvPow`:
  `R_{μ ⊞ ν} = R_μ + R_ν` and `R_{μ^{⊞N}} = N R_μ`.
* `MeasureTheory.Measure.rTransform_semicircleReal`, `MeasureTheory.Measure.rTransform_dirac`,
  `MeasureTheory.Measure.rTransform_freePoisson`,
  `MeasureTheory.Measure.rTransform_marchenkoPastur`,
  `MeasureTheory.Measure.rTransform_map_const_mul` and
  `MeasureTheory.Measure.rTransform_map_add_const`: R-transforms of semicircle laws, point masses,
  free Poisson and Marchenko–Pastur laws, dilations and translations.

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
of the formal R-series of `x` for the moment functional `p ↦ ∫ p dμ`. For `μ` concentrated on
`[-r, r]` the series converges when `16 r |w| < 1` (`MeasureTheory.Measure.hasSum_rTransform`), and
`w⁻¹ + R_μ(w)` inverts the Cauchy transform of `μ` near infinity. Where the series diverges,
`R_μ(w)` is the junk value `0`. -/
def rTransform (μ : Measure ℝ) (w : ℂ) : ℂ :=
  (rSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X).evalAt w

/-- The coefficients of the R-series of `μ` are its free cumulants `κ_{n+1}(μ)`. -/
private theorem coeff_rSeries_eq (μ : Measure ℝ) (n : ℕ) :
    coeff n (rSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) = μ.freeCumulant (n + 1) := by
  rw [coeff_rSeries, freeCumulant_const_X, Finset.card_univ, Fintype.card_fin]

/-- The R-transform is the sum `∑ₙ κ_{n+1}(μ) wⁿ`. -/
theorem rTransform_eq_tsum (μ : Measure ℝ) (w : ℂ) :
    μ.rTransform w = ∑' n, (μ.freeCumulant (n + 1) : ℂ) * w ^ n := by
  rw [rTransform, evalAt_def]
  exact tsum_congr fun n ↦ by rw [coeff_rSeries_eq, Complex.real_smul]

/-- A probability measure concentrated on `|x| ≤ r` forces `0 ≤ r`. -/
private theorem nonneg_of_ae_abs_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := hμ.exists
  exact (abs_nonneg x).trans hx

/-- A measure concentrated on `|x| ≤ r` has compact support. -/
private theorem isCompact_support_of_ae_abs_le {ρ : Measure ℝ} (h : ∀ᵐ x ∂ρ, |x| ≤ r) :
    IsCompact ρ.support :=
  (isCompact_closedBall (0 : ℝ) r).of_isClosed_subset isClosed_support
    (support_subset_of_isClosed Metric.isClosed_closedBall
      (h.mono fun x hx ↦ by simpa [Real.dist_eq] using hx))

/-- The moments of a probability measure concentrated on `|x| ≤ r` satisfy `|m_k| ≤ r ^ k`. -/
private theorem abs_integral_pow_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (k : ℕ) :
    |∫ x, x ^ k ∂μ| ≤ r ^ k := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x ↦ x ^ k) (C := r ^ k)
    (hμ.mono fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx k)
  simpa using h

/-- The moment functional of a probability measure concentrated on `[-r, r]` satisfies
`‖∫ xᵏ dμ‖ ≤ r ^ k`. -/
private theorem norm_moment_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (k : ℕ) :
    ‖(fun p : ℝ[X] => ∫ x, p.eval x ∂μ) (Polynomial.X ^ k)‖ ≤ r ^ k := by
  simpa using abs_integral_pow_le hμ k

/-- **Growth of free cumulants.** The free cumulants of a probability measure concentrated on
`[-r, r]` satisfy `|κₙ(μ)| ≤ (16 r) ^ n`. -/
theorem abs_freeCumulant_le [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (n : ℕ) :
    |μ.freeCumulant n| ≤ (16 * r) ^ n := by
  have h := norm_freeCumulant_const_le_pow (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X
    (s := (Finset.univ : Finset (Fin n))) (nonneg_of_ae_abs_le hμ) fun k _ _ ↦ norm_moment_le hμ k
  rwa [freeCumulant_const_X, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at h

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
    fun n ↦ by rw [coeff_rSeries_eq, Complex.real_smul]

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
R-transform is analytic on every disc of radius `ρ` with `16 r ρ < 1`, and its power series at
`0` is the formal R-series `∑ₙ κ_{n+1}(μ) wⁿ`. -/
theorem hasFPowerSeriesOnBall_rTransform [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r)
    {ρ : ℝ} (hρ : 0 < ρ) (hrρ : 16 * r * ρ < 1) :
    HasFPowerSeriesOnBall μ.rTransform
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (μ.freeCumulant (n + 1) : ℂ)) 0
      (ENNReal.ofReal ρ) where
  r_le := by
    have hr := nonneg_of_ae_abs_le hμ
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    rw [Real.coe_toNNReal _ hρ.le]
    refine ((summable_geometric_of_lt_one (by positivity) hrρ).mul_left (16 * r)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
    calc |μ.freeCumulant (n + 1)| * ρ ^ n ≤ (16 * r) ^ (n + 1) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (abs_freeCumulant_le hμ (n + 1)) (by positivity)
      _ = 16 * r * (16 * r * ρ) ^ n := by ring
  r_pos := ENNReal.ofReal_pos.2 hρ
  hasSum {y} hy := by
    rw [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] at hy
    have hr := nonneg_of_ae_abs_le hμ
    have hw : 16 * r * ‖y‖ < 1 :=
      (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_lt hrρ
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      hasSum_rTransform hμ hw

/-- The R-transform of a compactly supported probability measure is analytic at `0`. -/
theorem analyticAt_rTransform [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) :
    AnalyticAt ℂ μ.rTransform 0 := by
  have hr := nonneg_of_ae_abs_le hμ
  refine (hasFPowerSeriesOnBall_rTransform hμ (ρ := (16 * r + 1)⁻¹) (by positivity) ?_).analyticAt
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

/-- **R-transforms determine compactly supported laws.** Two probability measures concentrated
on `[-r, r]` whose R-transforms agree near `0` are equal. -/
theorem ext_of_rTransform_eventuallyEq {ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (hν : ∀ᵐ x ∂ν, |x| ≤ r)
    (h : μ.rTransform =ᶠ[𝓝 0] ν.rTransform) : μ = ν := by
  have hr := nonneg_of_ae_abs_le hμ
  have hρ : 16 * r * (16 * r + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have h1 : HasFPowerSeriesAt ν.rTransform
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (μ.freeCumulant (n + 1) : ℂ)) 0 :=
    ((hasFPowerSeriesOnBall_rTransform hμ (by positivity) hρ).hasFPowerSeriesAt).congr h
  have heq : (fun n ↦ (μ.freeCumulant (n + 1) : ℂ)) = fun n ↦ (ν.freeCumulant (n + 1) : ℂ) :=
    FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) (E := ℂ)
    (HasFPowerSeriesAt.eq_formalMultilinearSeries h1
      (hasFPowerSeriesOnBall_rTransform hν (by positivity) hρ).hasFPowerSeriesAt)
  refine ext_of_forall_freeCumulant_eq (isCompact_support_of_ae_abs_le hμ)
    (isCompact_support_of_ae_abs_le hν) fun n hn ↦ ?_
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
  have hgs := summable_norm_coeff_mul_smul_pow
    (by simpa using summable_norm_coeff_coe_smul_pow (Polynomial.X : ℝ[X]) z)
    (summable_norm_coeff_momentSeries_smul_pow hμ (by nlinarith [norm_nonneg z]))
  refine ⟨hgs, ?_⟩
  rw [hgs.tsum_eq_zero_add, coeff_zero_X_mul, zero_smul, norm_zero, zero_add]
  have hle' : ∀ n, ‖coeff (n + 1) (PowerSeries.X *
      momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) Polynomial.X) • z ^ (n + 1)‖ ≤
        ‖z‖ * (1 / 17) ^ n := fun n ↦ by
    rw [coeff_succ_X_mul, pow_succ, ← smul_mul_assoc, norm_mul, mul_comm ‖z‖]
    exact mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)
  refine (((summable_nat_add_iff 1).2 hgs).tsum_le_tsum hle' ((summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 17) (by norm_num)).mul_left ‖z‖)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [mul_comm]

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

/-- If `u = ζ⁻¹ (1 + u R)` with `ζ ≠ 0`, then `u ≠ 0` and `u⁻¹ + R = ζ`. -/
private theorem inv_add_eq_of_eq_inv_mul {u ζ R : ℂ} (hζ : ζ ≠ 0) (h : u = ζ⁻¹ * (1 + u * R)) :
    u ≠ 0 ∧ u⁻¹ + R = ζ := by
  have hu0 : u ≠ 0 := fun h0 ↦ inv_ne_zero hζ (by simpa [h0] using h.symm)
  refine ⟨hu0, mul_left_cancel₀ hu0 ?_⟩
  have h2 : ζ * u = 1 + u * R := by
    conv_lhs => rw [h]
    rw [← mul_assoc, mul_inv_cancel₀ hζ, one_mul]
  rw [mul_add, mul_inv_cancel₀ hu0]
  linear_combination -h2

/-- The key computation: for `|ζ| > 17 r`, `u = G(ζ) = -m_μ(ζ)` is nonzero and small, and
`u⁻¹ + R_μ(u) = ζ`. It evaluates the formal identity `C(z M(z)) = M(z)` at `z = ζ⁻¹`, where
`z M(z) = u`, and `C(u) = 1 + u R_μ(u)`. -/
private theorem resolventTransform_spec [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r)
    {ζ : ℂ} (hζ : 17 * r < ‖ζ‖) :
    resolventTransform μ ζ ≠ 0 ∧ ‖resolventTransform μ ζ‖ ≤ 2 * ‖ζ‖⁻¹ ∧
      16 * r * ‖resolventTransform μ ζ‖ < 1 ∧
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
  have hsub := evalAt_subst (g := PowerSeries.X * M) (by simp) hgs (by
    rw [← hSdef]
    refine (summable_norm_coeff_freeCumulantSeries_mul_pow
      (φ := fun p : ℝ[X] => ∫ x, p.eval x ∂μ) (a := Polynomial.X)
      (fun k _ ↦ norm_moment_le hμ k) (z := S) (by rwa [Real.norm_of_nonneg hS0])).congr
      fun k ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hS0])
  have hu : (PowerSeries.X * M).evalAt ζ⁻¹ = -resolventTransform μ ζ := by
    rw [evalAt_def]
    exact hgsum.tsum_eq
  have huS : ‖resolventTransform μ ζ‖ ≤ S := by
    rw [← norm_neg, ← hu, evalAt_def, hSdef]
    exact norm_tsum_le_tsum_norm hgs
  have hru : 16 * r * ‖-resolventTransform μ ζ‖ < 1 := by
    rw [norm_neg]
    exact (mul_le_mul_of_nonneg_left huS (by positivity)).trans_lt hrS
  rw [hM, freeCumulantSeries_subst_X_mul_momentSeries Polynomial.X (by simp), ← hM, hu,
    evalAt_freeCumulantSeries hμ hru] at hsub
  have hXz : Summable fun n ↦ ‖coeff n (PowerSeries.X : ℝ⟦X⟧) • ζ⁻¹ ^ n‖ := by
    simpa using summable_norm_coeff_coe_smul_pow (Polynomial.X : ℝ[X]) ζ⁻¹
  have hMz : -resolventTransform μ ζ = ζ⁻¹ * M.evalAt ζ⁻¹ := by
    rw [← hu, evalAt_mul_of_summable_norm hXz hMs, evalAt_X]
  rw [hsub] at hMz
  obtain ⟨u, hudef⟩ : ∃ u, u = -resolventTransform μ ζ := ⟨_, rfl⟩
  rw [← hudef] at hMz hru
  obtain ⟨hu0, hinv⟩ := inv_add_eq_of_eq_inv_mul (norm_pos_iff.1 hζ0) hMz
  refine ⟨neg_ne_zero.1 (hudef ▸ hu0), huS.trans ?_, by rwa [hudef, norm_neg] at hru,
    hudef ▸ hinv⟩
  rw [norm_inv] at hS
  nlinarith [inv_pos.2 hζ0]

/-- **The R-transform inverts the Cauchy transform near infinity.** For a probability measure `μ`
concentrated on `[-r, r]` and `|ζ| > 17 r`, the Cauchy transform `G(ζ) = -m_μ(ζ)` satisfies
`G(ζ)⁻¹ + R_μ(G(ζ)) = ζ`. -/
theorem inv_neg_resolventTransform_add_rTransform [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) {ζ : ℂ} (hζ : 17 * r < ‖ζ‖) :
    (-resolventTransform μ ζ)⁻¹ + μ.rTransform (-resolventTransform μ ζ) = ζ :=
  (resolventTransform_spec hμ hζ).2.2.2

/-- `K(w) = w⁻¹ + R_μ(w)` tends to infinity as `w → 0`. -/
private theorem tendsto_inv_add_rTransform [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) :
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

/-- The Cauchy transform `G(ζ) = -m_μ(ζ)` tends to `0` as `ζ → ∞`. -/
private theorem tendsto_neg_resolventTransform [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) :
    Tendsto (fun ζ ↦ -resolventTransform μ ζ) (Bornology.cobounded ℂ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_norm.comp tendsto_inv₀_cobounded).const_mul 2 |>.trans
    (by rw [norm_zero, mul_zero]))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (17 * r)] with ζ hζ
  rw [norm_neg, Function.comp_apply, norm_inv]
  exact (resolventTransform_spec hμ hζ).2.1

/-- **The Cauchy transform inverts `w⁻¹ + R_μ(w)` near `0`.** For a probability measure `μ`
concentrated on `[-r, r]` and every `w ≠ 0` close enough to `0`, the Cauchy transform
`G = -m_μ` satisfies `G(w⁻¹ + R_μ(w)) = w`. -/
theorem eventually_neg_resolventTransform_inv_add_rTransform [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), -resolventTransform μ (w⁻¹ + μ.rTransform w) = w := by
  obtain ⟨L, t, ht, hL⟩ := ((analyticAt_rTransform hμ).contDiffAt (n := 1)).exists_lipschitzOnWith
  have hK := tendsto_inv_add_rTransform hμ
  have hu := (tendsto_neg_resolventTransform hμ).comp hK
  have hpos : (0 : ℝ) < L + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  filter_upwards [self_mem_nhdsWithin,
    hK.eventually (tendsto_norm_cobounded_atTop.eventually_gt_atTop (17 * r)),
    hu.eventually ht, hu.eventually (Metric.closedBall_mem_nhds 0 one_pos),
    nhdsWithin_le_nhds ht, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hpos))]
    with w hw0 hζ hut hu1 hwt hwL
  simp only [Function.comp_apply, dist_zero_right] at hut hu1
  have hu0 := neg_ne_zero.2 (resolventTransform_spec hμ hζ).1
  have hspec := inv_neg_resolventTransform_add_rTransform hμ hζ
  obtain ⟨u, hudef⟩ : ∃ u, u = -resolventTransform μ (w⁻¹ + μ.rTransform w) := ⟨_, rfl⟩
  rw [← hudef] at hspec hut hu1 hu0 ⊢
  have hw0' : w ≠ 0 := hw0
  -- `u⁻¹ + R(u) = w⁻¹ + R(w)` gives `w - u = u w (R(w) - R(u))`.
  have hspec' : u * w * (u⁻¹ + μ.rTransform u) = u * w * (w⁻¹ + μ.rTransform w) := by
    rw [hspec]
  have e1 : u * w * u⁻¹ = w := by field_simp
  have e2 : u * w * w⁻¹ = u := by field_simp
  have hdiff : w - u = u * w * (μ.rTransform w - μ.rTransform u) := by
    linear_combination hspec' - e1 + e2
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

/-- **Additivity of the R-transform.** For probability measures `μ` and `ν` concentrated on
`[-r, r]` and `16 r |w| < 1`, `R_{μ ⊞ ν}(w) = R_μ(w) + R_ν(w)`. -/
theorem rTransform_freeConv {ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (hν : ∀ᵐ x ∂ν, |x| ≤ r) {w : ℂ} (hw : 16 * r * ‖w‖ < 1) :
    (μ.freeConv ν).rTransform w = μ.rTransform w + ν.rTransform w := by
  rw [rTransform_eq_tsum, ← (hasSum_rTransform hμ hw).add (hasSum_rTransform hν hw) |>.tsum_eq]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_freeConv (isCompact_support_of_ae_abs_le hμ)
      (isCompact_support_of_ae_abs_le hν) n.succ_ne_zero]
    push_cast
    ring

/-- The R-transform of a free convolution power: `R_{μ^{⊞N}} = N R_μ` for a compactly supported
probability measure `μ`. -/
theorem rTransform_freeConvPow [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) (N : ℕ)
    (w : ℂ) : (μ.freeConvPow N).rTransform w = N * μ.rTransform w := by
  rw [rTransform_eq_tsum, rTransform_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_freeConvPow hμ n.succ_ne_zero]
    push_cast
    ring

/-- Translating a measure by `c` adds `c` to its R-transform: for a probability measure `μ`
concentrated on `[-r, r]` and `16 r |w| < 1`, `R_{μ ∘ (· + c)⁻¹}(w) = R_μ(w) + c`. -/
theorem rTransform_map_add_const [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (c : ℝ)
    {w : ℂ} (hw : 16 * r * ‖w‖ < 1) : (μ.map (· + c)).rTransform w = μ.rTransform w + c := by
  rw [rTransform_eq_tsum, ← ((hasSum_rTransform hμ hw).add (hasSum_ite_eq 0 (c : ℂ))).tsum_eq]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_map_add_const (isCompact_support_of_ae_abs_le hμ) c n.succ_ne_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]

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
  rw [rTransform_eq_tsum, tsum_eq_single 0 fun n hn ↦ ?_]
  · simp [freeCumulant_dirac a one_ne_zero]
  · rw [freeCumulant_dirac a n.succ_ne_zero]
    split_ifs <;> first | omega | simp

/-- The R-transform of the free Poisson law of rate `s` and jump size `c` is
`R(w) = s c / (1 - c w)` for `|c w| < 1`, since its free cumulants are `κₙ = s cⁿ`. -/
theorem rTransform_freePoisson (s : NNReal) (c : ℝ) {w : ℂ} (hw : |c| * ‖w‖ < 1) :
    (freePoisson s c).rTransform w = s * c * (1 - c * w)⁻¹ := by
  have hcw : ‖(c : ℂ) * w‖ < 1 := by rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [rTransform_eq_tsum, ← tsum_geometric_of_norm_lt_one hcw, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_freePoisson s c n.add_one_ne_zero]
    push_cast
    ring

/-- The R-transform of the Marchenko–Pastur law `MP_y` is `R(w) = 1 / (1 - y w)` for `y |w| < 1`,
since its free cumulants are `κₙ = y ^ (n - 1)`. -/
theorem rTransform_marchenkoPastur (y : NNReal) {w : ℂ} (hw : (y : ℝ) * ‖w‖ < 1) :
    (marchenkoPastur y).rTransform w = (1 - (y : ℝ) * w)⁻¹ := by
  have hyw : ‖((y : ℝ) : ℂ) * w‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg]
  rw [rTransform_eq_tsum, ← tsum_geometric_of_norm_lt_one hyw]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_marchenkoPastur, Nat.add_sub_cancel, mul_pow]
    push_cast
    rfl

/-- Dilating a measure by `c` dilates its R-transform: `R_{c μ}(w) = c R_μ(c w)`. -/
theorem rTransform_map_const_mul (μ : Measure ℝ) (c : ℝ) (w : ℂ) :
    (μ.map (c * ·)).rTransform w = c * μ.rTransform (c * w) := by
  rw [rTransform_eq_tsum, rTransform_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [freeCumulant_map_const_mul]
    push_cast
    ring

end MeasureTheory.Measure
