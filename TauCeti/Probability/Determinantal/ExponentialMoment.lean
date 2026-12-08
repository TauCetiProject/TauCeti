/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Probability.Determinantal.PointProcess
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential moments, tails and void probabilities of determinantal point processes

Let `N` be a determinantal point process with an almost everywhere positive semidefinite kernel
`K` with respect to `μ`, and let `W` be a bounded window on which the diagonal of `K` has finite
integral `Λ(W) = ∫_W K x x dμ`. The `n`-th factorial moment of the count `N(W)` is the integral of
the `n`-th kernel determinant over `Wⁿ`, and Hadamard's inequality bounds it by `Λ(W)ⁿ`, the
`n`-th factorial moment of a Poisson count of mean `Λ(W)`. Expanding `(1 + s) ^ N(W)` in falling
factorials of `N(W)` turns this into a bound on exponential moments:
`𝔼 (1 + s) ^ N(W) ≤ exp (s Λ(W))` for every `s ≥ 0`, the value for the Poisson count. Markov's
inequality then gives exponential tails, `P(N(W) > k) ≤ exp (s Λ(W)) / (1 + s) ^ (k + 1)`.

The exponential moment with `s = 1` makes the alternating expansion
`1{N(W) = 0} = ∑ₖ (-1)ᵏ N(W)^{(k)} / k!` absolutely integrable, and integrating it term by term
gives the void probability series
`P(N(W) = 0) = ∑ₙ (-1)ⁿ / n! ∫_{Wⁿ} det [K (xᵢ, xⱼ)] dμⁿ`.
The exponential moments are also what makes the factorial moments determine the law of the
process.

## Main results

* `TauCeti.IsDeterminantal.lintegral_descFactorial_count`: the factorial moments of the count of
  one bounded window are the integrals of the kernel determinants over its powers.
* `TauCeti.IsDeterminantal.lintegral_descFactorial_count_le_pow`: they are at most `Λ(W)ⁿ`.
* `TauCeti.IsDeterminantal.lintegral_one_add_pow_count_le`: `𝔼 (1 + s) ^ N(W) ≤ exp (s Λ(W))`.
* `TauCeti.IsDeterminantal.measure_lt_count_le`: the exponential tail bound for each `s ≥ 0`.
* `TauCeti.IsDeterminantal.exists_measure_lt_count_le_exp`: `P(N(W) > k) ≤ C e^{-ck}` for some
  `c > 0`.
* `TauCeti.IsDeterminantal.measureReal_count_eq_zero`: the void probability series.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Lemma 4.2.6 and
  (4.2.13).
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2020), Corollaries 5.1.14 and 5.1.19(iii).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexOrder

namespace TauCeti

namespace IsDeterminantal

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {W : Set S}

/-- Any function of the count of a measurable window is a measurable function on the sample
space. -/
private theorem measurable_comp_toNat_count {β : Type*} [MeasurableSpace β]
    (h : IsDeterminantal P N K μ) (hW : MeasurableSet W) (f : ℕ → β) :
    Measurable fun ω ↦ f ((N ω).count W).toNat :=
  (Measurable.of_discrete (f := fun a : ℕ∞ ↦ f a.toNat)).comp
    ((PointMeasure.measurable_count hW).comp h.measurable)

/-- **The factorial moments of the count of a bounded window**: `𝔼 N(W)^{(n)}` is the integral of
the `n`-th kernel determinant over `Wⁿ`. This is the defining identity with all indices assigned
to the single window `W`. -/
theorem lintegral_descFactorial_count (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (n : ℕ) :
    ∫⁻ ω, (((N ω).count W).toNat.descFactorial n : ℝ≥0∞) ∂P =
      ∫⁻ x in univ.pi fun _ : Fin n ↦ W,
        ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) := by
  have := h.lintegral_factorialCountMoment (fun _ : Fin 1 ↦ W) (fun _ : Fin n ↦ 0)
    (fun _ ↦ hW) (fun _ ↦ hWc) Subsingleton.pairwise
  simpa [PointMeasure.factorialCountMoment_def] using this

/-- **The factorial moments of the count of a bounded window**, in real form:
`𝔼 N(W)^{(n)} = ∫_{Wⁿ} det [K (xᵢ, xⱼ)] dμⁿ` as Bochner integrals. No integrability is assumed:
when the factorial moment is infinite, both sides are `0`. -/
theorem integral_descFactorial_count (h : IsDeterminantal P N K μ) (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (n : ℕ) :
    ∫ ω, (((N ω).count W).toNat.descFactorial n : ℝ) ∂P =
      ∫ x in univ.pi fun _ : Fin n ↦ W, RCLike.re ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ) := by
  have hnonneg : 0 ≤ᵐ[(Measure.pi fun _ ↦ μ).restrict (univ.pi fun _ : Fin n ↦ W)]
      fun x ↦ RCLike.re ((Matrix.of K).submatrix x x).det :=
    ae_restrict_of_ae ((h.ae_det_nonneg n).mono fun x hx ↦ (RCLike.nonneg_iff.1 hx).1)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      (h.measurable_comp_toNat_count hW fun a ↦ (a.descFactorial n : ℝ)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnonneg
      (RCLike.continuous_re.measurable.comp
        (measurable_det_submatrix h.measurable_kernel)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [h.lintegral_descFactorial_count hW hWc]

/-- **Domination of the factorial moments of one count** by those of a Poisson count: for an
almost everywhere positive semidefinite kernel, `𝔼 N(W)^{(n)} ≤ (∫_W K x x dμ)ⁿ`. -/
theorem lintegral_descFactorial_count_le_pow [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W)) (n : ℕ) :
    ∫⁻ ω, (((N ω).count W).toNat.descFactorial n : ℝ≥0∞) ∂P ≤
      (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ) ^ n := by
  have := h.lintegral_factorialCountMoment_le_prod hK (fun _ : Fin 1 ↦ W) (fun _ : Fin n ↦ 0)
    (fun _ ↦ hW) (fun _ ↦ hWc) Subsingleton.pairwise
  simpa [PointMeasure.factorialCountMoment_def] using this

/-- **Exponential moments of counts**: for an almost everywhere positive semidefinite kernel whose
diagonal has finite integral `Λ(W) = ∫_W K x x dμ` over a bounded window `W`,
`𝔼 (1 + s) ^ N(W) ≤ exp (s Λ(W))` for every `s ≥ 0`. The right side is the value of the left side
for a Poisson count of mean `Λ(W)`. -/
theorem lintegral_one_add_pow_count_le [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (s : ℝ≥0) :
    ∫⁻ ω, (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat ∂P ≤
      ENNReal.ofReal
        (Real.exp (s * (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ).toReal)) := by
  set I := ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ
  have hm (k : ℕ) := h.measurable_comp_toNat_count hW fun a ↦ (a.descFactorial k : ℝ≥0∞)
  simp_rw [ENNReal.one_add_pow_eq_tsum_descFactorial]
  rw [lintegral_tsum fun k ↦ ((hm k).mul_const _).aemeasurable]
  simp_rw [lintegral_mul_const _ (hm _)]
  calc ∑' k, (∫⁻ ω, (((N ω).count W).toNat.descFactorial k : ℝ≥0∞) ∂P) *
          ((s : ℝ≥0∞) ^ k / k.factorial)
      ≤ ∑' k, I ^ k * ((s : ℝ≥0∞) ^ k / k.factorial) :=
        tsum_le_tsum fun k ↦
          mul_le_mul_left (h.lintegral_descFactorial_count_le_pow hK hW hWc k) _
    _ = ∑' k, ENNReal.ofReal ((s * I.toReal) ^ k / k.factorial) := by
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_mul s.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin,
          ENNReal.ofReal_natCast, mul_pow, mul_comm ((s : ℝ≥0∞) ^ k), mul_div_assoc]
    _ = ENNReal.ofReal (Real.exp (s * I.toReal)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          (Real.summable_pow_div_factorial _), Real.exp_eq_exp_ℝ,
          NormedSpace.exp_eq_tsum_div]

/-- **Exponential tails of counts**: under the hypotheses of the exponential moment bound,
`P(N(W) > k) ≤ exp (s Λ(W)) / (1 + s) ^ (k + 1)` for every `s ≥ 0` and every `k`. -/
theorem measure_lt_count_le [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (s : ℝ≥0) (k : ℕ) :
    P {ω | (k : ℕ∞) < (N ω).count W} ≤
      ENNReal.ofReal
          (Real.exp (s * (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ).toReal)) /
        (1 + (s : ℝ≥0∞)) ^ (k + 1) := by
  have hsub : {ω | (k : ℕ∞) < (N ω).count W} ⊆
      {ω | (1 + (s : ℝ≥0∞)) ^ (k + 1) ≤ (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat} := by
    intro ω hω
    have hlt : k < ((N ω).count W).toNat := by
      rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat ((N ω).count_lt_top hWc).ne]
      exact hω
    exact pow_le_pow_right₀ (le_self_add : (1 : ℝ≥0∞) ≤ 1 + s) hlt
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    (h.measurable_comp_toNat_count hW fun a ↦ (1 + (s : ℝ≥0∞)) ^ a).aemeasurable
    (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top (by simp))).trans ?_)
  exact ENNReal.div_le_div_right (h.lintegral_one_add_pow_count_le hK hW hWc hfin s) _

/-- **Exponential tails of counts**, existential form: under the hypotheses of the exponential
moment bound, `P(N(W) > k) ≤ C e^{-ck}` for some `c > 0` and `C` and every `k`. One can take
`c = log 2` and `C = exp (Λ(W)) / 2`. -/
theorem exists_measure_lt_count_le_exp [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    ∃ c C : ℝ, 0 < c ∧ ∀ k : ℕ,
      P {ω | (k : ℕ∞) < (N ω).count W} ≤ ENNReal.ofReal (C * Real.exp (-(c * k))) := by
  set I := ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ
  refine ⟨Real.log 2, Real.exp I.toReal / 2, Real.log_pos one_lt_two, fun k ↦ ?_⟩
  refine (h.measure_lt_count_le hK hW hWc hfin 1 k).trans_eq ?_
  have h2 : Real.exp (-(Real.log 2 * k)) = (2 ^ k)⁻¹ := by
    rw [Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [h2, ← div_eq_mul_inv, div_div, ← pow_succ', ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, NNReal.coe_one, one_mul,
    ENNReal.coe_one, one_add_one_eq_two]

/-- **The void probability series**: for an almost everywhere positive semidefinite kernel whose
diagonal has finite integral over a bounded window `W`, the probability that `W` holds no point is
`∑ₙ (-1)ⁿ / n! ∫_{Wⁿ} det [K (xᵢ, xⱼ)] dμⁿ`, a series that converges absolutely. -/
theorem measureReal_count_eq_zero [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    P.real {ω | (N ω).count W = 0} =
      ∑' n : ℕ, (-1) ^ n / n.factorial *
        (∫ x in univ.pi fun _ : Fin n ↦ W, RCLike.re ((Matrix.of K).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ)) := by
  -- The terms of the alternating expansion of the indicator of a void window.
  set f : ℕ → Ω → ℝ := fun k ω ↦
    (-1) ^ k / k.factorial * (((N ω).count W).toNat.descFactorial k : ℝ) with hf
  have hfm (k : ℕ) : Measurable (f k) :=
    h.measurable_comp_toNat_count hW fun a ↦ (-1 : ℝ) ^ k / k.factorial * a.descFactorial k
  -- Absolute integrability: the series of `|f k|` is `2 ^ N(W)`, of finite expectation.
  have habs : ∑' k, ∫⁻ ω, ‖f k ω‖ₑ ∂P ≠ ∞ := by
    have hnorm (k : ℕ) (ω : Ω) : ‖f k ω‖ₑ =
        (((N ω).count W).toNat.descFactorial k : ℝ≥0∞) * ((1 : ℝ≥0∞) ^ k / k.factorial) := by
      rw [hf, Real.eNorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        Nat.abs_cast, Nat.abs_cast, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, one_pow, mul_comm]
    simp_rw [hnorm]
    rw [← lintegral_tsum fun k ↦
      ((h.measurable_comp_toNat_count hW fun a ↦ (a.descFactorial k : ℝ≥0∞)).mul_const
        _).aemeasurable]
    simp_rw [← ENNReal.one_add_pow_eq_tsum_descFactorial]
    have := h.lintegral_one_add_pow_count_le hK hW hWc hfin 1
    rw [ENNReal.coe_one] at this
    exact (this.trans_lt ENNReal.ofReal_lt_top).ne
  -- Each term integrates to the corresponding term of the void probability series.
  have hterm (k : ℕ) : ∫ ω, f k ω ∂P = (-1) ^ k / k.factorial *
      (∫ x in univ.pi fun _ : Fin k ↦ W, RCLike.re ((Matrix.of K).submatrix x x).det
        ∂(Measure.pi fun _ ↦ μ)) := by
    rw [hf, integral_const_mul, h.integral_descFactorial_count hW hWc]
  have hvoid (ω : Ω) : {ω | (N ω).count W = 0}.indicator 1 ω = ∑' k, f k ω := by
    simp only [hf, tsum_neg_one_pow_div_factorial_mul_descFactorial]
    by_cases h0 : (N ω).count W = 0
    · rw [Set.indicator_of_mem h0, h0]
      simp
    · have h0' : ((N ω).count W).toNat ≠ 0 := by
        rwa [Ne, ENat.toNat_eq_zero, or_iff_left ((N ω).count_lt_top hWc).ne]
      rw [Set.indicator_of_notMem h0]
      simp [h0']
  have hmeas : MeasurableSet {ω | (N ω).count W = 0} :=
    measurableSet_eq_fun ((PointMeasure.measurable_count hW).comp h.measurable) measurable_const
  rw [← integral_indicator_one hmeas, funext hvoid,
    integral_tsum (fun k ↦ (hfm k).aestronglyMeasurable) habs]
  exact tsum_congr hterm

end IsDeterminantal

end TauCeti
