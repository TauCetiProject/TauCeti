/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Interpolation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.CoordinateProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.IteratedDeriv

/-!
# Slepian's lemma

`Matrix.PosSemidef.slepian` compares the tails of the coordinate maxima of two centred Gaussian
vectors with equal variances: if `X ~ N(0, S)` and `Y ~ N(0, T)` have `E Xᵢ² = E Yᵢ²` for every
`i` and `E (Xᵢ - Xⱼ)² ≤ E (Yᵢ - Yⱼ)²` for all `i, j`, then for every real `τ`,
`P(∃ i, τ ≤ Xᵢ) ≤ P(∃ i, τ ≤ Yᵢ)`.

## Implementation notes

The proof follows Vershynin's route through the Gaussian comparison principle
`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`. For `n : ℕ`, the
function `Fₙ(x) = ∏ₖ h(n (τ - xₖ))`, where `h` is `Real.smoothTransition`, is smooth with bounded
second derivative (`TauCeti.exists_bound_iteratedFDeriv_two_prod_comp_eval`). Its mixed partials
`∂ᵢ∂ⱼ Fₙ = hₙ'(xᵢ) hₙ'(xⱼ) ∏_{k ≠ i, j} hₙ(xₖ)`, `i ≠ j`
(`TauCeti.iteratedFDeriv_two_prod_comp_eval_apply_single_of_ne`), are nonnegative because each
factor `hₙ(t) = h(n (τ - t))` is nonincreasing. Equal variances make the increment hypothesis
equivalent to `T i j ≤ S i j`, while the diagonal coefficients `S i i - T i i` vanish, so the
comparison principle gives `∫ Fₙ dN(0, T) ≤ ∫ Fₙ dN(0, S)`. As `n → ∞`, `Fₙ` tends pointwise to the
indicator of `{x | ∀ i, xᵢ < τ}`, with values in `[0, 1]`, and dominated convergence turns this into
the comparison of the probabilities of that event; its complement is `{x | ∃ i, τ ≤ xᵢ}`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Theorem 7.2.1
  and its proof, Theorem 7.2.9.
* D. Slepian, *The one-sided barrier problem for Gaussian noise*, Bell System Tech. J. 41 (1962),
  463–501.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma measurableSet_setOf_forall_lt [Countable ι] (τ : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i < τ} := by
  have : {x : EuclideanSpace ℝ ι | ∀ i, x i < τ} = ⋂ i, {x | x i < τ} := by ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt
    ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))) measurable_const

omit [DecidableEq ι] in
/-- The smoothed indicators `∏ₖ h(n (τ - yₖ))` integrate, as `n → ∞`, to the measure of
`{x | ∀ i, xᵢ < τ}`. -/
private lemma tendsto_integral_prod_smoothTransition (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (τ : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ y, ∏ k, Real.smoothTransition (n * (τ - y k)) ∂μ) atTop
      (𝓝 (μ.real {x | ∀ i, x i < τ})) := by
  set A : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i < τ}
  have hc (n : ℕ) : Continuous fun y : EuclideanSpace ℝ ι ↦
      ∏ k, Real.smoothTransition (n * (τ - y k)) :=
    (contDiff_prod (n := 0) fun k _ ↦ (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).contDiff).continuous
  have hb (n : ℕ) (y : EuclideanSpace ℝ ι) :
      ‖∏ k, Real.smoothTransition (n * (τ - y k))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (prod_nonneg fun k _ ↦ Real.smoothTransition.nonneg _)]
    exact prod_le_one₀ (fun k _ ↦ Real.smoothTransition.nonneg _)
      fun k _ ↦ Real.smoothTransition.le_one _
  have hlim (y : EuclideanSpace ℝ ι) : Tendsto (fun n : ℕ ↦
      ∏ k, Real.smoothTransition (n * (τ - y k))) atTop (𝓝 (A.indicator 1 y)) := by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.2 fun k ↦ (tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.2 (hy k))).eventually_ge_atTop 1] with n hn
      exact (prod_eq_one fun k _ ↦ Real.smoothTransition.one_of_one_le (hn k)).symm
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨k, hk⟩ : ∃ k, τ ≤ y k := by simpa [A] using hy
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (prod_eq_zero (mem_univ k) (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 hk)))).symm
  rw [← integral_indicator_one (measurableSet_setOf_forall_lt τ)]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (hc n).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all _ (hb n)) (ae_of_all _ hlim)

end TauCeti.Probability

open TauCeti TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Slepian's lemma** (Vershynin, Theorem 7.2.1). Let `S` and `T` be positive semidefinite with
equal diagonals, `S i i = T i i`, and with the increments of `N(0, S)` dominated by those of
`N(0, T)`: `S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j`. Then for every real `τ` the
`N(0, S)`-probability that some coordinate is at least `τ` is at most the `N(0, T)`-probability of
the same event. The equality of the variances cannot be dropped: for one coordinate with
variances `1` and `4`, the event `{x | -1 ≤ x}` has probabilities about `0.841` and `0.691`. -/
theorem Matrix.PosSemidef.slepian {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hdiag : ∀ i, S i i = T i i)
    (h : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) (τ : ℝ) :
    (multivariateGaussian 0 S).real {x | ∃ i, τ ≤ x i} ≤
      (multivariateGaussian 0 T).real {x | ∃ i, τ ≤ x i} := by
  have hcompl : {x : EuclideanSpace ℝ ι | ∃ i, τ ≤ x i} = {x | ∀ i, x i < τ}ᶜ := by
    ext x; simp
  rw [hcompl, measureReal_compl (measurableSet_setOf_forall_lt τ),
    measureReal_compl (measurableSet_setOf_forall_lt τ)]
  suffices (multivariateGaussian 0 T).real {x | ∀ i, x i < τ} ≤
      (multivariateGaussian 0 S).real {x | ∀ i, x i < τ} by
    simp only [probReal_univ]
    linarith
  refine le_of_tendsto_of_tendsto' (tendsto_integral_prod_smoothTransition _ τ)
    (tendsto_integral_prod_smoothTransition _ τ) fun n ↦ ?_
  have hg : ContDiff ℝ 2 fun t : ℝ ↦ Real.smoothTransition (n * (τ - t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hg' (t : ℝ) : deriv (fun t : ℝ ↦ Real.smoothTransition (n * (τ - t))) t ≤ 0 :=
    Antitone.deriv_nonpos fun a b hab ↦
      Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg)
  have hb (m : ℕ) : ∃ C, ∀ t, ‖iteratedFDeriv ℝ m
      (fun t : ℝ ↦ Real.smoothTransition (n * (τ - t))) t‖ ≤ C := by
    have hlin : (fun t : ℝ ↦ Real.smoothTransition (n * (τ - t))) =
        fun t ↦ Real.smoothTransition (-n * t + n * τ) :=
      funext fun t ↦ congrArg _ (by ring)
    rw [hlin]
    exact Real.smoothTransition.exists_bound_iteratedFDeriv_comp_mul_add _ _ m
  refine integral_le_integral_multivariateGaussian_of_sum_nonneg hS hT
    (contDiff_prod fun k _ ↦ hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).contDiff)
    (exists_bound_iteratedFDeriv_two_prod_comp_eval
      (φ := fun _ ↦ fun t ↦ Real.smoothTransition (n * (τ - t))) (fun _ ↦ hg)
      fun _ m _ ↦ hb m) fun x ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  refine mul_nonneg (by linarith [h i j, hdiag i, hdiag j]) ?_
  rw [iteratedFDeriv_two_prod_comp_eval_apply_single_of_ne
    (φ := fun _ ↦ fun t ↦ Real.smoothTransition (n * (τ - t))) (fun _ ↦ hg) x hij]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hg' _) (hg' _))
    (prod_nonneg fun k _ ↦ Real.smoothTransition.nonneg _)
