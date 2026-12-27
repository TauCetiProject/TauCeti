/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# Random Fourier features

Let `Λ` be a probability measure on a real inner product space `E`, for instance the spectral
measure of a continuous stationary kernel (Bochner's theorem), and
`k(x, y) = ∫ cos ⟪ω, x - y⟫ dΛ(ω)`. Draw frequencies `ωⱼ` from `Λ` and phases `bⱼ` uniformly from
`[0, 2π]`, all independent, for `j` in a finite type `ι` with `D` elements. The *random Fourier
feature kernel*

`rffKernel s x y = D⁻¹ ∑ⱼ 2 cos (⟪ωⱼ, x⟫ + bⱼ) cos (⟪ωⱼ, y⟫ + bⱼ)`, for `s = ((ωⱼ, bⱼ))ⱼ`,

is the inner product of two feature vectors of length `D`. Since
`2 cos a cos b = cos (a - b) + cos (a + b)` and the uniform phase averages the second term to `0`,
its mean is `k(x, y)`. Each summand lies in `[-2, 2]`, so Hoeffding's inequality bounds the error at
a pair of points. The bound over a set of pairs of points is in
`TauCeti.Analysis.PositiveDefinite.Kernel.RandomFourier.Uniform`.

The random kernel is not a function of `x - y`; only its mean is.

## Main definitions

* `TauCeti.rffKernel`: the random Fourier feature kernel of finitely many pairs of a frequency and
  a phase. The law of the pairs is `Λ.prod (uniformMeasure 0 (2 * π))`.

## Main results

* `TauCeti.posSemidef_rffKernel`, `TauCeti.continuous_rffKernel`, `TauCeti.abs_rffKernel_le_two`:
  the random kernel is positive semidefinite, continuous and bounded by `2`.
* `TauCeti.integral_rffKernel`: it is an unbiased estimator of `k`.
* `TauCeti.measureReal_le_abs_rffKernel_sub_le`: the error at `(x, y)` is at least `ε` with
  probability at most `2 exp (-D ε² / 8)`.
* `TauCeti.abs_integral_integral_rffKernel_sub_le`: if the error is at most `ε` on `M × M`, then the
  double integral forms of the squared maximum mean discrepancy of two probability measures carried
  by `M` differ by at most `4 ε`.

## References

* A. Rahimi and B. Recht, *Random features for large-scale kernel machines*, Advances in Neural
  Information Processing Systems 20 (2007).
* D. J. Sutherland and J. Schneider, *On the error of random Fourier features*, Proceedings of the
  31st Conference on Uncertainty in Artificial Intelligence (2015), arXiv:1506.02785.
-/

public section

noncomputable section

open Function MeasureTheory Real
open TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

/-- The mean of `cos (t + n b)` over a phase `b` uniform on `[0, 2π]` is `0`, for an integer
`n ≠ 0`. -/
theorem integral_cos_add_intCast_mul_uniformMeasure (t : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ∫ b, cos (t + n * b) ∂uniformMeasure 0 (2 * π) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  rw [integral_uniformMeasure two_pi_pos.le, intervalIntegral.integral_comp_add_mul _ hn',
    integral_cos, mul_zero, add_zero, sin_add_int_mul_two_pi, sub_self, smul_zero, smul_zero]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **random Fourier feature kernel** `D⁻¹ ∑ⱼ 2 cos (⟪ωⱼ, x⟫ + bⱼ) cos (⟪ωⱼ, y⟫ + bⱼ)` of the
`D` pairs `s j = (ωⱼ, bⱼ)` of a frequency and a phase. It is `0` if there are no pairs. -/
def rffKernel (s : ι → E × ℝ) (x y : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, 2 * cos (⟪(s j).1, x⟫ + (s j).2) * cos (⟪(s j).1, y⟫ + (s j).2)

/-- The defining formula of `rffKernel`. -/
theorem rffKernel_def (s : ι → E × ℝ) (x y : E) : rffKernel s x y = (Fintype.card ι : ℝ)⁻¹ *
    ∑ j, 2 * cos (⟪(s j).1, x⟫ + (s j).2) * cos (⟪(s j).1, y⟫ + (s j).2) := (rfl)

/-- The random Fourier feature kernel is a sample mean over the features. -/
theorem rffKernel_eq_finiteMean (s : ι → E × ℝ) (x y : E) : rffKernel s x y = finiteMean ℝ fun j ↦
    2 * cos (⟪(s j).1, x⟫ + (s j).2) * cos (⟪(s j).1, y⟫ + (s j).2) := by
  rw [rffKernel_def, finiteMean_eq_inv_smul_sum, smul_eq_mul]

/-- The random Fourier feature kernel is symmetric. -/
theorem rffKernel_comm (s : ι → E × ℝ) (x y : E) : rffKernel s x y = rffKernel s y x := by
  simp only [rffKernel_def, mul_right_comm]

private theorem abs_two_mul_cos_mul_cos_le (a b : ℝ) : |2 * cos a * cos b| ≤ 2 := by
  rw [abs_mul, abs_mul, abs_two]
  nlinarith [abs_cos_le_one a, abs_cos_le_one b, abs_nonneg (cos a), abs_nonneg (cos b)]

/-- The random Fourier feature kernel is bounded by `2`. -/
theorem abs_rffKernel_le_two (s : ι → E × ℝ) (x y : E) : |rffKernel s x y| ≤ 2 := by
  rw [rffKernel_def, abs_mul, abs_inv, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_two_mul_cos_mul_cos_le _ _)) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left zero_le_two inv_mul_le_one

/-- The random Fourier feature kernel is continuous. -/
theorem continuous_rffKernel (s : ι → E × ℝ) : Continuous (uncurry (rffKernel s)) := by
  simp only [uncurry_def, rffKernel_def]
  fun_prop

/-- The random Fourier feature kernel varies by at most twice the mean length of the frequencies
times the displacement of its two arguments. -/
theorem abs_rffKernel_sub_rffKernel_le (s : ι → E × ℝ) (x y x' y' : E) :
    |rffKernel s x y - rffKernel s x' y'| ≤
      2 * finiteMean ℝ (fun j ↦ ‖(s j).1‖) * (‖x - x'‖ + ‖y - y'‖) := by
  have hc (ω u u' : E) (b : ℝ) : |cos (⟪ω, u⟫ + b) - cos (⟪ω, u'⟫ + b)| ≤ ‖ω‖ * ‖u - u'‖ := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [add_sub_add_right_eq_sub, ← inner_sub_right]
    exact abs_real_inner_le_norm _ _
  have hj (j : ι) : |2 * cos (⟪(s j).1, x⟫ + (s j).2) * cos (⟪(s j).1, y⟫ + (s j).2) -
      2 * cos (⟪(s j).1, x'⟫ + (s j).2) * cos (⟪(s j).1, y'⟫ + (s j).2)| ≤
      ‖(s j).1‖ * (2 * (‖x - x'‖ + ‖y - y'‖)) := by
    set a := cos (⟪(s j).1, x⟫ + (s j).2)
    set b := cos (⟪(s j).1, y⟫ + (s j).2)
    set a' := cos (⟪(s j).1, x'⟫ + (s j).2)
    set b' := cos (⟪(s j).1, y'⟫ + (s j).2)
    have h₁ : |(a - a') * b| ≤ ‖(s j).1‖ * ‖x - x'‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hc _ _ _ _)
    have h₂ : |a' * (b - b')| ≤ ‖(s j).1‖ * ‖y - y'‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hc _ _ _ _)
    have h : 2 * a * b - 2 * a' * b' = 2 * ((a - a') * b + a' * (b - b')) := by ring
    rw [h, abs_mul, abs_two]
    linarith [abs_add_le ((a - a') * b) (a' * (b - b'))]
  rw [rffKernel_def, rffKernel_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv,
    Nat.abs_cast, finiteMean_eq_inv_smul_sum, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hj j)) (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul]
  ring

/-- **The random Fourier feature kernel is positive semidefinite**, as a nonnegative multiple of the
Gram kernel of the feature vectors `(cos (⟪ωⱼ, x⟫ + bⱼ))ⱼ`. -/
theorem posSemidef_rffKernel (s : ι → E × ℝ) : Matrix.PosSemidef (rffKernel s) := by
  have h : rffKernel s = (Fintype.card ι : ℝ)⁻¹ • (2 : ℝ) • Matrix.gram ℝ fun x : E ↦
      WithLp.toLp 2 fun j ↦ cos (⟪(s j).1, x⟫ + (s j).2) := by
    ext x y
    simp [rffKernel_def, Matrix.gram_apply, PiLp.inner_apply, Finset.mul_sum, mul_assoc, mul_comm]
  rw [h]
  exact ((Matrix.posSemidef_gram ℝ _).smul zero_le_two).smul (by positivity)

variable [MeasurableSpace E] [OpensMeasurableSpace E] {Λ : Measure E}

omit [Fintype ι] in
/-- The mean of one summand over the uniform phase. -/
private theorem integral_two_mul_cos_mul_cos (a c : ℝ) :
    ∫ b, 2 * cos (a + b) * cos (c + b) ∂uniformMeasure 0 (2 * π) = cos (a - c) := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  have h (b : ℝ) : 2 * cos (a + b) * cos (c + b) = cos (a - c) + cos (a + c + (2 : ℤ) * b) := by
    rw [two_mul_cos_mul_cos]
    push_cast
    ring_nf
  have hi : Integrable (fun b ↦ cos (a + c + (2 : ℤ) * b)) (uniformMeasure 0 (2 * π)) :=
    .of_bound (by fun_prop) 1 (.of_forall fun b ↦ abs_cos_le_one _)
  simp only [h]
  rw [integral_add (integrable_const _) hi,
    integral_cos_add_intCast_mul_uniformMeasure _ two_ne_zero]
  simp

/-- A summand of the random kernel is measurable as a function of the frequency and the phase. -/
private theorem measurable_two_mul_cos_mul_cos (x y : E) :
    Measurable fun p : E × ℝ ↦ 2 * cos (⟪p.1, x⟫ + p.2) * cos (⟪p.1, y⟫ + p.2) := by
  have h (u : E) : Measurable fun p : E × ℝ ↦ ⟪p.1, u⟫ :=
    (continuous_id.inner continuous_const).measurable.comp measurable_fst
  exact (((h x).add measurable_snd).cos.const_mul 2).mul ((h y).add measurable_snd).cos

/-- The mean of one random Fourier feature. -/
private theorem integral_prod_two_mul_cos_mul_cos [IsProbabilityMeasure Λ] (x y : E) :
    ∫ p, 2 * cos (⟪p.1, x⟫ + p.2) * cos (⟪p.1, y⟫ + p.2) ∂Λ.prod (uniformMeasure 0 (2 * π)) =
      ∫ ω, cos ⟪ω, x - y⟫ ∂Λ := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  rw [integral_prod _ (.of_bound (measurable_two_mul_cos_mul_cos x y).aestronglyMeasurable 2
    (.of_forall fun p ↦ abs_two_mul_cos_mul_cos_le _ _))]
  simp only [integral_two_mul_cos_mul_cos, inner_sub_right]

/-- **Random Fourier features are unbiased**: for independent frequencies with law `Λ` and
independent phases uniform on `[0, 2π]`, the mean of `rffKernel s x y` is
`∫ cos ⟪ω, x - y⟫ dΛ(ω)`. -/
theorem integral_rffKernel [Nonempty ι] [IsProbabilityMeasure Λ] (x y : E) :
    ∫ s, rffKernel s x y ∂(Measure.pi fun _ : ι ↦ Λ.prod (uniformMeasure 0 (2 * π))) =
      ∫ ω, cos ⟪ω, x - y⟫ ∂Λ := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  simp only [rffKernel_eq_finiteMean]
  rw [integral_finiteMean_pi (f := fun p : E × ℝ ↦ 2 * cos (⟪p.1, x⟫ + p.2) * cos (⟪p.1, y⟫ + p.2))
    (.of_bound (measurable_two_mul_cos_mul_cos x y).aestronglyMeasurable 2
      (.of_forall fun p ↦ abs_two_mul_cos_mul_cos_le _ _)), integral_prod_two_mul_cos_mul_cos]

/-- **The pointwise error of random Fourier features**: for `D` independent pairs of a frequency
with law `Λ` and a phase uniform on `[0, 2π]`, the error of the random kernel at `(x, y)` is at
least `ε` with probability at most `2 exp (-D ε² / 8)`. -/
theorem measureReal_le_abs_rffKernel_sub_le [IsProbabilityMeasure Λ] (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
        {s | ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} ≤
      2 * exp (-(Fintype.card ι * ε ^ 2) / 8) := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact measureReal_le_one.trans (by simp)
  set P := Λ.prod (uniformMeasure 0 (2 * π))
  set X : E × ℝ → ℝ := fun p ↦ 2 * cos (⟪p.1, x⟫ + p.2) * cos (⟪p.1, y⟫ + p.2)
  have hD : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hX : Measurable X := measurable_two_mul_cos_mul_cos x y
  have hXb (p : E × ℝ) : X p ∈ Set.Icc (-2) 2 := abs_le.1 (abs_two_mul_cos_mul_cos_le _ _)
  have hsum (s : ι → E × ℝ) : ∑ j, (X (s j) - ∫ p, X p ∂P) =
      Fintype.card ι * (rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      rffKernel_def, mul_inv_cancel_left₀ hD.ne', integral_prod_two_mul_cos_mul_cos]
  have hexp : -2 * (Fintype.card ι * ε) ^ 2 / ∑ _j : ι, ((2 : ℝ) - -2) ^ 2 =
      -(Fintype.card ι * ε ^ 2) / 8 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have h₁ := measureReal_pi_sum_sub_integral_ge_le_exp (fun _ : ι ↦ P) (X := fun _ ↦ X)
    (fun _ ↦ hX.aemeasurable) (fun _ ↦ .of_forall hXb) (mul_nonneg hD.le hε)
  have h₂ := measureReal_pi_sum_sub_integral_ge_le_exp (fun _ : ι ↦ P) (X := fun _ p ↦ -X p)
    (a := fun _ ↦ -2) (b := fun _ ↦ 2) (fun _ ↦ hX.neg.aemeasurable)
    (fun _ ↦ .of_forall fun p ↦ ⟨by linarith [(hXb p).2], by linarith [(hXb p).1]⟩)
    (mul_nonneg hD.le hε)
  have hneg (s : ι → E × ℝ) : ∑ j, (-X (s j) - ∫ p, -X p ∂P) =
      Fintype.card ι * -(rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ) := by
    rw [integral_neg, mul_neg, ← hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [hsum, hneg, hexp, mul_le_mul_iff_right₀ hD] at h₁ h₂
  refine measureReal_le_abs_le_add.trans ?_
  linarith

/-- The kernel `(x, y) ↦ ∫ cos ⟪ω, x - y⟫ dΛ(ω)` of a finite measure `Λ` is continuous. -/
theorem continuous_integral_cos_inner_sub [IsFiniteMeasure Λ] :
    Continuous fun p : E × E ↦ ∫ ω, cos ⟪ω, p.1 - p.2⟫ ∂Λ := by
  refine continuous_of_dominated (fun p ↦ ?_) (fun p ↦ .of_forall fun ω ↦ abs_cos_le_one _)
    (integrable_const 1) (.of_forall fun ω ↦ by fun_prop)
  exact (continuous_cos.comp (continuous_id.inner continuous_const)).measurable.aestronglyMeasurable

/-- If `‖ω‖` is integrable for `Λ`, the kernel `(x, y) ↦ ∫ cos ⟪ω, x - y⟫ dΛ(ω)` varies by at most
`∫ ‖ω‖ dΛ` times the displacement of its two arguments. -/
theorem abs_integral_cos_inner_sub_sub_le [IsFiniteMeasure Λ] (hΛ : Integrable (fun ω ↦ ‖ω‖) Λ)
    (x y x' y' : E) :
    |∫ ω, cos ⟪ω, x - y⟫ ∂Λ - ∫ ω, cos ⟪ω, x' - y'⟫ ∂Λ| ≤
      (∫ ω, ‖ω‖ ∂Λ) * (‖x - x'‖ + ‖y - y'‖) := by
  have hi (u : E) : Integrable (fun ω ↦ cos ⟪ω, u⟫) Λ :=
    .of_bound (continuous_cos.comp
      (continuous_id.inner continuous_const)).measurable.aestronglyMeasurable 1
      (.of_forall fun ω ↦ abs_cos_le_one _)
  rw [← integral_sub (hi _) (hi _), ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hΛ.mul_const _) (.of_forall fun ω ↦ ?_)
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← inner_sub_right, sub_sub_sub_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))

/-- **Random Fourier features and the squared MMD.** If the random kernel is within `ε` of the
kernel on `M × M`, then its double integral form `∫∫ k dμ dμ - 2 ∫∫ k dν dμ + ∫∫ k dν dν` is within
`4 ε` of that of the kernel, for all probability measures `μ` and `ν` which are carried by `M`. -/
theorem abs_integral_integral_rffKernel_sub_le [SecondCountableTopology E] [IsFiniteMeasure Λ]
    {M : Set E} {s : ι → E × ℝ} {ε : ℝ}
    (h : ∀ x ∈ M, ∀ y ∈ M, |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ| ≤ ε) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ M)
    (hν : ∀ᵐ x ∂ν, x ∈ M) :
    |(∫ x, ∫ y, rffKernel s x y ∂μ ∂μ - 2 * ∫ x, ∫ y, rffKernel s x y ∂ν ∂μ +
        ∫ x, ∫ y, rffKernel s x y ∂ν ∂ν) -
      (∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂μ ∂μ - 2 * ∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂ν ∂μ +
        ∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂ν ∂ν)| ≤ 4 * ε := by
  have hM : ∀ᵐ x ∂(μ + ν), x ∈ M := ae_add_measure_iff.2 ⟨hμ, hν⟩
  refine abs_integral_integral_sub_two_mul_add_sub_le
    (.of_bound (continuous_rffKernel s).aestronglyMeasurable 2
      (.of_forall fun p ↦ abs_rffKernel_le_two s p.1 p.2))
    (.of_bound continuous_integral_cos_inner_sub.aestronglyMeasurable (Λ.real Set.univ)
      (.of_forall fun p ↦ ?_)) ?_
  · exact (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ abs_cos_le_one _)).trans_eq
      (one_mul _)
  · filter_upwards [hM] with x hx
    filter_upwards [hM] with y hy using h x hx y hy

end TauCeti
