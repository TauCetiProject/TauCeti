/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.HansonWright
public import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Concentration of independent resolvent quadratic forms

For independent centered directionally sub-Gaussian complex coordinates of unit second moment,
the quadratic form of an independent Hermitian resolvent concentrates about its trace.

This estimate controls the replacement of quadratic forms by normalized traces in resolvent
self-consistency arguments. The case of the columns of a sample covariance matrix is in
`TauCeti.Probability.RandomMatrix.SampleCovariance.PopulationCovariance.Concentration`. The
spectral parameter can be in either open half-plane; no independence of real and imaginary parts
within a complex coordinate is assumed.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), §2.2, proof of Theorem 2.5.
* R. Vershynin, *High-Dimensional Probability* (2018), Theorem 6.2.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} {Z : ι → Ω → ℂ} {K : ℝ≥0}

/-- A scaled independent Hermitian resolvent quadratic form concentrates about its trace
multiplied by the common second moment.
The real scale `c` may vanish or be negative, and `d` bounds the number of coordinates.
The norm is the complex modulus, and `K` is the common directional sub-Gaussian variance proxy.
At real spectral parameters the bound is trivial. -/
theorem measureReal_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_smul_trace_gt_le
    (hind : iIndepFun Z P)
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    {v : ℝ} (hv : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = v)
    {A : Ω → Matrix ι ι ℂ} (hA : AEMeasurable A P)
    (hherm : ∀ᵐ ω ∂P, (A ω).IsHermitian) (hAZ : IndepFun A (fun ω i ↦ Z i ω) P)
    (z : ℂ) (c : ℝ) {d : ℝ} (hd : (Fintype.card ι : ℝ) ≤ d) {t : ℝ} :
    P.real {ω | t < ‖(c : ℂ) * (star (fun i ↦ Z i ω) ⬝ᵥ
        (A ω - z • 1)⁻¹ *ᵥ (fun i ↦ Z i ω) - (v : ℂ) * (A ω - z • 1)⁻¹.trace)‖} ≤
      2 * exp (-(1 / 150528) *
        min (t ^ 2 / ((K : ℝ) ^ 2 * (c ^ 2 * d * |z.im|⁻¹ ^ 2)))
          (t / ((K : ℝ) * (|c| * |z.im|⁻¹)))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  by_cases hz : z.im = 0
  · simp only [hz, abs_zero, _root_.inv_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, div_zero,
      min_self, exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have hm : Measurable (fun M : Matrix ι ι ℂ ↦ (c : ℂ) • (M - z • 1)⁻¹) := by fun_prop
  have hop : ∀ᵐ ω ∂P, ‖(c : ℂ) • (A ω - z • 1)⁻¹‖ ≤ |c| * |z.im|⁻¹ := by
    filter_upwards [hherm] with ω hω
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, RCLike.im_eq_complex_im] using
      mul_le_mul_of_nonneg_left (hω.l2_opNorm_inv_sub_smul_one_le hz) (abs_nonneg c)
  have hfrob : ∀ᵐ ω ∂P, ∑ i, ∑ j, ‖((c : ℂ) • (A ω - z • 1)⁻¹) i j‖ ^ 2 ≤
      c ^ 2 * d * |z.im|⁻¹ ^ 2 := by
    filter_upwards [hop] with ω hω
    calc
      _ ≤ (Fintype.card ι : ℝ) * ‖(c : ℂ) • (A ω - z • 1)⁻¹‖ ^ 2 :=
        Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq _
      _ ≤ (Fintype.card ι : ℝ) * (|c| * |z.im|⁻¹) ^ 2 := by gcongr
      _ ≤ d * (|c| * |z.im|⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ = _ := by rw [mul_pow, sq_abs]; ring
  have h := hind.measureReal_norm_star_dotProduct_mulVec_sub_sum_diag_gt_le_of_ae_bound
    hZ (hm.comp_aemeasurable hA) (hAZ.comp hm measurable_id) hfrob hop (t := t)
  have hform (ω : Ω) :
      star (fun i ↦ Z i ω) ⬝ᵥ ((c : ℂ) • (A ω - z • 1)⁻¹) *ᵥ (fun i ↦ Z i ω) -
        ∑ i, ((c : ℂ) • (A ω - z • 1)⁻¹) i i * ((P[fun ω' ↦ ‖Z i ω'‖ ^ 2] : ℝ) : ℂ) =
      (c : ℂ) * (star (fun i ↦ Z i ω) ⬝ᵥ (A ω - z • 1)⁻¹ *ᵥ
        (fun i ↦ Z i ω) - (v : ℂ) * (A ω - z • 1)⁻¹.trace) := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hv, Matrix.smul_apply, mul_sub]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  convert h using 1
  congr 1
  ext ω
  exact iff_of_eq (congrArg (fun w : ℂ ↦ t < ‖w‖) (hform ω).symm)

end ProbabilityTheory.iIndepFun
