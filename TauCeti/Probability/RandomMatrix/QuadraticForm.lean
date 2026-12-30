/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.HansonWright
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Concentration of independent resolvent quadratic forms

For independent centered complex coordinates of unit second moment that are sub-Gaussian in every
direction with a common variance proxy `K`, the quadratic form of an independent Hermitian resolvent
concentrates about its trace.

This estimate controls the replacement of quadratic forms by normalized traces in resolvent
self-consistency arguments. For the vector of the coordinates divided by the square root of their
number `n`, the deviation from the normalized trace has probability exponentially small in `n`. If
`K` does not depend on `n`, the deviation thus tends to zero almost surely along any sequence of
such vectors and independent Hermitian matrices. For zero matrices and the spectral parameter `i`
this is the almost sure convergence of the squared norms of such vectors. For the columns of a
sample covariance matrix see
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

open Filter MeasureTheory ProbabilityTheory Matrix Real Topology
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

/-- The exponent in the concentration bound for the normalized quadratic form is linear in the
number of coordinates. -/
private lemma min_div_eq_natCast_mul (n : ℕ) (t L η : ℝ) :
    min (t ^ 2 / (L ^ 2 * ((1 / n : ℝ) ^ 2 * n * η⁻¹ ^ 2))) (t / (L * (|(1 / n : ℝ)| * η⁻¹))) =
      n * min (t ^ 2 * η ^ 2 / L ^ 2) (t * η / L) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [mul_min_of_nonneg _ _ n.cast_nonneg, abs_of_nonneg (by positivity)]
  congr 1 <;> field_simp

/-- **Resolvent quadratic forms in a normalized direction.** Let `u` be the vector of `n`
independent complex variables with common second absolute moment `v`, divided by `√n`. Let the
variables be sub-Gaussian in every direction with the common variance proxy `K`, and let the
Hermitian matrix `A` be independent of `u`. Then `uᴴ (A - z)⁻¹ u` deviates from `v` times the
normalized trace of `(A - z)⁻¹` by more than `t` with probability at most `2 exp (-c n)`. For
fixed non-real `z`, positive `t` and positive `K`, one has `c > 0`. -/
theorem
    measureReal_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_mul_normalizedResolventTrace_gt_le
    (hind : iIndepFun Z P) (hZ : ∀ i, TauCeti.IsSubgaussianVector (Z i) K P) {v : ℝ}
    (hv : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = v) {A : Ω → Matrix ι ι ℂ} (hA : AEMeasurable A P)
    (hherm : ∀ᵐ ω ∂P, (A ω).IsHermitian) (hAZ : IndepFun A (fun ω i ↦ Z i ω) P) (z : ℂ) (t : ℝ) :
    P.real {ω | t < ‖star (fun i ↦ (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Z i ω) ⬝ᵥ
        (A ω - z • 1)⁻¹ *ᵥ (fun i ↦ (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Z i ω) -
          (v : ℂ) * (A ω).normalizedResolventTrace z‖} ≤
      2 * exp (Fintype.card ι * -(1 / 150528 *
        min (t ^ 2 * |z.im| ^ 2 / (K : ℝ) ^ 2) (t * |z.im| / K))) := by
  have h := hind.measureReal_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_smul_trace_gt_le
    (fun i ↦ by simpa only [RCLike.re_eq_complex_re] using
      TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1 (hZ i)) hv hA hherm
    hAZ z (1 / Fintype.card ι : ℝ) le_rfl (t := t)
  have hform (ω : Ω) : star (fun i ↦ (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Z i ω) ⬝ᵥ
      (A ω - z • 1)⁻¹ *ᵥ (fun i ↦ (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Z i ω) -
        (v : ℂ) * (A ω).normalizedResolventTrace z =
      ((1 / Fintype.card ι : ℝ) : ℂ) * (star (fun i ↦ Z i ω) ⬝ᵥ
        (A ω - z • 1)⁻¹ *ᵥ (fun i ↦ Z i ω) - (v : ℂ) * (A ω - z • 1)⁻¹.trace) := by
    have hu : (fun i ↦ (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) * Z i ω) =
        (((√(Fintype.card ι))⁻¹ : ℝ) : ℂ) • fun i ↦ Z i ω := by ext; simp
    rw [normalizedResolventTrace_def, hu, mulVec_smul, star_smul_dotProduct_smul, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_inv,
      Complex.inv_ofReal_sqrt_mul_self (Fintype.card ι).cast_nonneg]
    push_cast
    ring
  rw [min_div_eq_natCast_mul] at h
  simp only [hform]
  exact h.trans_eq (congrArg (2 * exp ·) (by ring))

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

/-- **Almost-sure concentration in a normalized direction.** For every `n` let
`Z n 0, …, Z n (n - 1)` be independent complex variables with common second absolute moment `v n`,
sub-Gaussian in every direction with a variance proxy `K` that does not depend on `n`, and let `uₙ`
be the vector `(Z n 0, …, Z n (n - 1)) / √n`. If the Hermitian `n × n` matrix `Aₙ` is independent of
`uₙ` for every `n`, with any coupling across `n`, then for non-real `z` almost surely
`uₙᴴ (Aₙ - z)⁻¹ uₙ` minus `v n` times the normalized trace of `(Aₙ - z)⁻¹` tends to `0`. -/
theorem ae_tendsto_star_dotProduct_inv_sub_smul_one_mulVec_sub_mul_normalizedResolventTrace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℝ≥0} {Z : ∀ n, Fin n → Ω → ℂ}
    (hind : ∀ n, iIndepFun (Z n) P) (hZ : ∀ n i, IsSubgaussianVector (Z n i) K P) {v : ℕ → ℝ}
    (hv : ∀ n i, ∫ ω, ‖Z n i ω‖ ^ 2 ∂P = v n) {A : ∀ n, Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ n, AEMeasurable (A n) P) (hherm : ∀ n, ∀ᵐ ω ∂P, (A n ω).IsHermitian)
    (hAZ : ∀ n, IndepFun (A n) (fun ω i ↦ Z n i ω) P) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ star (fun i ↦ (((√n)⁻¹ : ℝ) : ℂ) * Z n i ω) ⬝ᵥ
        (A n ω - z • 1)⁻¹ *ᵥ (fun i ↦ (((√n)⁻¹ : ℝ) : ℂ) * Z n i ω) -
          (v n : ℂ) * (A n ω).normalizedResolventTrace z) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hind 0).isProbabilityMeasure
  let L : ℝ≥0 := max K 1
  have : 0 < (L : ℝ) := by exact_mod_cast one_pos.trans_le (le_max_right K 1)
  have : 0 < |z.im| := abs_pos.2 hz
  refine MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top fun ε hε ↦ ?_
  -- The exceptional probabilities are at most `2 exp (-c n)` with `c > 0`.
  set c : ℝ := 1 / 150528 * min ((ε / 2) ^ 2 * |z.im| ^ 2 / (L : ℝ) ^ 2) (ε / 2 * |z.im| / L)
  have hc : 0 < c := by positivity
  refine ne_top_of_le_ne_top (Summable.tsum_ofReal_ne_top
    ((summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)).mul_left 2)) (tsum_le_tsum fun n ↦ ?_)
  have h := (hind n)
  |>.measureReal_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_mul_normalizedResolventTrace_gt_le
      (fun i ↦ (hZ n i).mono (le_max_left K 1)) (hv n) (hA n) (hherm n) (hAZ n) z (ε / 2)
  rw [Fintype.card_fin] at h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω ↦ ?_).trans h)
  exact (half_lt_self hε).trans_le (by simpa only [Set.mem_ofPred_eq, dist_zero_right] using hω)

/-- **Almost-sure convergence of the norm of a normalized vector.** For every `n` let
`Z n 0, …, Z n (n - 1)` be independent complex variables with common second absolute moment `v n`,
sub-Gaussian in every direction with a variance proxy `K` that does not depend on `n`. Then, with
any coupling across `n`, almost surely the squared Euclidean norm of the vector
`(Z n 0, …, Z n (n - 1)) / √n` minus `v n` tends to `0`. -/
theorem ae_tendsto_sum_norm_inv_sqrt_mul_sq_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℝ≥0} {Z : ∀ n, Fin n → Ω → ℂ}
    (hind : ∀ n, iIndepFun (Z n) P) (hZ : ∀ n i, IsSubgaussianVector (Z n i) K P) {v : ℕ → ℝ}
    (hv : ∀ n i, ∫ ω, ‖Z n i ω‖ ^ 2 ∂P = v n) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∑ i, ‖(((√n)⁻¹ : ℝ) : ℂ) * Z n i ω‖ ^ 2 - v n) atTop
      (𝓝 0) := by
  have : IsProbabilityMeasure P := (hind 0).isProbabilityMeasure
  -- The resolvent of the zero matrix at the point `i` is `i • 1`.
  have hinv (n : ℕ) : ((0 : Matrix (Fin n) (Fin n) ℂ) - Complex.I • 1)⁻¹ = Complex.I • 1 :=
    inv_eq_right_inv (by simp [smul_smul])
  have htrace {n : ℕ} (hn : n ≠ 0) :
      (0 : Matrix (Fin n) (Fin n) ℂ).normalizedResolventTrace Complex.I = Complex.I := by
    rw [normalizedResolventTrace_def, hinv, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), mul_one]
  have h := ae_tendsto_star_dotProduct_inv_sub_smul_one_mulVec_sub_mul_normalizedResolventTrace
    hind hZ hv (A := fun _ _ ↦ 0) (fun _ ↦ aemeasurable_const)
      (fun _ ↦ .of_forall fun _ ↦ isHermitian_zero) (fun _ ↦ indepFun_const_left _ _)
        (z := Complex.I) (by simp)
  filter_upwards [h] with ω hω
  have him := (Complex.continuous_im.tendsto _).comp hω
  rw [Complex.zero_im] at him
  refine him.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  rw [Function.comp_apply, htrace hn, hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    ← ofReal_sum_norm_sq_eq_dotProduct_star_self, mul_comm _ Complex.I, ← mul_sub,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sub, Complex.I_mul_im, Complex.ofReal_re]

end TauCeti.Probability
