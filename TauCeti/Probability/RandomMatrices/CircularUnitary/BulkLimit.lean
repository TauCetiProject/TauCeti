/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.SineKernel
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Kernel
import TauCeti.Analysis.Fourier.PeriodicSinc
import TauCeti.Analysis.SumIntegralComparisons.Lipschitz
import TauCeti.Topology.Circle.Metric

/-!
# The sine kernel as the scaling limit of the CUE kernel

The CUE kernel `K_n(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ - ψ)}` of size `n` has the constant density
`K_n(θ, θ) = n / (2π)`. Rescaling the eigenangles by `n / (2π)` gives unit mean spacing, and the
rescaled kernel is a Riemann sum,
`(2π / n) K_n(2πx / n, 2πy / n) = n⁻¹ ∑_{k<n} e^{2πi (k / n) (x - y)}`,
of the integral `∫₀¹ e^{2πit(x - y)} dt = e^{iπ(x - y)} K(x, y)`, where `K` is the sine kernel.
Since `t ↦ e^{2πit(x - y)}` is `2π|x - y|`-Lipschitz, the error is at most `2π|x - y| / n`
(`TauCeti.Probability.norm_two_pi_div_mul_cueKernel_sub_le`), so the rescaled CUE kernels converge
to `e^{iπ(x - y)} K(x, y)` locally uniformly on `ℝ²`.

The phase `e^{iπ(x - y)} = e^{iπx} conj (e^{iπy})` is a gauge factor: it cancels in every kernel
determinant and in every modulus `|K(x, y)|`. So the rescaled kernel determinants
`det[(2π / n) K_n(2πxᵢ / n, 2πxⱼ / n)]`, which give the correlation functions of the determinantal
ensemble of the CUE, converge to the sine-kernel determinants `det[K(xᵢ, xⱼ)]`, and the CUE pair
correlation function, evaluated at the rescaled points, converges to the pair correlation function
`1 - K(x, y)²` of the sine kernel.

## Main results

* `TauCeti.Probability.norm_two_pi_div_mul_cueKernel_sub_le`: the quantitative bound.
* `TauCeti.Probability.tendstoLocallyUniformly_two_pi_div_mul_cueKernel`: locally uniform
  convergence of the rescaled CUE kernels.
* `TauCeti.Probability.tendsto_det_two_pi_div_mul_cueKernel`: convergence of the rescaled kernel
  determinants to the sine-kernel determinants.
* `TauCeti.Probability.tendsto_pairCorrelation_cueKernel`: convergence of the pair correlation
  functions.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.1 (the sine kernel) and §4.1 (the circular unitary
  ensemble).
* F. J. Dyson, *Statistical theory of the energy levels of complex systems. III*,
  J. Math. Phys. 3 (1962), 166–175.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Finset

namespace TauCeti.Probability

variable {n : ℕ}

/-- The rescaled CUE kernel is a Riemann sum:
`(2π / n) K_n(2πx / n, 2πy / n) = n⁻¹ ∑_{k<n} e^{2πi (k / n) (x - y)}`. -/
private theorem two_pi_div_mul_cueKernel_eq_sum (n : ℕ) (x y : ℝ) :
    (2 * Real.pi / n : ℂ) * cueKernel n (2 * Real.pi * x / n) (2 * Real.pi * y / n) =
      (n : ℝ)⁻¹ • ∑ k ∈ range n, exp ((2 * Real.pi * (x - y) * (k * (n : ℝ)⁻¹) : ℝ) * I) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [cueKernel_eq_sum, ← mul_assoc, smul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [real_smul]
  congr 1
  · push_cast
    field_simp
  · congr 1
    push_cast
    ring

/-- **The rescaled CUE kernel is close to the sine kernel**: for `n ≠ 0`,
`‖(2π / n) K_n(2πx / n, 2πy / n) - e^{iπ(x - y)} K(x, y)‖ ≤ 2π|x - y| / n`, where `K_n` is the CUE
kernel and `K` the sine kernel. -/
theorem norm_two_pi_div_mul_cueKernel_sub_le (hn : n ≠ 0) (x y : ℝ) :
    ‖(2 * Real.pi / n : ℂ) * cueKernel n (2 * Real.pi * x / n) (2 * Real.pi * y / n) -
        exp ((Real.pi * (x - y) : ℝ) * I) * sineKernel x y‖ ≤ 2 * Real.pi * |x - y| / n := by
  -- the phase `t ↦ e^{ict}`, `c = 2π (x - y)`, is `|c|`-Lipschitz since `Circle.exp` is
  -- `1`-Lipschitz
  set c := 2 * Real.pi * (x - y)
  have hf : LipschitzWith ‖c‖₊ fun t : ℝ ↦ exp ((c * t : ℝ) * I) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have h := lipschitzWith_one_circleExp.dist_le_mul (c * s) (c * t)
    rw [Circle.dist_eq_norm_coe_sub, Circle.coe_exp, Circle.coe_exp, NNReal.coe_one, one_mul,
      Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq] at h
    rwa [coe_nnNorm, Real.norm_eq_abs, dist_eq_norm]
  have h := (hf.lipschitzOnWith (s := Set.Icc 0 1)).norm_smul_sum_sub_integral_le zero_le_one hn
  -- `∫₀¹ e^{2πit(x - y)} dt = e^{iπ(x - y)} sinc (π (x - y))`
  have hI : ∫ t in (0 : ℝ)..1, exp ((c * t : ℝ) * I) =
      exp ((Real.pi * (x - y) : ℝ) * I) * sineKernel x y := by
    rw [sineKernel_def, ← Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc]
    congr 1
    ext t
    congr 1
    simp only [c]
    push_cast
    ring
  simp only [sub_zero, zero_add, one_div] at h
  rw [← two_pi_div_mul_cueKernel_eq_sum, hI,
    coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h
  simpa only [one_pow, mul_one] using h

/-- **The sine kernel is the bulk scaling limit of the CUE kernel**: the rescaled CUE kernels
`(x, y) ↦ (2π / n) K_n(2πx / n, 2πy / n)` converge locally uniformly on `ℝ²` to
`(x, y) ↦ e^{iπ(x - y)} K(x, y)`, where `K` is the sine kernel. -/
theorem tendstoLocallyUniformly_two_pi_div_mul_cueKernel :
    TendstoLocallyUniformly
      (fun (n : ℕ) (p : ℝ × ℝ) ↦
        (2 * Real.pi / n : ℂ) * cueKernel n (2 * Real.pi * p.1 / n) (2 * Real.pi * p.2 / n))
      (fun p ↦ exp ((Real.pi * (p.1 - p.2) : ℝ) * I) * sineKernel p.1 p.2) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro C hC
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
    (continuous_fst.sub continuous_snd : Continuous fun p : ℝ × ℝ ↦ p.1 - p.2).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ ↦ 2 * Real.pi * R / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ne_atTop 0] with n hn hn0 p hp
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ 2 * Real.pi * |p.1 - p.2| / n := norm_two_pi_div_mul_cueKernel_sub_le hn0 p.1 p.2
    _ ≤ 2 * Real.pi * R / n := by
      gcongr
      rw [← Real.norm_eq_abs]
      exact hR p hp
    _ < ε := hn

/-- Pointwise form of `TauCeti.Probability.tendstoLocallyUniformly_two_pi_div_mul_cueKernel`:
`(2π / n) K_n(2πx / n, 2πy / n) → e^{iπ(x - y)} K(x, y)`. -/
theorem tendsto_two_pi_div_mul_cueKernel (x y : ℝ) :
    Tendsto (fun n : ℕ ↦
        (2 * Real.pi / n : ℂ) * cueKernel n (2 * Real.pi * x / n) (2 * Real.pi * y / n))
      atTop (𝓝 (exp ((Real.pi * (x - y) : ℝ) * I) * sineKernel x y)) :=
  (tendstoLocallyUniformly_two_pi_div_mul_cueKernel.tendstoLocallyUniformlyOn
    (s := Set.univ)).tendsto_at (Set.mem_univ (x, y))

/-- **The rescaled CUE kernel determinants converge to the sine-kernel determinants**: for every
finite family of points `xᵢ`, `det[(2π / n) K_n(2πxᵢ / n, 2πxⱼ / n)] → det[K(xᵢ, xⱼ)]`. For `k`
points the left side is `(2π / n) ^ k` times the CUE kernel determinant `det[K_n(θᵢ, θⱼ)]` at
`θᵢ = 2πxᵢ / n`, the determinantal form of the `k`-point correlation function. -/
theorem tendsto_det_two_pi_div_mul_cueKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ (Matrix.of fun i j ↦ (2 * Real.pi / n : ℂ) *
        cueKernel n (2 * Real.pi * x i / n) (2 * Real.pi * x j / n)).det)
      atTop (𝓝 (Matrix.of fun i j ↦ (sineKernel (x i) (x j) : ℂ)).det) := by
  -- the phases `e^{iπ(xᵢ - xⱼ)} = e^{iπxᵢ} e^{-iπxⱼ}` cancel in the determinant
  have hdet : (Matrix.of fun i j ↦ (sineKernel (x i) (x j) : ℂ)).det =
      (Matrix.of fun i j ↦ exp ((Real.pi * (x i - x j) : ℝ) * I) * sineKernel (x i) (x j)).det := by
    have hM : (Matrix.of fun i j ↦ exp ((Real.pi * (x i - x j) : ℝ) * I) *
        (sineKernel (x i) (x j) : ℂ)) = Matrix.of fun i j ↦ exp ((Real.pi * x i : ℝ) * I) *
          (exp (-((Real.pi * x j : ℝ) * I)) * sineKernel (x i) (x j)) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, ← mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    have h1 := Matrix.det_mul_column (fun i ↦ exp ((Real.pi * x i : ℝ) * I))
      (Matrix.of fun i j ↦ exp (-((Real.pi * x j : ℝ) * I)) * (sineKernel (x i) (x j) : ℂ))
    have h2 := Matrix.det_mul_row (fun j ↦ exp (-((Real.pi * x j : ℝ) * I)))
      (Matrix.of fun i j ↦ (sineKernel (x i) (x j) : ℂ))
    simp only [Matrix.of_apply] at h1 h2
    rw [hM, h1, h2, ← mul_assoc, ← prod_mul_distrib]
    simp only [← exp_add, add_neg_cancel, exp_zero, prod_const_one, one_mul]
  rw [hdet]
  refine (continuous_id.matrix_det.tendsto _).comp
    (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_)
  exact tendsto_two_pi_div_mul_cueKernel (x i) (x j)

/-- **The CUE pair correlation function in the bulk scaling limit**: at the rescaled points
`2πx / n` and `2πy / n`, the pair correlation function of the CUE kernel tends to the pair
correlation function `1 - K(x, y)²` of the sine kernel. -/
theorem tendsto_pairCorrelation_cueKernel (x y : ℝ) :
    Tendsto (fun n : ℕ ↦
        pairCorrelation (cueKernel n) (2 * Real.pi * x / n) (2 * Real.pi * y / n))
      atTop (𝓝 (pairCorrelation sineKernel x y)) := by
  have hre (n : ℕ) (ξ : ℝ) : RCLike.re (cueKernel n ξ ξ) = n / (2 * Real.pi) := by
    rw [cueKernel_self, show (n : ℂ) / (2 * Real.pi) = ((n / (2 * Real.pi) : ℝ) : ℂ) by
      push_cast; ring, RCLike.re_to_complex, ofReal_re]
  have heq : (fun n : ℕ ↦ 1 - ‖(2 * Real.pi / n : ℂ) *
      cueKernel n (2 * Real.pi * x / n) (2 * Real.pi * y / n)‖ ^ 2) =ᶠ[atTop]
      fun n : ℕ ↦ pairCorrelation (cueKernel n) (2 * Real.pi * x / n) (2 * Real.pi * y / n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [pairCorrelation_def, hre, hre, norm_mul, mul_pow,
      show ‖(2 * Real.pi / n : ℂ)‖ = 2 * Real.pi / n by
        rw [show (2 * Real.pi / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_of_nonneg (by positivity)]]
    field_simp
  have hlim : ‖exp ((Real.pi * (x - y) : ℝ) * I) * (sineKernel x y : ℂ)‖ ^ 2 =
      sineKernel x y ^ 2 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs, sq_abs]
  rw [pairCorrelation_sineKernel, ← hlim]
  exact (tendsto_const_nhds.sub ((tendsto_two_pi_div_mul_cueKernel x y).norm.pow 2)).congr' heq

end TauCeti.Probability
