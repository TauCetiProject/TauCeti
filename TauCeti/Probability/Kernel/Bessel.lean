/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.NoncentralChi.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.CompletelyMonotone.Laplace.Continuity
import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChi.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.Projection
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Transition kernels of the Bessel processes

The Bessel process of dimension `k` is the distance to the origin of a `k`-dimensional Brownian
motion. Started at `r`, it has at time `t > 0` the law of `√t * √X`, where `X` is a noncentral
chi-squared variable with `k` degrees of freedom and noncentrality `r ^ 2 / t`. This law makes sense
for every real dimension `k ≥ 0`. This file defines the corresponding Markov kernels
`besselTransitionKernel k t` on `[0, ∞)`, with the identity kernel at time zero, and proves that
they form a weakly continuous semigroup with Brownian scaling.

The proofs use the integral of `exp (-(l * y ^ 2))` for `l ≥ 0`, which is explicit. It determines a
finite measure on `[0, ∞)`, because it is the Laplace transform of the law of the square.

## Main definitions

* `TauCeti.Probability.besselTransitionKernel k t`: the transition kernel of the Bessel process of
  dimension `k` over a time `t`.

## Main results

* `TauCeti.Probability.map_nnNorm_add_map_sqrt_smul_stdGaussian`: in integer dimension, the kernel
  gives the laws of the norms of isotropic Gaussian vectors.
* `TauCeti.Probability.map_coe_besselTransitionKernel_eq_withDensity`: for `k`, `t` and `r`
  positive, the density of `besselTransitionKernel k t r` in terms of the modified Bessel function
  of order `k / 2 - 1`.
* `TauCeti.Probability.map_coe_besselTransitionKernel_three_eq_withDensity`: in dimension three,
  for `t` and `r` positive, the density at `y > 0` is `(y / r) * (p_t(r, y) - p_t(r, -y))`, where
  `p_t(r, ·)` is the Gaussian density of mean `r` and variance `t`.
* `TauCeti.Probability.besselTransitionKernel_singleton_zero`: in positive dimension the origin has
  probability zero, except at time zero for the starting point zero.
* `TauCeti.Probability.integral_exp_neg_mul_sq_besselTransitionKernel`: the integral of
  `exp (-(l * y ^ 2))`.
* `TauCeti.Probability.integral_exp_neg_mul_sum_add_sq_pi_gaussianReal`: the same integral in
  coordinates, for the squared norm of a Gaussian vector with independent coordinates.
* `TauCeti.Probability.besselTransitionKernel_comp`: the Chapman–Kolmogorov identity.
* `TauCeti.Probability.map_mul_besselTransitionKernel`: Brownian scaling.
* `TauCeti.Probability.continuous_besselTransitionKernel`: the laws depend weakly continuously on
  the dimension, the time and the starting point, also at time zero.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter XI, §1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- **The transition kernel of the Bessel process** of dimension `k` over a time `t`, on `[0, ∞)`.
For `t > 0` the measure at the starting point `r` is the noncentral chi law with `k` degrees of
freedom, noncentrality `r / √t` and scale `√t`; for `t = 0` it is the point mass at `r`. -/
noncomputable def besselTransitionKernel (k t : ℝ≥0) : Kernel ℝ≥0 ℝ≥0 :=
  if t = 0 then Kernel.id else
    { toFun r := (noncentralChiMeasure k (r / NNReal.sqrt t) √t).map Real.toNNReal
      measurable' := by
        have h : Measurable fun r : ℝ≥0 ↦ ((k : ℝ), r / NNReal.sqrt t, √(t : ℝ)) := by
          fun_prop
        exact (Measure.measurable_map _ measurable_real_toNNReal).comp
          (measurable_noncentralChiMeasure.comp h) }

variable (k t r : ℝ≥0)

/-- Over the time zero the Bessel process does not move. -/
@[simp]
theorem besselTransitionKernel_zero : besselTransitionKernel k 0 = Kernel.id := by
  simp [besselTransitionKernel]

variable {t} in
/-- At a positive time, `besselTransitionKernel k t r` is a noncentral chi law, as a measure on
`ℝ≥0`. -/
theorem besselTransitionKernel_apply (ht : t ≠ 0) : besselTransitionKernel k t r =
    (noncentralChiMeasure k (r / NNReal.sqrt t) √t).map Real.toNNReal := by
  simp [besselTransitionKernel, ht]

/-- The Bessel transition kernels are Markov kernels in every dimension `k ≥ 0`. -/
instance : IsMarkovKernel (besselTransitionKernel k t) := by
  refine ⟨fun r ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · rw [besselTransitionKernel_zero]
    infer_instance
  · rw [besselTransitionKernel_apply k r ht]
    have := isProbabilityMeasure_noncentralChiMeasure (δ := r / NNReal.sqrt t) k.coe_nonneg
      (s := √t) (by simpa [pos_iff_ne_zero] using ht)
    infer_instance

variable {t} in
/-- At a positive time, `besselTransitionKernel k t r` is a noncentral chi law, as a measure on
`ℝ`. -/
theorem map_coe_besselTransitionKernel (ht : t ≠ 0) :
    (besselTransitionKernel k t r).map ((↑) : ℝ≥0 → ℝ) =
    noncentralChiMeasure k (r / NNReal.sqrt t) √t := by
  rw [besselTransitionKernel_apply k r ht, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_nonneg_noncentralChiMeasure k (r / NNReal.sqrt t) √t] with x hx
  simp [hx]

/-- For a Gaussian vector `Z` with mean zero and covariance `t` times the identity, the law of
`‖x + Z‖` is `besselTransitionKernel d t ‖x‖`, where `d` is the dimension of `E`. -/
theorem map_nnNorm_add_map_sqrt_smul_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) (t : ℝ≥0) :
    ((stdGaussian E).map (fun z ↦ √(t : ℝ) • z)).map (fun z ↦ ‖x + z‖₊) =
      besselTransitionKernel (Module.finrank ℝ E) t ‖x‖₊ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Kernel.id_apply, Function.comp_def]
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 ht)
  have hv : ‖x‖₊ / NNReal.sqrt t = ‖(√(t : ℝ))⁻¹ • x‖₊ := by
    ext
    simp [norm_smul_of_nonneg, div_eq_inv_mul]
  rw [besselTransitionKernel_apply _ _ ht, noncentralChiMeasure_of_scale_pos hs, hv,
    NNReal.coe_natCast, ← map_norm_sq_add_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  have h : ‖x + √(t : ℝ) • z‖ = √t * ‖(√(t : ℝ))⁻¹ • x + z‖ := by
    rw [← norm_smul_of_nonneg hs.le, smul_add, smul_inv_smul₀ hs.ne']
  simp [h, mul_nonneg hs.le]

/-- If `1 + 2 * l * t > 0`, the integral of `exp (-(l * y ^ 2))` against
`besselTransitionKernel k t r` is
`(1 + 2 * l * t) ^ (-k / 2) * exp (-(l * r ^ 2 / (1 + 2 * l * t)))`. For `l ≥ 0` this is the Laplace
transform of the law of the square of the Bessel process; for negative `l` it is an exponential
moment of the square. -/
theorem integral_exp_neg_mul_sq_besselTransitionKernel {l : ℝ} (hl : 0 < 1 + 2 * l * t) :
    ∫ y, exp (-(l * (y : ℝ) ^ 2)) ∂besselTransitionKernel k t r =
      (1 + 2 * l * t) ^ (-(k / 2) : ℝ) * exp (-(l * r ^ 2 / (1 + 2 * l * t))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Kernel.id_apply]
  have hs : 0 < √(t : ℝ) := by simpa [pos_iff_ne_zero] using ht
  have hs2 : √(t : ℝ) ^ 2 = t := sq_sqrt t.coe_nonneg
  have h := mgf_id_noncentralChiSquaredMeasure k.coe_nonneg ((r / NNReal.sqrt t) ^ 2)
    (t := -(l * t)) (by linarith)
  rw [← integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (f := fun y ↦ exp (-(l * y ^ 2))) (by fun_prop)
    (by fun_prop), map_coe_besselTransitionKernel k r ht,
    ← integral_map (φ := fun y : ℝ ↦ y ^ 2) (f := fun y ↦ exp (-(l * y))) (by fun_prop)
    (by fun_prop), noncentralChiMeasure_map_sq hs, integral_map (by fun_prop) (by fun_prop), hs2]
  convert h using 1
  · simp only [mgf, id_eq]
    congr! 3
    ring
  · rw [NNReal.coe_pow, NNReal.coe_div, Real.coe_sqrt, div_pow, hs2]
    congr 2
    · ring
    · have : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      rw [← neg_div, show 1 - 2 * -(l * t) = 1 + 2 * l * t by ring]
      congr 1
      field_simp

/-- The Laplace transform of `‖c + ξ‖²` for a centred Gaussian vector `ξ` with `d` independent
coordinates of variance `t`: if `1 + 2 * l * t > 0`, the integral of `exp (-(l * ∑ᵢ (cᵢ + ξᵢ) ^ 2))`
is `(1 + 2 * l * t) ^ (-d / 2) * exp (-(l / (1 + 2 * l * t) * ∑ᵢ cᵢ ^ 2))`.
This is `integral_exp_neg_mul_sq_besselTransitionKernel` written in coordinates. -/
theorem integral_exp_neg_mul_sum_add_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {l : ℝ} (hl : 0 < 1 + 2 * l * t) :
    ∫ z, exp (-(l * ∑ i, (c i + z i) ^ 2)) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 t) =
      (1 + 2 * l * t) ^ (-((Fintype.card ι : ℝ) / 2)) *
        exp (-(l / (1 + 2 * l * t) * ∑ i, c i ^ 2)) := by
  -- The norm of `c + ξ` in Euclidean coordinates follows the Bessel transition kernel.
  have hlaw : ((Measure.pi fun _ : ι ↦ gaussianReal 0 t).map (WithLp.toLp 2)).map
      (fun z ↦ ‖WithLp.toLp 2 c + z‖₊) =
      besselTransitionKernel (Fintype.card ι) t ‖WithLp.toLp 2 c‖₊ := by
    rw [map_toLp_pi_gaussianReal_zero, map_nnNorm_add_map_sqrt_smul_stdGaussian,
      finrank_euclideanSpace]
  have hsq (v : ι → ℝ) : ((‖WithLp.toLp 2 v‖₊ : ℝ≥0) : ℝ) ^ 2 = ∑ i, v i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  calc _ = ∫ r : ℝ≥0, exp (-(l * (r : ℝ) ^ 2))
          ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 t).map (WithLp.toLp 2)).map
            (fun z ↦ ‖WithLp.toLp 2 c + z‖₊) := by
        rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
        simp only [← WithLp.toLp_add, hsq, Pi.add_apply]
    _ = _ := by
        rw [hlaw, integral_exp_neg_mul_sq_besselTransitionKernel _ _ _ hl, hsq]
        push_cast
        ring_nf

variable {k t r} in
/-- **The density of the Bessel transition kernel.** For `k`, `t` and `r` positive, the law of the
Bessel process of dimension `k` started at `r` has at time `t` the density
`(y / t) * (y / r) ^ ν * exp (-(r ^ 2 + y ^ 2) / (2 * t)) * I_ν (r * y / t)` on `(0, ∞)`, where
`ν = k / 2 - 1` and `I_ν` is the modified Bessel function. -/
theorem map_coe_besselTransitionKernel_eq_withDensity (hk : k ≠ 0) (ht : t ≠ 0) (hr : r ≠ 0) :
    (besselTransitionKernel k t r).map (↑) = (volume.restrict (Ioi (0 : ℝ))).withDensity fun y ↦
      ENNReal.ofReal (y / t * (y / r) ^ (k / 2 - 1 : ℝ) * exp (-(r ^ 2 + y ^ 2) / (2 * t)) *
        besselI (k / 2 - 1) (r * y / t)) := by
  have hs : 0 < √(t : ℝ) := by simpa [pos_iff_ne_zero] using ht
  have hs2 : √(t : ℝ) ^ 2 = t := sq_sqrt t.coe_nonneg
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  rw [map_coe_besselTransitionKernel k r ht,
    noncentralChiMeasure_eq_withDensity (by exact_mod_cast hk),
    ← withDensity_indicator measurableSet_Ioi]
  congr 1
  ext y
  rcases le_or_gt y 0 with hy | hy
  · simp [hy, noncentralChiPDF_of_nonpos]
  rw [indicator_of_mem (mem_Ioi.2 hy), noncentralChiPDF_eq_ofReal, noncentralChiPDFReal_eq_besselI
    k.coe_nonneg (by positivity) hs hy, NNReal.coe_div, Real.coe_sqrt, hs2]
  have h1 : √(t : ℝ) * (r / √t) = r := by field_simp
  have h2 : (r : ℝ) / √t * y / √t = r * y / t := by
    rw [div_mul_eq_mul_div, div_div, mul_self_sqrt t.coe_nonneg]
  have h3 : -((y / √t) ^ 2 + (r / √t) ^ 2) / 2 =
      -(r ^ 2 + y ^ 2) / (2 * t) := by
    rw [div_pow, div_pow, hs2]
    field_simp
    ring
  rw [h1, h2, h3]
  congr 1
  ring

variable {t r} in
/-- **The density of the Bessel transition kernel of dimension three.** For `t` and `r` positive,
the law of the three-dimensional Bessel process started at `r` has at time `t` the density
`(y / r) * (p_t(r, y) - p_t(r, -y))` on `(0, ∞)`, where `p_t(r, ·)` is the Gaussian density of mean
`r` and variance `t`. The difference is the transition density of Brownian motion killed at `0`. -/
theorem map_coe_besselTransitionKernel_three_eq_withDensity (ht : t ≠ 0) (hr : r ≠ 0) :
    (besselTransitionKernel 3 t r).map (↑) = (volume.restrict (Ioi (0 : ℝ))).withDensity fun y ↦
      ENNReal.ofReal (y / r * (gaussianPDFReal r t y - gaussianPDFReal r t (-y))) := by
  rw [map_coe_besselTransitionKernel_eq_withDensity three_ne_zero ht hr]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_)
  have hy' : 0 < y := hy
  have hexp (z : ℝ) : exp (-(z - r) ^ 2 / (2 * t)) =
      exp (-(r ^ 2 + z ^ 2) / (2 * t)) * exp (r * z / t) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hsqrt : √(y / r) * √(2 / (π * (r * y / t))) = 2 * t / r * (√(2 * π * t))⁻¹ := by
    rw [← sqrt_inv, ← sqrt_mul (by positivity),
      ← sqrt_sq (show 0 ≤ 2 * t / (r : ℝ) by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hdiff : gaussianPDFReal r t y - gaussianPDFReal r t (-y) = (√(2 * π * t))⁻¹ *
      exp (-(r ^ 2 + y ^ 2) / (2 * t)) * (2 * sinh (r * y / t)) := by
    simp only [gaussianPDFReal, hexp]
    simp only [neg_sq, mul_neg, neg_div, sinh_eq]
    ring
  have hI : (y / r) ^ ((3 : ℝ≥0) / 2 - 1 : ℝ) * besselI ((3 : ℝ≥0) / 2 - 1) (r * y / t) =
      2 * t / r * (√(2 * π * t))⁻¹ * sinh (r * y / t) := by
    rw [show ((3 : ℝ≥0) / 2 - 1 : ℝ) = 1 / 2 by norm_num, besselI_one_half, ← sqrt_eq_rpow,
      ← mul_assoc, hsqrt]
  refine congrArg ENNReal.ofReal ?_
  calc
    _ = y / t * exp (-(r ^ 2 + y ^ 2) / (2 * t)) * ((y / r) ^ ((3 : ℝ≥0) / 2 - 1 : ℝ) *
        besselI ((3 : ℝ≥0) / 2 - 1) (r * y / t)) := by ring
    _ = _ := by
      rw [hI, hdiff]
      field_simp

variable {k t r} in
/-- In positive dimension the origin has probability zero for the Bessel transition kernels, except
at time zero for the starting point zero. So these kernels restrict to `(0, ∞)`. -/
theorem besselTransitionKernel_singleton_zero (hk : k ≠ 0) (h : t ≠ 0 ∨ r ≠ 0) :
    besselTransitionKernel k t r {0} = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [Kernel.id_apply] using h
  have h0 := ae_pos_noncentralChiMeasure (k := k) (by exact_mod_cast pos_iff_ne_zero.2 hk)
    (r / NNReal.sqrt t) √t
  rw [← map_coe_besselTransitionKernel k r ht, ae_map_iff (by fun_prop) measurableSet_Ioi] at h0
  simpa [ae_iff, pos_iff_ne_zero] using h0

/-- **The Chapman–Kolmogorov identity.** Moving for a time `t` and then for a time `s` by the Bessel
transition kernels of dimension `k` is the same as moving for the time `t + s`. -/
theorem besselTransitionKernel_comp (s : ℝ≥0) :
    besselTransitionKernel k s ∘ₖ besselTransitionKernel k t =
      besselTransitionKernel k (t + s) := by
  ext1 r
  refine Measure.ext_of_forall_integral_exp_neg_natCast_mul_sq_eq fun n ↦ ?_
  generalize hln : (n : ℝ) = l
  have hl : 0 ≤ l := hln ▸ n.cast_nonneg
  simp only [neg_mul]
  have h1 : 0 < 1 + 2 * l * s := by positivity
  have h2 : 0 < 1 + 2 * l * (t + s) := by positivity
  have h3 : 1 + 2 * (l / (1 + 2 * l * s)) * t = (1 + 2 * l * (t + s)) / (1 + 2 * l * s) := by
    field_simp
    ring
  have hi : Integrable (fun y : ℝ≥0 ↦ exp (-(l * (y : ℝ) ^ 2)))
      ((besselTransitionKernel k s ∘ₖ besselTransitionKernel k t) r) :=
    .of_bound (by fun_prop) 1 (.of_forall fun y ↦ by
      rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
      positivity)
  rw [Kernel.integral_comp hi]
  simp only [integral_exp_neg_mul_sq_besselTransitionKernel _ _ _ h1, integral_const_mul]
  have h4 := integral_exp_neg_mul_sq_besselTransitionKernel k t r (l := l / (1 + 2 * l * s))
    (by positivity)
  simp only [div_mul_eq_mul_div] at h4 h3
  rw [h4, h3, div_rpow h2.le h1.le,
    integral_exp_neg_mul_sq_besselTransitionKernel _ _ _ (by positivity), NNReal.coe_add]
  have := (rpow_pos_of_pos h1 (-(k / 2 : ℝ))).ne'
  field_simp

/-- **Brownian scaling.** Multiplying the Bessel process of dimension `k` started at `r` by `c`
gives at time `t` the law at time `c ^ 2 * t` of the process started at `c * r`. -/
theorem map_mul_besselTransitionKernel (c : ℝ≥0) :
    (besselTransitionKernel k t r).map (c * ·) = besselTransitionKernel k (c ^ 2 * t) (c * r) := by
  refine Measure.ext_of_forall_integral_exp_neg_natCast_mul_sq_eq fun n ↦ ?_
  have h := integral_exp_neg_mul_sq_besselTransitionKernel k t r (l := n * c ^ 2) (by positivity)
  simp only [neg_mul]
  rw [integral_exp_neg_mul_sq_besselTransitionKernel _ _ _ (by positivity),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [NNReal.coe_mul, NNReal.coe_pow, mul_pow, ← mul_assoc] at h ⊢
  exact h

/-- **Weak continuity.** The laws `besselTransitionKernel k t r` depend continuously, for weak
convergence of probability measures, on the dimension `k`, the time `t` and the starting point `r`
together. In particular they converge to the point mass at `r` as `t → 0`. -/
theorem continuous_besselTransitionKernel : Continuous fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦
    (besselTransitionKernel p.1 p.2.1 p.2.2).toProbabilityMeasure := by
  -- the laws of the squares converge, since their Laplace transforms do
  let S (p : ℝ≥0 × ℝ≥0 × ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
    (besselTransitionKernel p.1 p.2.1 p.2.2).toProbabilityMeasure.map (· ^ 2)
  have hS : Continuous S := by
    refine continuous_iff_seqContinuous.2 fun p a hp ↦ ?_
    refine (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).2
      (FiniteMeasure.tendsto_iff_tendsto_laplaceTransform.2 fun l hl ↦ ?_)
    have hL (p : ℝ≥0 × ℝ≥0 × ℝ≥0) : laplaceTransform (S p).toFiniteMeasure l =
        (1 + 2 * l * p.2.1) ^ (-(p.1 / 2) : ℝ) *
          exp (-(l * p.2.2 ^ 2 / (1 + 2 * l * p.2.1))) := by
      rw [← integral_exp_neg_mul_sq_besselTransitionKernel p.1 p.2.1 p.2.2 (l := l) (by positivity),
        laplaceTransform_apply]
      simp only [S, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp
    simp only [Function.comp_apply, hL]
    have hpos (p : ℝ≥0 × ℝ≥0 × ℝ≥0) : 1 + 2 * l * (p.2.1 : ℝ) ≠ 0 := by positivity
    have hc : Continuous fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ (1 + 2 * l * (p.2.1 : ℝ)) ^ (-(p.1 / 2) : ℝ) *
        exp (-(l * (p.2.2 : ℝ) ^ 2 / (1 + 2 * l * (p.2.1 : ℝ)))) :=
      (Continuous.rpow (by fun_prop) (by fun_prop) fun p ↦ .inl (hpos p)).mul
        (Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop) hpos).neg)
    exact (hc.tendsto a).comp hp
  refine ((ProbabilityMeasure.continuous_map NNReal.continuous_sqrt).comp hS).congr fun p ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [S, Function.comp_apply, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

end TauCeti.Probability
