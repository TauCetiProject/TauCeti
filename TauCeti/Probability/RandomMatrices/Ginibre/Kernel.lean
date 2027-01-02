/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Count.Basic
public import TauCeti.Probability.Determinantal.Kernel.Matrix
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.Complex.Isometry
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.ExpPartialSum
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.OfReal
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Determinantal.PolynomialEnsemble
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Topology.Instances.Matrix

/-!
# The kernel of the complex Ginibre ensemble

The eigenvalues of an `n × n` complex Ginibre matrix have the density
`(π ^ n ∏_{k=1}^{n} k!)⁻¹ e^{-∑ⱼ |zⱼ|²} ∏_{i<j} |zⱼ - zᵢ|²` on `ℂ ^ n` with respect to planar
Lebesgue measure (Ginibre 1965; Hough–Krishnapur–Peres–Virág, §6.3). The **Ginibre functions**
`φₖ(z) = (π k!) ^ (-1 / 2) z ^ k e^{-|z|² / 2}`, `k < n`, are orthonormal in `L²(ℂ)`, and their
evaluation matrix is a Vandermonde matrix in the points `zⱼ`, rescaled by the weights
`e^{-|zⱼ|² / 2}` and the normalizations `(π k!) ^ (-1 / 2)`. So the density above is the
determinantal density of the family `φₖ`, and the ensemble is the finite determinantal ensemble
with the **complex Ginibre kernel**
`K(z, w) = ∑_{k<n} φₖ(z) conj (φₖ(w)) = π⁻¹ e^{-(|z|² + |w|²) / 2} ∑_{k<n} (z conj w) ^ k / k!`
relative to Lebesgue measure on `ℂ`.

This file develops the kernel: it is Hermitian and invariant under rotations, its diagonal is
`π⁻¹ e^{-|z|²} ∑_{k<n} |z| ^ (2k) / k!`, bounded by the density `π⁻¹` of the infinite Ginibre
process, it reproduces itself and fixes each `φₖ`, `k < n`, and its diagonal integrates to `n`.
As `n → ∞` it converges to the infinite Ginibre kernel `π⁻¹ e^{-(|z|² + |w|²) / 2 + z conj w}`, and
the pair correlation function converges to `1 - e^{-|z - w|²}`, while on the scale `√n` its diagonal
converges, off the unit circle, to the density `π⁻¹ 1_{|z| < 1}` of the circular law. Its full-size
determinants are the weighted squared Vandermonde products, which gives the eigenvalue density above
and the normalization `∫_{ℂ ^ n} e^{-∑ⱼ |zⱼ|²} ∏_{i<j} |zⱼ - zᵢ|² dz = π ^ n ∏_{k=1}^{n} k!`.

On a window `B` that is invariant under rotations up to null sets, the functions `φₖ` stay
orthogonal. So if `B` is also null-measurable, the number of points in `B` has the generating
function `∏_{k<n} (1 + (z - 1) ∫_B |φₖ|²)` of a sum of independent Bernoulli variables, and the gap
probability is `∏_{k<n} (1 - ∫_B |φₖ|²)`. On the centered disc of radius
`r` the mass `∫_{|z| ≤ r} |φₖ|²` is `1 - e^{-r²} ∑_{j ≤ k} r ^ (2j) / j!`, the probability that a
Gamma variable of shape `k + 1` and rate `1` is at most `r²`. So the number of points in the
disc has the generating function of `#{k < n : Γ_{k+1} ≤ r²}` for independent Gamma variables
`Γ_{k+1}` (Kostlan 1992), and the hole probability is `∏_{k<n} e^{-r²} ∑_{j ≤ k} r ^ (2j) / j!`.

That this ensemble is the law of the eigenvalues of a Ginibre matrix, numbered in uniformly random
order, is proved in `TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues`.

## Main definitions

* `TauCeti.Probability.ginibreFunction k`: the function
  `z ↦ (π k!) ^ (-1 / 2) z ^ k e^{-|z|² / 2}`.
* `TauCeti.Probability.ginibreKernel n`: the complex Ginibre kernel
  `∑_{k<n} φₖ(z) conj (φₖ(w))`.

## Main results

* `TauCeti.Probability.integral_ginibreFunction_mul_conj`: the functions `φₖ` are orthonormal
  for Lebesgue measure on `ℂ`.
* `TauCeti.Probability.ginibreKernel_eq_sum`, `TauCeti.Probability.ginibreKernel_self`: the
  explicit kernel and its diagonal.
* `TauCeti.Probability.ginibreKernel_mul_left`: rotation invariance.
* `TauCeti.Probability.re_ginibreKernel_self_le`: the one-point density is at most `π⁻¹`.
* `TauCeti.Probability.tendsto_ginibreKernel` and
  `TauCeti.Probability.tendsto_pairCorrelation_ginibreKernel`: the infinite Ginibre kernel and
  its pair correlation function `1 - e^{-|z - w|²}`.
* `TauCeti.Probability.tendsto_re_ginibreKernel_sqrt_mul_self`: the rescaled one-point density
  `K(√n z, √n z)` converges to the density of the circular law at every `z` off the unit circle.
* `TauCeti.Probability.integral_ginibreKernel_mul_ginibreKernel` and
  `TauCeti.Probability.integral_ginibreKernel_self`: the reproducing identity and
  `∫ K(z, z) dz = n`.
* `TauCeti.Probability.det_ginibreKernel` and
  `TauCeti.Probability.determinantalDensity_ginibreFunction`: the kernel determinants and the
  eigenvalue density.
* `TauCeti.Probability.determinantalEnsemble_ginibreFunction` and
  `TauCeti.Probability.determinantalEnsemble_ginibreFunction_eq_withDensity_pi`: the density of the
  determinantal ensemble with respect to Lebesgue measure and with respect to independent standard
  complex Gaussian variables.
* `TauCeti.Probability.integral_exp_neg_sum_norm_sq_mul_prod_norm_sub_sq`: the normalization
  `π ^ n ∏_{k=1}^{n} k!`.
* `TauCeti.Probability.integral_pow_particleCount_determinantalEnsemble_ginibreFunction` and
  `TauCeti.Probability.measureReal_determinantalEnsemble_ginibreFunction_particleCount_eq_zero`:
  the count generating function and the gap probability of a null-measurable window that is
  rotation invariant up to null sets.
* `TauCeti.Probability.setIntegral_closedBall_norm_ginibreFunction_sq_eq_cdf_gammaMeasure`,
  `TauCeti.Probability.integral_pow_particleCount_closedBall_determinantalEnsemble_ginibreFunction`
  and
  `measureReal_determinantalEnsemble_ginibreFunction_particleCount_closedBall_eq_zero`:
  Kostlan's Gamma law for the counts in a centered disc, and the hole probability.

## Implementation notes

The kernel is the finite-rank kernel `finiteRankKernel` of the Ginibre functions, so the
reproducing identities and the determinantal formulas specialize the general finite determinantal
ensemble API. The construction and the reproducing identities follow the CUE kernel module
`TauCeti.Probability.RandomMatrices.CircularUnitary.Kernel`. The Ginibre functions are
polynomials times a Gaussian weight, so the Vandermonde determinant specializes
`Matrix.det_eval_mul_eq_prod_coeff_mul_prod_mul_det_vandermonde`, and the eigenvalue density
specializes the polynomial-ensemble lemma `TauCeti.determinantalDensity_of_eq_eval_mul_div`, as
in the LUE and JUE kernel modules. Orthonormality and the disc masses integrate in polar
coordinates, through `TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow` with the Euler integral
`TauCeti.integral_pow_mul_exp_neg_mul_Ioi`, and through
`TauCeti.setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow`.

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys.
  6 (1965), 440–449.
* E. Kostlan, *On the spectra of Gaussian matrices*, Linear Algebra Appl. 162–164 (1992),
  385–388.
* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS (2009), §4.7 (radially symmetric determinantal processes)
  and §6.3 (the Ginibre eigenvalue density).
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Lemma 3.2.2 (the same determinantal argument for the Gaussian unitary
  ensemble).
-/
public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Complex Finset Filter Topology
open scoped Nat ComplexConjugate ComplexOrder

namespace TauCeti.Probability

variable {n : ℕ}

/-! ### The Ginibre functions -/

/-- The `k`th **Ginibre function** `z ↦ (π k!) ^ (-1 / 2) z ^ k e^{-|z|² / 2}`. For `k < n` these
are the orthonormal functions of the complex Ginibre ensemble of size `n`, for Lebesgue measure on
`ℂ`. -/
def ginibreFunction (k : ℕ) (z : ℂ) : ℂ :=
  ((√(Real.pi * k !))⁻¹ : ℝ) * (z ^ k * (Real.exp (-‖z‖ ^ 2 / 2) : ℝ))

/-- Defining formula for `TauCeti.Probability.ginibreFunction`. -/
theorem ginibreFunction_def (k : ℕ) (z : ℂ) :
    ginibreFunction k z =
      ((√(Real.pi * k !))⁻¹ : ℝ) * (z ^ k * (Real.exp (-‖z‖ ^ 2 / 2) : ℝ)) := (rfl)

@[fun_prop]
theorem continuous_ginibreFunction (k : ℕ) : Continuous (ginibreFunction k) := by
  unfold ginibreFunction
  fun_prop

/-- The modulus of the Ginibre function `φₖ` is `(π k!) ^ (-1 / 2) |z| ^ k e^{-|z|² / 2}`. -/
@[simp]
theorem norm_ginibreFunction (k : ℕ) (z : ℂ) :
    ‖ginibreFunction k z‖ = (√(Real.pi * k !))⁻¹ * (‖z‖ ^ k * Real.exp (-‖z‖ ^ 2 / 2)) := by
  rw [ginibreFunction_def, norm_mul, norm_mul, norm_pow, norm_real, norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Rotating the argument by a unit complex number `u` multiplies `φₖ` by `u ^ k`. -/
theorem ginibreFunction_mul_left {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) (z : ℂ) :
    ginibreFunction k (u * z) = u ^ k * ginibreFunction k z := by
  simp only [ginibreFunction_def, norm_mul, hu, one_mul, mul_pow]
  ring

/-- The product `φⱼ(z) conj (φₖ(w))` is
`(π j!) ^ (-1 / 2) (π k!) ^ (-1 / 2) e^{-(|z|² + |w|²) / 2} z ^ j conj w ^ k`. -/
theorem ginibreFunction_mul_conj (j k : ℕ) (z w : ℂ) :
    ginibreFunction j z * conj (ginibreFunction k w) =
      (((√(Real.pi * j !))⁻¹ * (√(Real.pi * k !))⁻¹ *
        Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) * (z ^ j * conj w ^ k) := by
  simp only [ginibreFunction_def, map_mul, map_pow, conj_ofReal]
  rw [neg_add, add_div, Real.exp_add]
  push_cast
  ring

/-- On the diagonal, `φⱼ(z) conj (φₖ(z))` is `(π j!) ^ (-1 / 2) (π k!) ^ (-1 / 2)` times the
Gaussian-weighted monomial `e^{-|z|²} z ^ j conj z ^ k`. -/
private theorem ginibreFunction_mul_conj_self (j k : ℕ) (z : ℂ) :
    ginibreFunction j z * conj (ginibreFunction k z) =
      (((√(Real.pi * j !))⁻¹ * (√(Real.pi * k !))⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-‖z‖ ^ 2) : ℂ) * z ^ j * conj z ^ k) := by
  rw [ginibreFunction_mul_conj, neg_add, add_self_div_two]
  push_cast
  ring

/-- The squared normalization of the Ginibre function `φₖ` is `(π k!)⁻¹`. -/
private theorem inv_sqrt_pi_mul_factorial_mul_self (k : ℕ) :
    (√(Real.pi * k !))⁻¹ * (√(Real.pi * k !))⁻¹ = (Real.pi * k !)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- Each Ginibre function is square integrable on `ℂ`. -/
theorem memLp_two_ginibreFunction (k : ℕ) : MemLp (ginibreFunction k) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_ginibreFunction k).aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_norm_sq_mul_pow_mul_conj_pow k k).norm.const_mul
    ((√(Real.pi * k !))⁻¹ ^ 2)).congr (.of_forall fun z ↦ ?_)
  have he : Real.exp (-‖z‖ ^ 2 / 2) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [sq, Real.exp_half_mul_exp_half]
  simp only [norm_ginibreFunction, norm_mul, norm_pow, RCLike.norm_conj, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← he]
  ring

/-- The **Ginibre functions are orthonormal** in `L²(ℂ)`:
`∫ φⱼ(z) conj (φₖ(z)) dz = δⱼₖ`. -/
theorem integral_ginibreFunction_mul_conj (j k : ℕ) :
    ∫ z, ginibreFunction j z * conj (ginibreFunction k z) = if j = k then 1 else 0 := by
  simp_rw [ginibreFunction_mul_conj_self, integral_const_mul]
  rw [integral_fun_sq_norm_mul_pow_mul_conj_pow (fun t ↦ (Real.exp (-t) : ℂ)) j k]
  split_ifs with hjk
  · subst hjk
    have h := integral_pow_mul_exp_neg_mul_Ioi j one_pos
    simp only [one_mul, one_pow, div_one] at h
    rw [Measure.integral_ofReal_exp_neg_mul_pow, h, inv_sqrt_pi_mul_factorial_mul_self]
    exact_mod_cast inv_mul_cancel₀ (by positivity : Real.pi * j ! ≠ 0)
  · rw [mul_zero]

/-- The orthonormality of the first `n` Ginibre functions, with indices in `Fin n` and in the form
the determinantal ensembles take as hypothesis. -/
theorem integral_ginibreFunction_mul_star (i j : Fin n) :
    ∫ z, ginibreFunction i z * star (ginibreFunction j z) = if i = j then 1 else 0 := by
  simpa only [starRingEnd_apply, Fin.val_inj] using integral_ginibreFunction_mul_conj i j

/-! ### The complex Ginibre kernel -/

/-- The **complex Ginibre kernel** of size `n`, `K(z, w) = ∑_{k<n} φₖ(z) conj (φₖ(w))` for the
Ginibre functions `φₖ = TauCeti.Probability.ginibreFunction k`; explicitly
`K(z, w) = π⁻¹ e^{-(|z|² + |w|²) / 2} ∑_{k<n} (z conj w) ^ k / k!`
(`TauCeti.Probability.ginibreKernel_eq_sum`). For Lebesgue measure on `ℂ` it reproduces itself
(`TauCeti.Probability.integral_ginibreKernel_mul_ginibreKernel`) and fixes each `φₖ`, `k < n`
(`TauCeti.Probability.integral_ginibreKernel_mul_ginibreFunction`). It is the correlation kernel of
the eigenvalues of an `n × n` complex Ginibre matrix (Ginibre 1965), proved in
`TauCeti.Probability.RandomMatrices.Ginibre.PointProcess`. -/
def ginibreKernel (n : ℕ) (z w : ℂ) : ℂ :=
  finiteRankKernel (fun k : Fin n ↦ ginibreFunction k) z w

/-- Defining formula for `TauCeti.Probability.ginibreKernel`. -/
theorem ginibreKernel_def (n : ℕ) (z w : ℂ) :
    ginibreKernel n z w = finiteRankKernel (fun k : Fin n ↦ ginibreFunction k) z w :=
  (rfl)

/-- The complex Ginibre kernel is `π⁻¹ e^{-(|z|² + |w|²) / 2} ∑_{k<n} (z conj w) ^ k / k!`. -/
theorem ginibreKernel_eq_sum (n : ℕ) (z w : ℂ) :
    ginibreKernel n z w =
      ((Real.pi⁻¹ * Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) *
        ∑ k ∈ range n, (z * conj w) ^ k / k ! := by
  rw [ginibreKernel_def, finiteRankKernel_def, mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ ((Real.pi⁻¹ * Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) *
      ((z * conj w) ^ k / k !)) n]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, ginibreFunction_mul_conj, inv_sqrt_pi_mul_factorial_mul_self, mul_pow]
  push_cast
  ring

/-- The complex Ginibre kernel of size one is the Gaussian product kernel
`π⁻¹ e^{-(|z|² + |w|²) / 2}`. -/
theorem ginibreKernel_one (z w : ℂ) :
    ginibreKernel 1 z w = ((Real.pi⁻¹ * Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) := by
  simp [ginibreKernel_eq_sum]

/-- The diagonal of the complex Ginibre kernel is the truncated exponential profile
`π⁻¹ e^{-|z|²} ∑_{k<n} |z| ^ (2k) / k!`. -/
@[simp]
theorem ginibreKernel_self (n : ℕ) (z : ℂ) :
    ginibreKernel n z z =
      ((Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * ∑ k ∈ range n, (‖z‖ ^ 2) ^ k / k ! : ℝ) : ℂ) := by
  rw [ginibreKernel_eq_sum, mul_conj', neg_add, add_self_div_two]
  push_cast
  ring

/-- The complex Ginibre kernel is Hermitian: `conj (K(z, w)) = K(w, z)`. -/
@[simp]
theorem conj_ginibreKernel (n : ℕ) (z w : ℂ) :
    conj (ginibreKernel n z w) = ginibreKernel n w z := by
  rw [ginibreKernel_def, ginibreKernel_def, starRingEnd_apply]
  exact star_finiteRankKernel (fun k : Fin n ↦ ginibreFunction k) z w

/-- Every finite evaluation matrix of the complex Ginibre kernel is positive semidefinite. -/
theorem posSemidef_ginibreKernel {ι : Type*} (n : ℕ) (z : ι → ℂ) :
    (Matrix.of fun i j ↦ ginibreKernel n (z i) (z j)).PosSemidef := by
  simpa [ginibreKernel_def] using
    posSemidef_finiteRankKernel (fun k : Fin n ↦ ginibreFunction k) z

/-- The complex Ginibre kernel is invariant under rotations: `K(u z, u w) = K(z, w)` for every
unit complex number `u`. -/
theorem ginibreKernel_mul_left {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) (z w : ℂ) :
    ginibreKernel n (u * z) (u * w) = ginibreKernel n z w := by
  simp only [ginibreKernel_def, finiteRankKernel_def, ginibreFunction_mul_left hu, star_mul,
    star_pow]
  refine sum_congr rfl fun k _ ↦ ?_
  have h : u ^ (k : ℕ) * star u ^ (k : ℕ) = 1 := by
    rw [← mul_pow, RCLike.star_def, mul_conj', hu]
    simp
  linear_combination (ginibreFunction k z * star (ginibreFunction k w)) * h

/-- The one-point density of the complex Ginibre kernel is at most `π⁻¹`, the density of the
infinite Ginibre process: `K(z, z) ≤ π⁻¹`, since a truncated exponential series of a nonnegative
number is at most its exponential. -/
theorem re_ginibreKernel_self_le (n : ℕ) (z : ℂ) : (ginibreKernel n z z).re ≤ Real.pi⁻¹ := by
  rw [ginibreKernel_self, ofReal_re]
  calc Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * ∑ k ∈ range n, (‖z‖ ^ 2) ^ k / k !
      ≤ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (sq_nonneg _) n
    _ = Real.pi⁻¹ := by rw [Real.exp_neg, inv_mul_cancel_right₀ (Real.exp_ne_zero _)]

/-! ### The infinite Ginibre kernel -/

/-- **The infinite Ginibre kernel**: as `n → ∞`, the complex Ginibre kernel converges pointwise to
`π⁻¹ e^{-(|z|² + |w|²) / 2} e^{z conj w}`. -/
theorem tendsto_ginibreKernel (z w : ℂ) :
    Tendsto (fun n ↦ ginibreKernel n z w) atTop
      (𝓝 (((Real.pi⁻¹ * Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) * exp (z * conj w))) := by
  simp_rw [ginibreKernel_eq_sum]
  refine Tendsto.const_mul _ ?_
  have h := NormedSpace.expSeries_div_hasSum_exp (z * conj w)
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h.tendsto_sum_nat

/-- As `n → ∞` the one-point density of the complex Ginibre kernel converges to the constant
`π⁻¹` of the infinite Ginibre process. -/
theorem tendsto_re_ginibreKernel_self (z : ℂ) :
    Tendsto (fun n ↦ (ginibreKernel n z z).re) atTop (𝓝 Real.pi⁻¹) := by
  -- The diagonal is `π⁻¹ e^{-|z|²}` times the partial sums of the exponential series of `|z|²`.
  have h := (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2)).tendsto_sum_nat.const_mul
    (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))
  rw [← Real.exp_eq_exp_ℝ, Real.exp_neg, inv_mul_cancel_right₀ (Real.exp_ne_zero _)] at h
  simpa only [ginibreKernel_self, ofReal_re, Real.exp_neg] using h

/-- **The circular law scaling of the one-point density**: as `n → ∞`, the density
`K(√n z, √n z)` of the complex Ginibre kernel of size `n` converges to the density
`π⁻¹ 1_{|z| < 1}` of the circular law, at every `z` off the unit circle. -/
theorem tendsto_re_ginibreKernel_sqrt_mul_self {z : ℂ} (hz : ‖z‖ ≠ 1) :
    Tendsto (fun n : ℕ ↦ (ginibreKernel n (√n * z) (√n * z)).re) atTop
      (𝓝 ((Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ Real.pi⁻¹) z)) := by
  have hx : ‖z‖ ^ 2 ≠ 1 := fun h ↦
    hz ((pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h)
  have hx0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  -- The normalized partial sum with `n` terms differs from the one with `n + 1` terms by a
  -- vanishing term.
  have hK (n : ℕ) : (ginibreKernel n (√n * z) (√n * z)).re = Real.pi⁻¹ *
      (Real.exp (-(n * ‖z‖ ^ 2)) * (∑ k ∈ range (n + 1), (n * ‖z‖ ^ 2) ^ k / k !) -
        Real.exp (-(n * ‖z‖ ^ 2)) * ((n * ‖z‖ ^ 2) ^ n / n !)) := by
    rw [ginibreKernel_self, ofReal_re, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt n.cast_nonneg, sum_range_succ]
    ring
  have hlast := tendsto_exp_neg_mul_pow_div_factorial hx0
  simp_rw [hK]
  by_cases h : z ∈ Metric.ball (0 : ℂ) 1
  · have h1 : ‖z‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg z)).2 (mem_ball_zero_iff.1 h)
    simpa [Set.indicator_of_mem h] using
      ((tendsto_exp_neg_mul_sum_pow_div_factorial_of_lt_one hx0 h1).sub hlast).const_mul Real.pi⁻¹
  · have h1 : 1 < ‖z‖ ^ 2 := lt_of_le_of_ne
      (one_le_pow₀ (by simpa using h)) hx.symm
    simpa [Set.indicator_of_notMem h] using
      ((tendsto_exp_neg_mul_sum_pow_div_factorial_of_one_lt h1).sub hlast).const_mul Real.pi⁻¹

/-- The squared modulus of the infinite Ginibre kernel is `π⁻² e^{-|z - w|²}`. -/
private theorem norm_sq_infiniteGinibreKernel (z w : ℂ) :
    ‖((Real.pi⁻¹ * Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) * exp (z * conj w)‖ ^ 2 =
      Real.pi⁻¹ * Real.pi⁻¹ * Real.exp (-‖z - w‖ ^ 2) := by
  have hzw : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * conj w).re := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub]
  rw [hzw, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The pair correlation function of the infinite Ginibre process**: as `n → ∞`, the pair
correlation function `1 - |K(z, w)|² / (K(z, z) K(w, w))` of the complex Ginibre kernel converges
to `1 - e^{-|z - w|²}`. -/
theorem tendsto_pairCorrelation_ginibreKernel (z w : ℂ) :
    Tendsto (fun n ↦ pairCorrelation (ginibreKernel n) z w) atTop
      (𝓝 (1 - Real.exp (-‖z - w‖ ^ 2))) := by
  have hπ : Real.pi⁻¹ * Real.pi⁻¹ ≠ 0 := by positivity
  have h := (((tendsto_ginibreKernel z w).norm.pow 2).div
    ((tendsto_re_ginibreKernel_self z).mul (tendsto_re_ginibreKernel_self w)) hπ).const_sub 1
  rw [norm_sq_infiniteGinibreKernel, mul_div_cancel_left₀ _ hπ] at h
  simpa only [pairCorrelation_def, RCLike.re_to_complex, Pi.div_apply] using h

/-! ### Reproducing identities -/

/-- **The reproducing identity** of the complex Ginibre kernel:
`∫ K(z, ξ) K(ξ, w) dξ = K(z, w)`. -/
theorem integral_ginibreKernel_mul_ginibreKernel (n : ℕ) (z w : ℂ) :
    ∫ ξ, ginibreKernel n z ξ * ginibreKernel n ξ w = ginibreKernel n z w := by
  simp_rw [ginibreKernel_def]
  exact integral_finiteRankKernel_mul_finiteRankKernel
    (fun k : Fin n ↦ memLp_two_ginibreFunction k) integral_ginibreFunction_mul_star z w

/-- The complex Ginibre kernel fixes the Ginibre functions it is built from:
`∫ K(z, w) φₖ(w) dw = φₖ(z)` for `k < n`. -/
theorem integral_ginibreKernel_mul_ginibreFunction {k : ℕ} (hk : k < n) (z : ℂ) :
    ∫ w, ginibreKernel n z w * ginibreFunction k w = ginibreFunction k z := by
  simp_rw [ginibreKernel_def]
  exact integral_finiteRankKernel_mul_generator
    (fun k : Fin n ↦ memLp_two_ginibreFunction k) integral_ginibreFunction_mul_star z ⟨k, hk⟩

/-- The diagonal of the complex Ginibre kernel integrates to the number of particles:
`∫ K(z, z) dz = n`. -/
theorem integral_ginibreKernel_self (n : ℕ) : ∫ z, ginibreKernel n z z = n := by
  simp_rw [ginibreKernel_def]
  simpa using integral_finiteRankKernel_self (ι := Fin n)
    fun i ↦ by simpa using integral_ginibreFunction_mul_star i i

/-! ### Determinants and the eigenvalue density -/

/-- The evaluation matrix of the Ginibre functions is a Vandermonde matrix in the points `zⱼ`,
with rows scaled by `(π k!) ^ (-1 / 2)` and columns by `e^{-|zⱼ|² / 2}`, so its determinant is
`∏ₖ (π k!) ^ (-1 / 2) ∏ⱼ e^{-|zⱼ|² / 2} ∏_{i<j} (zⱼ - zᵢ)`. -/
theorem det_ginibreFunction (z : Fin n → ℂ) :
    det (Matrix.of fun k j : Fin n ↦ ginibreFunction k (z j)) =
      (((∏ k : Fin n, (√(Real.pi * (k : ℕ) !))⁻¹) * ∏ j, Real.exp (-‖z j‖ ^ 2 / 2) : ℝ) : ℂ) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (z j - z i) := by
  -- `φₖ` is the polynomial `(π k!) ^ (-1 / 2) X ^ k` times the weight `e^{-|z|² / 2}`.
  have h := det_eval_mul_eq_prod_coeff_mul_prod_mul_det_vandermonde
    (fun k : Fin n ↦ Polynomial.C (((√(Real.pi * (k : ℕ) !))⁻¹ : ℝ) : ℂ) * Polynomial.X ^ (k : ℕ))
    (fun k ↦ (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
    (fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ)) z
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_self, mul_one, mul_assoc, det_vandermonde] at h
  simp only [ginibreFunction_def, h]
  push_cast
  ring

/-- **The complex Ginibre eigenvalue density is determinantal**: the determinantal density of the
Ginibre functions `φₖ`, `k < n`, is
`(π ^ n ∏_{k=1}^{n} k!)⁻¹ e^{-∑ⱼ |zⱼ|²} ∏_{i<j} |zⱼ - zᵢ|²`, written with the product over
`k ≤ n`, whose factor `0! = 1` does not change it. This is the density on `ℂ ^ n` of the
eigenvalues of an `n × n` complex Ginibre matrix in uniformly random order (Ginibre 1965; Hough et
al., §6.3), proved in `TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues`. -/
theorem determinantalDensity_ginibreFunction (z : Fin n → ℂ) :
    determinantalDensity (fun k : Fin n ↦ ginibreFunction k) z =
      (Real.pi ^ n * ∏ k ∈ range (n + 1), (k ! : ℝ))⁻¹ * Real.exp (-∑ j, ‖z j‖ ^ 2) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z j - z i‖ ^ 2 := by
  -- `φₖ` is the monomial `X ^ k` times the weight `e^{-|z|² / 2}`, divided by `√(π k!)`.
  have hf (k : Fin n) (w : ℂ) : ginibreFunction k w = (Polynomial.X ^ (k : ℕ)).eval w *
      ((Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ) / ((√(Real.pi * (k : ℕ) !) : ℝ) : ℂ) := by
    rw [ginibreFunction_def, Polynomial.eval_X_pow, ofReal_inv]
    ring
  have hg (w : ℂ) : ‖((Real.exp (-‖w‖ ^ 2 / 2) : ℝ) : ℂ)‖ ^ 2 = Real.exp (-‖w‖ ^ 2) := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, Real.exp_half_mul_exp_half]
  have ha (k : Fin n) : ‖((√(Real.pi * (k : ℕ) !) : ℝ) : ℂ)‖ ^ 2 /
      ‖(Polynomial.X ^ (k : ℕ) : Polynomial ℂ).coeff k‖ ^ 2 = Real.pi * (k : ℕ) ! := by
    rw [Polynomial.coeff_X_pow_self, norm_one, one_pow, div_one, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  rw [determinantalDensity_of_eq_eval_mul_div (fun k ↦ Polynomial.natDegree_X_pow_le _) hf,
    det_vandermonde]
  simp only [hg, ha, norm_prod, ← prod_pow, prod_mul_distrib, Fin.prod_const,
    Fin.prod_univ_eq_prod_range (fun k ↦ (k ! : ℝ)) n, ← Real.exp_sum, ← sum_neg_distrib,
    prod_range_succ]
  rw [div_eq_mul_inv]
  ring

/-- The full-size complex Ginibre kernel determinant is the weighted squared Vandermonde product:
`det [K(zᵢ, zⱼ)] = (π ^ n ∏_{k<n} k!)⁻¹ e^{-∑ⱼ |zⱼ|²} ∏_{i<j} |zⱼ - zᵢ|²`. -/
theorem det_ginibreKernel (z : Fin n → ℂ) :
    det (Matrix.of fun i j ↦ ginibreKernel n (z i) (z j)) =
      (((Real.pi ^ n * ∏ k ∈ range n, (k ! : ℝ))⁻¹ * Real.exp (-∑ j, ‖z j‖ ^ 2) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z j - z i‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [ginibreKernel_def]
  -- `det_finiteRankKernel_eq_factorial_mul_determinantalDensity` casts through `RCLike.ofReal`,
  -- which is `Complex.ofReal` on `ℂ`.
  rw [det_finiteRankKernel_eq_factorial_mul_determinantalDensity, RCLike.ofReal_eq_complex_ofReal,
    determinantalDensity_ginibreFunction, Fintype.card_fin, prod_range_succ]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

/-- **The normalization of the complex Ginibre eigenvalue density**:
`∫_{ℂ ^ n} e^{-∑ⱼ |zⱼ|²} ∏_{i<j} |zⱼ - zᵢ|² dz = π ^ n ∏_{k=1}^{n} k!`, written with the product
over `k ≤ n`. -/
theorem integral_exp_neg_sum_norm_sq_mul_prod_norm_sub_sq (n : ℕ) :
    ∫ z : Fin n → ℂ, Real.exp (-∑ j, ‖z j‖ ^ 2) * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z j - z i‖ ^ 2 =
      Real.pi ^ n * ∏ k ∈ range (n + 1), (k ! : ℝ) := by
  have h := integral_determinantalDensity (fun k : Fin n ↦ memLp_two_ginibreFunction k)
    integral_ginibreFunction_mul_star
  simp_rw [← volume_pi, determinantalDensity_ginibreFunction, mul_assoc, integral_const_mul] at h
  exact ((inv_mul_eq_one₀ (by positivity)).1 h).symm

/-- The determinantal ensemble of the Ginibre functions is Lebesgue measure on `ℂ ^ n` with density
`(π ^ n ∏_{k=1}^{n} k!)⁻¹ e^{-∑ⱼ |zⱼ|²} ∏_{i<j} |zⱼ - zᵢ|²`, the law of the eigenvalues of a
complex Ginibre matrix in uniformly random order
(`TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues`). It is a probability measure
(`TauCeti.Probability.isProbabilityMeasure_determinantalEnsemble_ginibreFunction`). -/
theorem determinantalEnsemble_ginibreFunction (n : ℕ) :
    determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k) =
      volume.withDensity fun z : Fin n → ℂ ↦
        ENNReal.ofReal ((Real.pi ^ n * ∏ k ∈ range (n + 1), (k ! : ℝ))⁻¹ *
          Real.exp (-∑ j, ‖z j‖ ^ 2) * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖z j - z i‖ ^ 2) := by
  rw [determinantalEnsemble_def, ← volume_pi]
  simp_rw [determinantalDensity_ginibreFunction]

/-- The determinantal ensemble of the Ginibre functions has density
`(∏_{k=1}^{n} k!)⁻¹ |det (vandermonde z)|²` with respect to the law of `n` independent standard
complex Gaussian variables. -/
theorem determinantalEnsemble_ginibreFunction_eq_withDensity_pi (n : ℕ) :
    determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k) =
      (Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar).withDensity fun z ↦
        ENNReal.ofReal ((∏ k ∈ range (n + 1), (k ! : ℝ))⁻¹ * ‖(vandermonde z).det‖ ^ 2) := by
  rw [pi_properComplexGaussianScalar_eq_withDensity,
    ← withDensity_mul _ (by fun_prop) (by fun_prop), determinantalEnsemble_ginibreFunction]
  congr 1
  ext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), det_vandermonde]
  simp only [norm_prod, ← prod_pow, Fintype.card_fin]
  congr 1
  field_simp

/-- The determinantal ensemble of the first `n` Ginibre functions is a probability measure. -/
theorem isProbabilityMeasure_determinantalEnsemble_ginibreFunction (n : ℕ) :
    IsProbabilityMeasure (determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k) :=
  isProbabilityMeasure_determinantalEnsemble (fun k ↦ memLp_two_ginibreFunction k)
    integral_ginibreFunction_mul_star

/-! ### Rotation-invariant windows -/

/-- **The Ginibre functions stay orthogonal on rotation-invariant windows**: if `B` is invariant,
up to a null set, under every rotation `z ↦ u z`, `‖u‖ = 1`, then `∫_B φⱼ(z) conj (φₖ(z)) dz = 0`
for `j ≠ k`. No measurability of `B` is needed. -/
theorem setIntegral_ginibreFunction_mul_conj_of_ne {B : Set ℂ}
    (hB : ∀ u : ℂ, ‖u‖ = 1 → (u * ·) ⁻¹' B =ᵐ[volume] B) {j k : ℕ} (hjk : j ≠ k) :
    ∫ z in B, ginibreFunction j z * conj (ginibreFunction k z) = 0 := by
  -- The rotation by `u = e^{iπ / (j - k)}` multiplies the integrand by `u ^ j conj u ^ k = -1`.
  have hjk' : (j : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
  set u : Circle := Circle.exp (Real.pi / ((j : ℝ) - k))
  have hu : (u : ℂ) ^ j * conj (u : ℂ) ^ k = -1 := by
    have h : (j : ℂ) * (((Real.pi / ((j : ℝ) - k) : ℝ) : ℂ) * I) +
        k * conj (((Real.pi / ((j : ℝ) - k) : ℝ) : ℂ) * I) =
        ((((j : ℝ) - k) * (Real.pi / ((j : ℝ) - k)) : ℝ) : ℂ) * I := by
      simp only [map_mul, conj_ofReal, conj_I]
      push_cast
      ring
    rw [Circle.coe_exp, ← exp_conj, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, h,
      mul_div_cancel₀ _ hjk', exp_pi_mul_I]
  have hn : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hpres := (rotation u).measurePreserving
  have h := hpres.setIntegral_preimage_emb (rotation u).toHomeomorph.measurableEmbedding
    (fun z ↦ ginibreFunction j z * conj (ginibreFunction k z)) B
  have hpre : (rotation u) ⁻¹' B =ᵐ[volume] B := by
    rw [funext (rotation_apply u)]
    exact hB u hn
  have hg (z : ℂ) : ginibreFunction j (rotation u z) * conj (ginibreFunction k (rotation u z)) =
      -(ginibreFunction j z * conj (ginibreFunction k z)) := by
    rw [rotation_apply, ginibreFunction_mul_left hn, ginibreFunction_mul_left hn, map_mul,
      map_pow]
    linear_combination (ginibreFunction j z * conj (ginibreFunction k z)) * hu
  rw [setIntegral_congr_set hpre] at h
  simp_rw [hg, integral_neg] at h
  linear_combination -h / 2

/-- Over a window that is rotation invariant up to null sets, the Gram matrix of the Ginibre
functions is diagonal, with the masses `∫_B |φₖ|²` on the diagonal. -/
private theorem setIntegral_ginibreFunction_mul_star_of_rotation {B : Set ℂ}
    (hB : ∀ u : ℂ, ‖u‖ = 1 → (u * ·) ⁻¹' B =ᵐ[volume] B) :
    (Matrix.of fun i j : Fin n ↦ ∫ z in B, ginibreFunction i z * star (ginibreFunction j z)) =
      diagonal fun k : Fin n ↦ ((∫ z in B, ‖ginibreFunction k z‖ ^ 2 : ℝ) : ℂ) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [of_apply, diagonal_apply_eq, RCLike.star_def, mul_conj']
    rw [← integral_complex_ofReal]
    simp only [ofReal_pow]
  · rw [of_apply, diagonal_apply_ne _ hij]
    simpa only [starRingEnd_apply] using
      setIntegral_ginibreFunction_mul_conj_of_ne hB (Fin.val_injective.ne hij)

/-- **The count generating function of a rotation-invariant window**: if `B` is null-measurable
and invariant under rotations up to null sets, the number `N(B)` of points in `B` of the
determinantal ensemble of the Ginibre functions `φₖ`, `k < n`, has the generating function
`E z ^ N(B) = ∏_{k<n} (1 + (z - 1) pₖ)`, `pₖ = ∫_B |φₖ|²`, the generating function of a sum of
independent Bernoulli variables with parameters `pₖ`. -/
theorem integral_pow_particleCount_determinantalEnsemble_ginibreFunction (n : ℕ) {B : Set ℂ}
    (hBm : NullMeasurableSet B) (hB : ∀ u : ℂ, ‖u‖ = 1 → (u * ·) ⁻¹' B =ᵐ[volume] B) (z : ℂ) :
    ∫ x, z ^ particleCount x B ∂determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k) =
      ∏ k ∈ range n, (1 + (z - 1) * ((∫ w in B, ‖ginibreFunction k w‖ ^ 2 : ℝ) : ℂ)) := by
  rw [integral_pow_particleCount_determinantalEnsemble
    (fun k : Fin n ↦ memLp_two_ginibreFunction k) integral_ginibreFunction_mul_star hBm,
    setIntegral_ginibreFunction_mul_star_of_rotation hB, ← diagonal_smul, ← diagonal_one,
    diagonal_add, det_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Fin.prod_univ_eq_prod_range
    (fun k ↦ 1 + (z - 1) * ((∫ w in B, ‖ginibreFunction k w‖ ^ 2 : ℝ) : ℂ)) n

/-- **Gap probabilities of rotation-invariant windows**: if `B` is null-measurable and invariant
under rotations up to null sets, no point of the determinantal ensemble of the Ginibre functions
`φₖ`, `k < n`, lies in `B` with probability `∏_{k<n} (1 - ∫_B |φₖ|²)`. -/
theorem measureReal_determinantalEnsemble_ginibreFunction_particleCount_eq_zero (n : ℕ)
    {B : Set ℂ} (hBm : NullMeasurableSet B)
    (hB : ∀ u : ℂ, ‖u‖ = 1 → (u * ·) ⁻¹' B =ᵐ[volume] B) :
    (determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k)).real
        {x | particleCount x B = 0} =
      ∏ k ∈ range n, (1 - ∫ w in B, ‖ginibreFunction k w‖ ^ 2) := by
  rw [measureReal_determinantalEnsemble_particleCount_eq_zero
    (fun k : Fin n ↦ memLp_two_ginibreFunction k) integral_ginibreFunction_mul_star hBm,
    setIntegral_ginibreFunction_mul_star_of_rotation hB, ← diagonal_one, diagonal_sub,
    det_diagonal, ← Fin.prod_univ_eq_prod_range
      (fun k ↦ 1 - ∫ w in B, ‖ginibreFunction k w‖ ^ 2) n]
  have h : ∏ k : Fin n, (1 - ((∫ w in B, ‖ginibreFunction k w‖ ^ 2 : ℝ) : ℂ)) =
      ((∏ k : Fin n, (1 - ∫ w in B, ‖ginibreFunction k w‖ ^ 2) : ℝ) : ℂ) := by
    norm_cast
  rw [h, RCLike.re_to_complex, ofReal_re]

/-! ### Centered discs -/

/-- The mass of the Ginibre function `φₖ` on the centered disc of radius `r ≥ 0`, as a truncated
Euler integral: `∫_{|z| ≤ r} |φₖ(z)|² dz = (k!)⁻¹ ∫₀^{r²} t ^ k e^{-t} dt`. Up to a null set the
closed disc is the open disc, on which `TauCeti.setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow`
integrates the Gaussian-weighted monomial `e^{-|z|²} z ^ k conj z ^ k` in polar coordinates. -/
private theorem setIntegral_closedBall_norm_ginibreFunction_sq_eq_integral (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫ z in Metric.closedBall (0 : ℂ) r, ‖ginibreFunction k z‖ ^ 2 =
      (k ! : ℝ)⁻¹ * ∫ t in (0)..r ^ 2, t ^ k * Real.exp (-t) := by
  have hc : (√(Real.pi * k !))⁻¹ * (√(Real.pi * k !))⁻¹ * Real.pi = (k ! : ℝ)⁻¹ := by
    rw [inv_sqrt_pi_mul_factorial_mul_self]
    field_simp
  have hφ (z : ℂ) : ((‖ginibreFunction k z‖ ^ 2 : ℝ) : ℂ) =
      (((√(Real.pi * k !))⁻¹ * (√(Real.pi * k !))⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-‖z‖ ^ 2) : ℂ) * z ^ k * conj z ^ k) := by
    rw [ofReal_pow, ← mul_conj', ginibreFunction_mul_conj_self]
  have hI : ∫ t in Set.Ioo (0 : ℝ) (r ^ 2), (Real.exp (-t) : ℂ) * (t : ℂ) ^ k =
      ((∫ t in (0)..r ^ 2, t ^ k * Real.exp (-t) : ℝ) : ℂ) := by
    rw [Measure.integral_ofReal_exp_neg_mul_pow, intervalIntegral.integral_of_le (sq_nonneg r),
      integral_Ioc_eq_integral_Ioo]
  apply ofReal_injective
  rw [← integral_complex_ofReal, setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 r)]
  simp_rw [hφ]
  rw [integral_const_mul, setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow
    (fun t ↦ (Real.exp (-t) : ℂ)) k k hr]
  simp only [↓reduceIte, hI, ← hc]
  push_cast
  ring

/-- **The mass of a Ginibre function on a centered disc**: for `r ≥ 0`,
`∫_{|z| ≤ r} |φₖ(z)|² dz = 1 - e^{-r²} ∑_{j ≤ k} r ^ (2j) / j!`. -/
theorem setIntegral_closedBall_norm_ginibreFunction_sq (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z in Metric.closedBall (0 : ℂ) r, ‖ginibreFunction k z‖ ^ 2 =
      1 - Real.exp (-r ^ 2) * ∑ j ∈ range (k + 1), (r ^ 2) ^ j / j ! := by
  rw [setIntegral_closedBall_norm_ginibreFunction_sq_eq_integral k hr, integral_pow_mul_exp_neg,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Kostlan's disc masses**: the mass of the Ginibre function `φₖ` on the centered disc of
radius `r ≥ 0` is the probability `P(Γ_{k+1} ≤ r²)` that a Gamma variable with shape `k + 1` and
rate `1` is at most `r²`. -/
theorem setIntegral_closedBall_norm_ginibreFunction_sq_eq_cdf_gammaMeasure (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫ z in Metric.closedBall (0 : ℂ) r, ‖ginibreFunction k z‖ ^ 2 =
      cdf (gammaMeasure (k + 1) 1) (r ^ 2) := by
  rw [cdf_gammaMeasure_eq (by positivity) one_pos, one_mul, ← Nat.cast_succ,
    regularizedGamma_natCast k.succ_ne_zero (sq_nonneg r),
    setIntegral_closedBall_norm_ginibreFunction_sq k hr]

/-- **Kostlan's theorem for centered discs**, in generating-function form: the number `N(D_r)` of
points of the determinantal ensemble of the Ginibre functions `φₖ`, `k < n`, in the centered
closed disc `D_r` of radius `r ≥ 0` has the generating function
`E z ^ N(D_r) = ∏_{k<n} (1 + (z - 1) P(Γ_{k+1} ≤ r²))`. This is the generating function of
`#{k < n : Γ_{k+1} ≤ r²}` for independent Gamma variables `Γ_{k+1}` with shape `k + 1` and rate
`1`. -/
theorem integral_pow_particleCount_closedBall_determinantalEnsemble_ginibreFunction (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ∫ x, z ^ particleCount x (Metric.closedBall 0 r)
        ∂determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k) =
      ∏ k ∈ range n, (1 + (z - 1) * (cdf (gammaMeasure (k + 1) 1) (r ^ 2) : ℂ)) := by
  rw [integral_pow_particleCount_determinantalEnsemble_ginibreFunction n
    measurableSet_closedBall.nullMeasurableSet fun u hu ↦ .of_eq (Set.ext fun _ ↦ by simp [hu])]
  simp_rw [setIntegral_closedBall_norm_ginibreFunction_sq_eq_cdf_gammaMeasure _ hr]

/-- **The hole probability of the complex Ginibre ensemble**: no point of the determinantal
ensemble of the Ginibre functions `φₖ`, `k < n`, lies in the centered closed disc of radius `r ≥ 0`
with probability `∏_{k<n} e^{-r²} ∑_{j ≤ k} r ^ (2j) / j!`, the product over `k < n` of the
probabilities `P(Γ_{k+1} > r²)` for Gamma variables with shape `k + 1` and rate `1`. -/
theorem measureReal_determinantalEnsemble_ginibreFunction_particleCount_closedBall_eq_zero
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k)).real
        {x | particleCount x (Metric.closedBall 0 r) = 0} =
      ∏ k ∈ range n, Real.exp (-r ^ 2) * ∑ j ∈ range (k + 1), (r ^ 2) ^ j / j ! := by
  rw [measureReal_determinantalEnsemble_ginibreFunction_particleCount_eq_zero n
    measurableSet_closedBall.nullMeasurableSet fun u hu ↦ .of_eq (Set.ext fun _ ↦ by simp [hu])]
  simp_rw [setIntegral_closedBall_norm_ginibreFunction_sq _ hr, sub_sub_cancel]

end TauCeti.Probability
