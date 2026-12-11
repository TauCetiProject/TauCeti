/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Count
public import TauCeti.Probability.Determinantal.KernelMatrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The kernel of the circular unitary ensemble

The eigenangles of the circular unitary ensemble of size `n` have the density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n` (Anderson–Guionnet–Zeitouni,
Proposition 4.1.6 and (4.1.6)). The functions `φₖ(θ) = (2π) ^ (-1 / 2) e^{ikθ}`, `k < n`, are
orthonormal in `L²([0, 2π))` for Lebesgue measure, and their evaluation matrix is a Vandermonde
matrix in the points `e^{iθⱼ}`. So the density above is the determinantal density of the family
`φₖ`, and the ensemble is the finite determinantal ensemble with the **CUE kernel**
`K(θ, ψ) = ∑_{k<n} φₖ(θ) conj (φₖ(ψ)) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`.

This file develops the kernel: it is Hermitian, translation invariant and `2π`-periodic, its
diagonal is the constant `n / (2π)`, it reproduces itself and is the kernel of the orthogonal
projection onto the span of the `φₖ`, and it has the Dirichlet closed form
`|K(θ, ψ)| = (2π)⁻¹ |sin (n (θ - ψ) / 2) / sin ((θ - ψ) / 2)|`, which gives the pair correlation
function `1 - (sin (n t / 2) / (n sin (t / 2)))²`, `t = θ - ψ`. Its full-size determinants are the
squared Vandermonde products, which identifies the determinantal ensemble with the eigenangle
density and evaluates the normalization `∫ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ = (2π) ^ n n!` over
`[0, 2π) ^ n`. Gap probabilities are Toeplitz determinants.

## Main definitions

* `TauCeti.Probability.circularFunction k`: the normalized character `θ ↦ (2π) ^ (-1 / 2) e^{ikθ}`.
* `TauCeti.Probability.cueKernel n`: the CUE kernel `∑_{k<n} φₖ(θ) conj (φₖ(ψ))`.

## Main results

* `TauCeti.Probability.integral_circularFunction_mul_conj`: the functions `φₖ` are orthonormal
  for Lebesgue measure on `[0, 2π)`.
* `TauCeti.Probability.cueKernel_eq_sum`, `TauCeti.Probability.cueKernel_self`: the explicit
  kernel and its diagonal value `n / (2π)`.
* `TauCeti.Probability.cueKernel_mul_exp_sub_one` and `TauCeti.Probability.norm_cueKernel`: the
  Dirichlet closed form.
* `TauCeti.Probability.pairCorrelation_cueKernel`: the pair correlation function.
* `TauCeti.Probability.integral_cueKernel_mul_cueKernel` and
  `TauCeti.Probability.integral_cueKernel_self`: the reproducing identity and `∫ K(θ, θ) dθ = n`.
* `TauCeti.Probability.det_cueKernel` and
  `TauCeti.Probability.determinantalDensity_circularFunction`: the kernel determinants and the
  eigenangle density.
* `TauCeti.Probability.integral_prod_norm_exp_mul_I_sub_sq`: the normalization
  `(2π) ^ n n!` of the squared Vandermonde product.
* `TauCeti.Probability.integral_pow_particleCount_determinantalEnsemble_circularFunction` and
  `TauCeti.Probability.measureReal_determinantalEnsemble_circularFunction_particleCount_eq_zero`:
  the count generating function and the gap probabilities as Toeplitz determinants.

## Implementation notes

The reference measure is Lebesgue measure on `[0, 2π)`, as in the roadmap, so the characters are
functions on `ℝ`; `TauCeti.Probability.circularFunction_eq_fourier` identifies them with Mathlib's
`AddCircle.fourier` on `ℝ / 2πℤ`. The kernel is the finite-rank kernel `finiteRankKernel` of
the characters, so the reproducing identities and the determinantal formulas specialize the
general finite determinantal ensemble API.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Proposition 4.1.6 (Weyl's integration formula, whose
  specialization gives the eigenangle density) and Lemma 3.2.2 (the same determinantal argument
  for the Gaussian unitary ensemble).
-/

public section

noncomputable section

open MeasureTheory Matrix Complex Finset
open scoped Nat ComplexConjugate ComplexOrder

namespace TauCeti.Probability

variable {n : ℕ}

/-! ### The normalized characters -/

/-- The `k`th **normalized character** `θ ↦ (2π) ^ (-1 / 2) e^{ikθ}`. For `k < n` these are the
orthonormal functions of the circular unitary ensemble of size `n`, for Lebesgue measure on
`[0, 2π)`. -/
def circularFunction (k : ℕ) (θ : ℝ) : ℂ :=
  ((√(2 * Real.pi))⁻¹ : ℝ) * exp (k * θ * I)

/-- Defining formula for `TauCeti.Probability.circularFunction`. -/
theorem circularFunction_def (k : ℕ) (θ : ℝ) :
    circularFunction k θ = ((√(2 * Real.pi))⁻¹ : ℝ) * exp (k * θ * I) := (rfl)

/-- The normalized character `φₖ` is the `k`th power of `e^{iθ}`, up to the normalization. -/
theorem circularFunction_eq_mul_pow (k : ℕ) (θ : ℝ) :
    circularFunction k θ = ((√(2 * Real.pi))⁻¹ : ℝ) * exp (θ * I) ^ k := by
  rw [circularFunction_def, ← exp_natCast_mul, mul_assoc]

/-- The normalized character `φₖ` is Mathlib's Fourier character `AddCircle.fourier k` on the circle
`ℝ / 2πℤ`, read through the quotient map and divided by `√(2π)`. -/
theorem circularFunction_eq_fourier (k : ℕ) (θ : ℝ) :
    circularFunction k θ =
      ((√(2 * Real.pi))⁻¹ : ℝ) * AddCircle.fourier k (θ : AddCircle (2 * Real.pi)) := by
  rw [circularFunction_def, AddCircle.fourier_coe_apply]
  congr 2
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

@[fun_prop]
theorem continuous_circularFunction (k : ℕ) : Continuous (circularFunction k) := by
  unfold circularFunction
  fun_prop

/-- The normalized characters have constant modulus `(2π) ^ (-1 / 2)`. -/
@[simp]
theorem norm_circularFunction (k : ℕ) (θ : ℝ) :
    ‖circularFunction k θ‖ = (√(2 * Real.pi))⁻¹ := by
  rw [circularFunction_def, norm_mul, show (k : ℂ) * θ * I = ((k * θ : ℝ) : ℂ) * I by simp,
    norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The product `φⱼ(θ) conj (φₖ(ψ))` is `(2π)⁻¹ e^{i(jθ - kψ)}`. -/
theorem circularFunction_mul_conj (j k : ℕ) (θ ψ : ℝ) :
    circularFunction j θ * conj (circularFunction k ψ) =
      (2 * Real.pi : ℂ)⁻¹ * exp ((j * θ - k * ψ) * I) := by
  have hs : (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ := by
    rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt Real.two_pi_pos.le]
    push_cast
    ring
  rw [← hs, circularFunction_def, circularFunction_def, map_mul, conj_ofReal, ← exp_conj]
  simp only [map_mul, map_natCast, conj_ofReal, conj_I]
  rw [show ((j : ℂ) * θ - k * ψ) * I = j * θ * I + k * ψ * (-I) by ring, exp_add]
  ring

/-- On the diagonal, `φⱼ(θ) conj (φₖ(θ))` is the character of frequency `j - k`, divided
by `2π`. -/
private theorem circularFunction_mul_conj_self (j k : ℕ) (θ : ℝ) :
    circularFunction j θ * conj (circularFunction k θ) =
      (2 * Real.pi : ℂ)⁻¹ * exp (((j : ℤ) - k : ℤ) * θ * I) := by
  rw [circularFunction_mul_conj]
  push_cast
  ring_nf

/-- Each normalized character is square integrable on `[0, 2π)`. -/
theorem memLp_two_circularFunction (k : ℕ) :
    MemLp (circularFunction k) 2 (volume.restrict (Set.Ico 0 (2 * Real.pi))) :=
  MemLp.of_bound (continuous_circularFunction k).aestronglyMeasurable _
    (.of_forall fun θ ↦ (norm_circularFunction k θ).le)

/-- The **normalized characters are orthonormal** in `L²([0, 2π))`:
`∫₀^{2π} φⱼ(θ) conj (φₖ(θ)) dθ = δⱼₖ`. -/
theorem integral_circularFunction_mul_conj (j k : ℕ) :
    ∫ θ in Set.Ico 0 (2 * Real.pi), circularFunction j θ * conj (circularFunction k θ) =
      if j = k then 1 else 0 := by
  simp_rw [circularFunction_mul_conj_self]
  rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  by_cases hjk : j = k
  · simp only [hjk, sub_self, ↓reduceIte, Int.cast_zero, zero_mul, exp_zero,
      intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
    push_cast
    field_simp
  · have hm : ((j : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
    simpa [hjk] using integral_cexp_intCast_mul_mul_I_arc 0 hm

private theorem integral_circularFunction_mul_star (i j : Fin n) :
    ∫ θ in Set.Ico 0 (2 * Real.pi), circularFunction i θ * star (circularFunction j θ) =
      if i = j then 1 else 0 := by
  simpa [Fin.val_inj] using integral_circularFunction_mul_conj i j

/-! ### The CUE kernel -/

/-- The **CUE kernel** of size `n`, `K(θ, ψ) = ∑_{k<n} φₖ(θ) conj (φₖ(ψ))` for the normalized
characters `φₖ = TauCeti.Probability.circularFunction k`; explicitly
`K(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}` (`TauCeti.Probability.cueKernel_eq_sum`). It is the kernel of
the orthogonal projection of `L²([0, 2π))` onto the span of the `φₖ`, `k < n`, and the correlation
kernel of the eigenangles of the circular unitary ensemble, relative to Lebesgue measure on
`[0, 2π)`. -/
def cueKernel (n : ℕ) (θ ψ : ℝ) : ℂ :=
  finiteRankKernel (fun k : Fin n ↦ circularFunction k) θ ψ

/-- Defining formula for `TauCeti.Probability.cueKernel`. -/
theorem cueKernel_def (n : ℕ) (θ ψ : ℝ) :
    cueKernel n θ ψ = finiteRankKernel (fun k : Fin n ↦ circularFunction k) θ ψ :=
  (rfl)

/-- The CUE kernel is `(2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`. -/
theorem cueKernel_eq_sum (n : ℕ) (θ ψ : ℝ) :
    cueKernel n θ ψ = (2 * Real.pi : ℂ)⁻¹ * ∑ k ∈ range n, exp (k * (θ - ψ) * I) := by
  rw [cueKernel_def, finiteRankKernel_def, mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (2 * Real.pi : ℂ)⁻¹ * exp (k * (θ - ψ) * I)) n]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, circularFunction_mul_conj, mul_sub]

/-- The CUE kernel depends only on the difference of its arguments. -/
theorem cueKernel_sub (n : ℕ) (θ ψ : ℝ) : cueKernel n θ ψ = cueKernel n (θ - ψ) 0 := by
  simp [cueKernel_eq_sum]

/-- The CUE kernel is `2π`-periodic in its first argument. -/
theorem cueKernel_add_two_pi (n : ℕ) (θ ψ : ℝ) :
    cueKernel n (θ + 2 * Real.pi) ψ = cueKernel n θ ψ := by
  simp only [cueKernel_eq_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have h : (k : ℂ) * ((θ + 2 * Real.pi : ℝ) - ψ) * I =
      k * (θ - ψ) * I + (k : ℤ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The CUE kernel is Hermitian: `conj (K(θ, ψ)) = K(ψ, θ)`. -/
@[simp]
theorem conj_cueKernel (n : ℕ) (θ ψ : ℝ) : conj (cueKernel n θ ψ) = cueKernel n ψ θ := by
  rw [cueKernel_def, cueKernel_def, starRingEnd_apply]
  exact star_finiteRankKernel (fun k : Fin n ↦ circularFunction k) θ ψ

/-- The diagonal of the CUE kernel is the constant density `n / (2π)`. -/
@[simp]
theorem cueKernel_self (n : ℕ) (θ : ℝ) : cueKernel n θ θ = n / (2 * Real.pi) := by
  simp [cueKernel_eq_sum, div_eq_inv_mul]

/-- Every finite evaluation matrix of the CUE kernel is positive semidefinite. -/
theorem posSemidef_cueKernel {ι : Type*} (n : ℕ) (θ : ι → ℝ) :
    (Matrix.of fun i j ↦ cueKernel n (θ i) (θ j)).PosSemidef := by
  simpa [cueKernel_def] using posSemidef_finiteRankKernel (fun k : Fin n ↦ circularFunction k) θ

/-- **The Dirichlet closed form** of the CUE kernel, as a geometric sum:
`K(θ, ψ) (e^{i(θ-ψ)} - 1) = (2π)⁻¹ (e^{in(θ-ψ)} - 1)`. -/
theorem cueKernel_mul_exp_sub_one (n : ℕ) (θ ψ : ℝ) :
    cueKernel n θ ψ * (exp ((θ - ψ) * I) - 1) =
      (2 * Real.pi : ℂ)⁻¹ * (exp (n * (θ - ψ) * I) - 1) := by
  have h := geom_sum_mul (exp ((θ - ψ) * I)) n
  simp only [← exp_natCast_mul, ← mul_assoc] at h
  rw [cueKernel_eq_sum, mul_assoc, h]

/-- **The modulus of the CUE kernel** off the diagonal of the torus:
`|K(θ, ψ)| = (2π)⁻¹ |sin (n (θ - ψ) / 2)| / |sin ((θ - ψ) / 2)|` when `sin ((θ - ψ) / 2) ≠ 0`. -/
theorem norm_cueKernel (n : ℕ) {θ ψ : ℝ} (h : Real.sin ((θ - ψ) / 2) ≠ 0) :
    ‖cueKernel n θ ψ‖ =
      (2 * Real.pi)⁻¹ * |Real.sin (n * (θ - ψ) / 2)| / |Real.sin ((θ - ψ) / 2)| := by
  have hn (t : ℝ) : ‖exp (t * I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    rw [mul_comm (t : ℂ) I, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have key := cueKernel_mul_exp_sub_one n θ ψ
  rw [show ((θ : ℂ) - ψ) * I = ((θ - ψ : ℝ) : ℂ) * I by push_cast; ring,
    show (n : ℂ) * (θ - ψ) * I = ((n * (θ - ψ) : ℝ) : ℂ) * I by push_cast; ring] at key
  have h2 := congrArg norm key
  have hπ : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [norm_mul, norm_mul, hn, hn, hπ] at h2
  rw [eq_div_iff (abs_pos.2 h).ne']
  linear_combination (1 / 2 : ℝ) * h2

/-- **The pair correlation function of the CUE**: for `t = θ - ψ` with `sin (t / 2) ≠ 0`,
`ρ₂(θ, ψ) / (ρ₁(θ) ρ₁(ψ)) = 1 - (sin (n t / 2) / (n sin (t / 2)))²`. For `n = 0` both sides are
`1`, by the convention `a / 0 = 0`. -/
theorem pairCorrelation_cueKernel {θ ψ : ℝ} (h : Real.sin ((θ - ψ) / 2) ≠ 0) :
    pairCorrelation (cueKernel n) θ ψ =
      1 - (Real.sin (n * (θ - ψ) / 2) / (n * Real.sin ((θ - ψ) / 2))) ^ 2 := by
  have hre (ξ : ℝ) : RCLike.re (cueKernel n ξ ξ) = n / (2 * Real.pi) := by
    rw [cueKernel_self, show (n : ℂ) / (2 * Real.pi) = ((n / (2 * Real.pi) : ℝ) : ℂ) by
      push_cast; ring, RCLike.re_to_complex, ofReal_re]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [pairCorrelation_def]
  rw [pairCorrelation_def, norm_cueKernel n h, hre, hre]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_pow, mul_pow, sq_abs, sq_abs, div_pow, mul_pow]
  field_simp

/-! ### Reproducing identities -/

/-- **The reproducing identity** of the CUE kernel:
`∫₀^{2π} K(θ, ξ) K(ξ, ψ) dξ = K(θ, ψ)`. -/
theorem integral_cueKernel_mul_cueKernel (n : ℕ) (θ ψ : ℝ) :
    ∫ ξ in Set.Ico 0 (2 * Real.pi), cueKernel n θ ξ * cueKernel n ξ ψ = cueKernel n θ ψ := by
  simp_rw [cueKernel_def]
  exact integral_finiteRankKernel_mul_finiteRankKernel
    (fun k : Fin n ↦ memLp_two_circularFunction k) integral_circularFunction_mul_star θ ψ

/-- The CUE kernel fixes the normalized characters it is built from:
`∫₀^{2π} K(θ, ψ) φₖ(ψ) dψ = φₖ(θ)` for `k < n`. -/
theorem integral_cueKernel_mul_circularFunction {k : ℕ} (hk : k < n) (θ : ℝ) :
    ∫ ψ in Set.Ico 0 (2 * Real.pi), cueKernel n θ ψ * circularFunction k ψ =
      circularFunction k θ := by
  simp_rw [cueKernel_def]
  exact integral_finiteRankKernel_mul_generator
    (fun k : Fin n ↦ memLp_two_circularFunction k) integral_circularFunction_mul_star θ ⟨k, hk⟩

/-- The diagonal of the CUE kernel integrates to the number of particles:
`∫₀^{2π} K(θ, θ) dθ = n`. -/
theorem integral_cueKernel_self (n : ℕ) :
    ∫ θ in Set.Ico 0 (2 * Real.pi), cueKernel n θ θ = n := by
  simp_rw [cueKernel_def]
  simpa using integral_finiteRankKernel_self (fun k : Fin n ↦ memLp_two_circularFunction k)
    fun i ↦ by simpa using integral_circularFunction_mul_star i i

/-! ### Determinants and the eigenangle density -/

/-- The evaluation matrix of the normalized characters is a scaled Vandermonde matrix in the
points `e^{iθⱼ}`, so its determinant is `(2π) ^ (-n / 2) ∏_{i<j} (e^{iθⱼ} - e^{iθᵢ})`. -/
theorem det_circularFunction (θ : Fin n → ℝ) :
    det (Matrix.of fun k j : Fin n ↦ circularFunction k (θ j)) =
      ((√(2 * Real.pi))⁻¹ : ℝ) ^ n *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (exp (θ j * I) - exp (θ i * I)) := by
  have hM : (Matrix.of fun k j : Fin n ↦ circularFunction k (θ j)) =
      (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) • (vandermonde fun j ↦ exp (θ j * I))ᵀ := by
    ext k j
    simp [circularFunction_eq_mul_pow, vandermonde]
  rw [hM, det_smul, det_transpose, det_vandermonde, Fintype.card_fin]

/-- The squared modulus of the Vandermonde product in the points `e^{iθⱼ}`. -/
private theorem norm_det_circularFunction_sq (θ : Fin n → ℝ) :
    ‖det (Matrix.of fun k j : Fin n ↦ circularFunction k (θ j))‖ ^ 2 =
      ((2 * Real.pi) ^ n)⁻¹ * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 := by
  rw [det_circularFunction, norm_mul, mul_pow, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← pow_mul, norm_prod, ← prod_pow]
  simp_rw [norm_prod, ← prod_pow]
  congr 1
  rw [mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt Real.two_pi_pos.le, inv_pow]

/-- The full-size CUE kernel determinant is the squared Vandermonde product:
`det [K(θᵢ, θⱼ)] = (2π) ^ (-n) ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`. -/
theorem det_cueKernel (θ : Fin n → ℝ) :
    det (Matrix.of fun i j ↦ cueKernel n (θ i) (θ j)) =
      (((2 * Real.pi) ^ n)⁻¹ * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 :
        ℝ) := by
  simp_rw [cueKernel_def]
  rw [det_finiteRankKernel, norm_det_circularFunction_sq]
  rfl

/-- **The CUE eigenangle density is determinantal**: the determinantal density of the normalized
characters `φₖ`, `k < n`, is `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`, the density of the
eigenangles of the circular unitary ensemble on `[0, 2π) ^ n`. -/
theorem determinantalDensity_circularFunction (θ : Fin n → ℝ) :
    determinantalDensity (fun k : Fin n ↦ circularFunction k) θ =
      ((2 * Real.pi) ^ n * n !)⁻¹ *
        ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 := by
  rw [determinantalDensity_def, norm_det_circularFunction_sq, Fintype.card_fin, mul_inv]
  ring

/-- **The normalization of the CUE eigenangle density**:
`∫_{[0, 2π) ^ n} ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ = (2π) ^ n n!`. -/
theorem integral_prod_norm_exp_mul_I_sub_sq (n : ℕ) :
    ∫ θ : Fin n → ℝ, ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2
      ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) =
      (2 * Real.pi) ^ n * n ! := by
  have h := integral_norm_det_sq (fun k : Fin n ↦ memLp_two_circularFunction k)
    integral_circularFunction_mul_star
  simp_rw [norm_det_circularFunction_sq, integral_const_mul, Fintype.card_fin] at h
  have hπ : ((2 * Real.pi) ^ n : ℝ) ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  rw [inv_mul_eq_iff_eq_mul₀ hπ] at h
  exact h

/-- The determinantal ensemble of the normalized characters is the CUE eigenangle law: Lebesgue
measure on `[0, 2π) ^ n` with density `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`. It is a
probability measure (`TauCeti.Probability.isProbabilityMeasure_determinantalEnsemble`). -/
theorem determinantalEnsemble_circularFunction (n : ℕ) :
    determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ circularFunction k) =
      (Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))).withDensity fun θ ↦
        ENNReal.ofReal (((2 * Real.pi) ^ n * n !)⁻¹ *
          ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) := by
  rw [determinantalEnsemble_def]
  simp_rw [determinantalDensity_circularFunction]

/-- Over a window `B`, the Gram matrix of the normalized characters is the Toeplitz matrix of the
Fourier coefficients of the indicator of `B ∩ [0, 2π)`. -/
private theorem setIntegral_circularFunction_mul_star (B : Set ℝ) (j k : Fin n) :
    ∫ θ in B, circularFunction j θ * star (circularFunction k θ)
        ∂volume.restrict (Set.Ico 0 (2 * Real.pi)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in B ∩ Set.Ico 0 (2 * Real.pi), exp (((j : ℤ) - k : ℤ) * θ * I) := by
  simp only [RCLike.star_def, circularFunction_mul_conj_self,
    Measure.restrict_restrict' measurableSet_Ico]
  rw [integral_const_mul]

/-- **The count generating function of the CUE is a Toeplitz determinant**: for the number
`N(B)` of eigenangles in the window `B`, `E z ^ N(B) = det (δⱼₖ + (z - 1) Tⱼₖ)` with
`Tⱼₖ = (2π)⁻¹ ∫_{B ∩ [0, 2π)} e^{i(j-k)θ} dθ`. -/
theorem integral_pow_particleCount_determinantalEnsemble_circularFunction (n : ℕ) {B : Set ℝ}
    (hB : NullMeasurableSet B (volume.restrict (Set.Ico 0 (2 * Real.pi)))) (z : ℂ) :
    ∫ θ, z ^ particleCount θ B ∂determinantalEnsemble
        (volume.restrict (Set.Ico 0 (2 * Real.pi))) (fun k : Fin n ↦ circularFunction k) =
      det (1 + (z - 1) • Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in B ∩ Set.Ico 0 (2 * Real.pi), exp (((j : ℤ) - k : ℤ) * θ * I)) := by
  rw [integral_pow_particleCount_determinantalEnsemble
    (fun k : Fin n ↦ memLp_two_circularFunction k) integral_circularFunction_mul_star hB]
  simp_rw [setIntegral_circularFunction_mul_star]

/-- **Gap probabilities of the CUE are Toeplitz determinants**: no eigenangle lies in the window
`B` with probability `det (δⱼₖ - (2π)⁻¹ ∫_{B ∩ [0, 2π)} e^{i(j-k)θ} dθ)`. -/
theorem measureReal_determinantalEnsemble_circularFunction_particleCount_eq_zero (n : ℕ)
    {B : Set ℝ} (hB : NullMeasurableSet B (volume.restrict (Set.Ico 0 (2 * Real.pi)))) :
    (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ circularFunction k)).real {θ | particleCount θ B = 0} =
      RCLike.re (det (1 - Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in B ∩ Set.Ico 0 (2 * Real.pi), exp (((j : ℤ) - k : ℤ) * θ * I))) := by
  rw [measureReal_determinantalEnsemble_particleCount_eq_zero
    (fun k : Fin n ↦ memLp_two_circularFunction k) integral_circularFunction_mul_star hB]
  simp_rw [setIntegral_circularFunction_mul_star]

end TauCeti.Probability
