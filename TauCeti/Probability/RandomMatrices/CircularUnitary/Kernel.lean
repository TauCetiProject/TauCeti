/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Correlation
public import TauCeti.Probability.Determinantal.Count.Basic
public import TauCeti.Probability.Determinantal.Kernel.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.Pi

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
diagonal is the constant `n / (2π)`, it reproduces itself and fixes each `φₖ`, `k < n`, and it has
the Dirichlet closed form `|K(θ, ψ)| = (2π)⁻¹ |sin (n (θ - ψ) / 2) / sin ((θ - ψ) / 2)|`, which
gives the pair correlation function `1 - (sin (n t / 2) / (n sin (t / 2)))²`, `t = θ - ψ`. Its
full-size determinants are the squared Vandermonde products, so the determinantal density of the
`φₖ` is the eigenangle density above, and the normalization
`∫ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ = (2π) ^ n n!` over `[0, 2π) ^ n` follows. Gap probabilities are
Toeplitz determinants. That this density is the law of the eigenangles of a Haar unitary matrix is
Weyl's integration formula, proved in `TauCeti.Probability.RandomMatrices.CircularUnitary.Weyl`; the
eigenangles then form a determinantal point process with the kernel `K`, by
`TauCeti.Probability.RandomMatrices.CircularUnitary.Eigenangles`.

## Main definitions

* `TauCeti.Probability.cueFunction k`: the normalized character `θ ↦ (2π) ^ (-1 / 2) e^{ikθ}`.
* `TauCeti.Probability.cueKernel n`: the CUE kernel `∑_{k<n} φₖ(θ) conj (φₖ(ψ))`.

## Main results

* `TauCeti.Probability.integral_cueFunction_mul_conj`: the functions `φₖ` are orthonormal
  for Lebesgue measure on `[0, 2π)`.
* `TauCeti.Probability.cueKernel_eq_sum`, `TauCeti.Probability.cueKernel_self`: the explicit
  kernel and its diagonal value `n / (2π)`.
* `TauCeti.Probability.cueKernel_mul_exp_sub_one` and `TauCeti.Probability.norm_cueKernel`: the
  Dirichlet closed form.
* `TauCeti.Probability.pairCorrelation_cueKernel`: the pair correlation function.
* `TauCeti.Probability.integral_cueKernel_mul_cueKernel` and
  `TauCeti.Probability.integral_cueKernel_self`: the reproducing identity and `∫ K(θ, θ) dθ = n`.
* `TauCeti.Probability.det_cueKernel` and
  `TauCeti.Probability.determinantalDensity_cueFunction`: the kernel determinants and the
  eigenangle density.
* `TauCeti.Probability.integral_prod_norm_exp_mul_I_sub_sq` and
  `TauCeti.Probability.lintegral_prod_norm_exp_mul_I_sub_sq`: the normalization `(2π) ^ n n!` of
  the squared Vandermonde product. The eigenangle density is a probability density
  (`TauCeti.Probability.isProbabilityMeasure_determinantalEnsemble_cueFunction`).
* `TauCeti.Probability.isDeterminantal_ofTuple_determinantalEnsemble_cueFunction`: under the
  eigenangle density, `∑ⱼ δ_{θⱼ}` is a determinantal point process with the CUE kernel.
* `TauCeti.Probability.integral_pow_particleCount_determinantalEnsemble_cueFunction` and
  `TauCeti.Probability.measureReal_determinantalEnsemble_cueFunction_particleCount_eq_zero`:
  the count generating function and the gap probabilities as Toeplitz determinants.

## Implementation notes

The finite determinantal ensemble API works with measures on a type of points, so the characters
are functions on `ℝ` and the reference measure is Lebesgue measure restricted to the period
`[0, 2π)`; `TauCeti.Probability.cueFunction_eq_fourier` identifies the characters with
Mathlib's `AddCircle.fourier` on `ℝ / 2πℤ`. The kernel is the finite-rank kernel
`finiteRankKernel` of the characters, so the reproducing identities and the determinantal formulas
specialize the general finite determinantal ensemble API.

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
def cueFunction (k : ℕ) (θ : ℝ) : ℂ :=
  ((√(2 * Real.pi))⁻¹ : ℝ) * exp (k * θ * I)

/-- Defining formula for `TauCeti.Probability.cueFunction`. -/
theorem cueFunction_def (k : ℕ) (θ : ℝ) :
    cueFunction k θ = ((√(2 * Real.pi))⁻¹ : ℝ) * exp (k * θ * I) := (rfl)

/-- The normalized character `φₖ` is the `k`th power of `e^{iθ}`, up to the normalization. -/
theorem cueFunction_eq_mul_pow (k : ℕ) (θ : ℝ) :
    cueFunction k θ = ((√(2 * Real.pi))⁻¹ : ℝ) * exp (θ * I) ^ k := by
  rw [cueFunction_def, ← exp_natCast_mul, mul_assoc]

/-- The normalized character `φₖ` is Mathlib's Fourier character `AddCircle.fourier k` on the circle
`ℝ / 2πℤ`, read through the quotient map and divided by `√(2π)`. -/
theorem cueFunction_eq_fourier (k : ℕ) (θ : ℝ) :
    cueFunction k θ =
      ((√(2 * Real.pi))⁻¹ : ℝ) * AddCircle.fourier k (θ : AddCircle (2 * Real.pi)) := by
  rw [cueFunction_def, AddCircle.fourier_coe_apply]
  congr 2
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

@[fun_prop]
theorem continuous_cueFunction (k : ℕ) : Continuous (cueFunction k) := by
  unfold cueFunction
  fun_prop

/-- The normalized characters have constant modulus `(2π) ^ (-1 / 2)`. -/
@[simp]
theorem norm_cueFunction (k : ℕ) (θ : ℝ) :
    ‖cueFunction k θ‖ = (√(2 * Real.pi))⁻¹ := by
  rw [cueFunction_def, norm_mul, show (k : ℂ) * θ * I = ((k * θ : ℝ) : ℂ) * I by simp,
    norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The product `φⱼ(θ) conj (φₖ(ψ))` is `(2π)⁻¹ e^{i(jθ - kψ)}`. -/
theorem cueFunction_mul_conj (j k : ℕ) (θ ψ : ℝ) :
    cueFunction j θ * conj (cueFunction k ψ) =
      (2 * Real.pi : ℂ)⁻¹ * exp ((j * θ - k * ψ) * I) := by
  have hs : (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ := by
    rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt Real.two_pi_pos.le]
    push_cast
    ring
  rw [← hs, cueFunction_def, cueFunction_def, map_mul, conj_ofReal, ← exp_conj]
  simp only [map_mul, map_natCast, conj_ofReal, conj_I]
  rw [show ((j : ℂ) * θ - k * ψ) * I = j * θ * I + k * ψ * (-I) by ring, exp_add]
  ring

/-- On the diagonal, `φⱼ(θ) conj (φₖ(θ))` is the character of frequency `j - k`, divided
by `2π`. -/
private theorem cueFunction_mul_conj_self (j k : ℕ) (θ : ℝ) :
    cueFunction j θ * conj (cueFunction k θ) =
      (2 * Real.pi : ℂ)⁻¹ * exp (((j : ℤ) - k : ℤ) * θ * I) := by
  rw [cueFunction_mul_conj]
  push_cast
  ring_nf

/-- Each normalized character is square integrable on `[0, 2π)`. -/
theorem memLp_two_cueFunction (k : ℕ) :
    MemLp (cueFunction k) 2 (volume.restrict (Set.Ico 0 (2 * Real.pi))) :=
  MemLp.of_bound (continuous_cueFunction k).aestronglyMeasurable _
    (.of_forall fun θ ↦ (norm_cueFunction k θ).le)

/-- The **normalized characters are orthonormal** in `L²([0, 2π))`:
`∫₀^{2π} φⱼ(θ) conj (φₖ(θ)) dθ = δⱼₖ`. -/
theorem integral_cueFunction_mul_conj (j k : ℕ) :
    ∫ θ in Set.Ico 0 (2 * Real.pi), cueFunction j θ * conj (cueFunction k θ) =
      if j = k then 1 else 0 := by
  simp_rw [cueFunction_mul_conj_self]
  rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  by_cases hjk : j = k
  · simp [hjk]
    field_simp
  · have hm : ((j : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
    simpa [hjk] using integral_cexp_intCast_mul_mul_I_arc 0 hm

private theorem integral_cueFunction_mul_star (i j : Fin n) :
    ∫ θ in Set.Ico 0 (2 * Real.pi), cueFunction i θ * star (cueFunction j θ) =
      if i = j then 1 else 0 := by
  simpa [Fin.val_inj] using integral_cueFunction_mul_conj i j

/-! ### The CUE kernel -/

/-- The **CUE kernel** of size `n`, `K(θ, ψ) = ∑_{k<n} φₖ(θ) conj (φₖ(ψ))` for the normalized
characters `φₖ = TauCeti.Probability.cueFunction k`; explicitly
`K(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}` (`TauCeti.Probability.cueKernel_eq_sum`). For Lebesgue
measure on `[0, 2π)` it reproduces itself
(`TauCeti.Probability.integral_cueKernel_mul_cueKernel`) and fixes each `φₖ`, `k < n`
(`TauCeti.Probability.integral_cueKernel_mul_cueFunction`). It is the correlation kernel of the
eigenangles of a Haar unitary matrix
(`TauCeti.Probability.isDeterminantal_eigenanglePointMeasure_haarProb`). -/
def cueKernel (n : ℕ) (θ ψ : ℝ) : ℂ :=
  finiteRankKernel (fun k : Fin n ↦ cueFunction k) θ ψ

/-- Defining formula for `TauCeti.Probability.cueKernel`. -/
theorem cueKernel_def (n : ℕ) (θ ψ : ℝ) :
    cueKernel n θ ψ = finiteRankKernel (fun k : Fin n ↦ cueFunction k) θ ψ :=
  (rfl)

/-- The CUE kernel is `(2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`. -/
theorem cueKernel_eq_sum (n : ℕ) (θ ψ : ℝ) :
    cueKernel n θ ψ = (2 * Real.pi : ℂ)⁻¹ * ∑ k ∈ range n, exp (k * (θ - ψ) * I) := by
  rw [cueKernel_def, finiteRankKernel_def, mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (2 * Real.pi : ℂ)⁻¹ * exp (k * (θ - ψ) * I)) n]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, cueFunction_mul_conj, mul_sub]

/-- The CUE kernel depends only on the difference of its arguments. -/
theorem cueKernel_eq_cueKernel_sub_zero (n : ℕ) (θ ψ : ℝ) :
    cueKernel n θ ψ = cueKernel n (θ - ψ) 0 := by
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
  exact star_finiteRankKernel (fun k : Fin n ↦ cueFunction k) θ ψ

/-- The diagonal of the CUE kernel is the constant density `n / (2π)`. -/
@[simp]
theorem cueKernel_self (n : ℕ) (θ : ℝ) : cueKernel n θ θ = n / (2 * Real.pi) := by
  simp [cueKernel_eq_sum, div_eq_inv_mul]

/-- Every finite evaluation matrix of the CUE kernel is positive semidefinite. -/
theorem posSemidef_cueKernel {ι : Type*} (n : ℕ) (θ : ι → ℝ) :
    (Matrix.of fun i j ↦ cueKernel n (θ i) (θ j)).PosSemidef := by
  simpa [cueKernel_def] using posSemidef_finiteRankKernel (fun k : Fin n ↦ cueFunction k) θ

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
  have hπ : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by simp
  rw [norm_mul, norm_mul, hn, hn, hπ] at h2
  rw [eq_div_iff (abs_pos.2 h).ne']
  linear_combination (1 / 2 : ℝ) * h2

/-- **The pair correlation function of the CUE**: for `t = θ - ψ` with `sin (t / 2) ≠ 0`, the pair
correlation function `1 - ‖K(θ, ψ)‖² / (K(θ, θ) K(ψ, ψ))` of the CUE kernel `K` is
`1 - (sin (n t / 2) / (n sin (t / 2)))²`. Once the two-point correlation `ρ₂(θ, ψ)` is identified
with the `2 × 2` kernel determinant, this is the normalized two-point correlation
`ρ₂(θ, ψ) / (ρ₁(θ) ρ₁(ψ))`. For `n = 0` both sides are `1`, by the convention `a / 0 = 0` (in the
definition of `TauCeti.Probability.pairCorrelation` and on the right-hand side). -/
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
    (fun k : Fin n ↦ memLp_two_cueFunction k) integral_cueFunction_mul_star θ ψ

/-- The CUE kernel fixes the normalized characters it is built from:
`∫₀^{2π} K(θ, ψ) φₖ(ψ) dψ = φₖ(θ)` for `k < n`. -/
theorem integral_cueKernel_mul_cueFunction {k : ℕ} (hk : k < n) (θ : ℝ) :
    ∫ ψ in Set.Ico 0 (2 * Real.pi), cueKernel n θ ψ * cueFunction k ψ =
      cueFunction k θ := by
  simp_rw [cueKernel_def]
  exact integral_finiteRankKernel_mul_generator
    (fun k : Fin n ↦ memLp_two_cueFunction k) integral_cueFunction_mul_star θ ⟨k, hk⟩

/-- The diagonal of the CUE kernel integrates to the number of particles:
`∫₀^{2π} K(θ, θ) dθ = n`. -/
theorem integral_cueKernel_self (n : ℕ) :
    ∫ θ in Set.Ico 0 (2 * Real.pi), cueKernel n θ θ = n := by
  simp_rw [cueKernel_def]
  simpa using integral_finiteRankKernel_self (ι := Fin n)
    fun i ↦ by simpa using integral_cueFunction_mul_star i i

/-! ### Determinants and the eigenangle density -/

/-- The evaluation matrix of the normalized characters is a scaled Vandermonde matrix in the
points `e^{iθⱼ}`, so its determinant is `(2π) ^ (-n / 2) ∏_{i<j} (e^{iθⱼ} - e^{iθᵢ})`. -/
theorem det_cueFunction (θ : Fin n → ℝ) :
    det (Matrix.of fun k j : Fin n ↦ cueFunction k (θ j)) =
      ((√(2 * Real.pi))⁻¹ : ℝ) ^ n *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (exp (θ j * I) - exp (θ i * I)) := by
  have hM : (Matrix.of fun k j : Fin n ↦ cueFunction k (θ j)) =
      (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) • (vandermonde fun j ↦ exp (θ j * I))ᵀ := by
    ext k j
    simp [cueFunction_eq_mul_pow, vandermonde]
  rw [hM, det_smul, det_transpose, det_vandermonde, Fintype.card_fin]

/-- The squared modulus of the Vandermonde product in the points `e^{iθⱼ}`. -/
private theorem norm_det_cueFunction_sq (θ : Fin n → ℝ) :
    ‖det (Matrix.of fun k j : Fin n ↦ cueFunction k (θ j))‖ ^ 2 =
      ((2 * Real.pi) ^ n)⁻¹ * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 := by
  -- The one real step: the squared normalization `((2π) ^ (-1 / 2)) ^ (2n)` is `(2π) ^ (-n)`.
  have hc : ((√(2 * Real.pi))⁻¹ ^ n) ^ 2 = ((2 * Real.pi) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt Real.two_pi_pos.le, inv_pow]
  simp only [det_cueFunction, norm_mul, norm_pow, norm_real, norm_prod, mul_pow, ← prod_pow,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hc]

/-- The full-size CUE kernel determinant is the squared Vandermonde product:
`det [K(θᵢ, θⱼ)] = (2π) ^ (-n) ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`. -/
theorem det_cueKernel (θ : Fin n → ℝ) :
    det (Matrix.of fun i j ↦ cueKernel n (θ i) (θ j)) =
      (((2 * Real.pi) ^ n)⁻¹ * ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 :
        ℝ) := by
  simp_rw [cueKernel_def]
  -- `det_finiteRankKernel` casts through `RCLike.ofReal`, which is `Complex.ofReal` on `ℂ`.
  rw [det_finiteRankKernel, norm_det_cueFunction_sq, RCLike.ofReal_eq_complex_ofReal]

/-- **The CUE eigenangle density is determinantal**: the determinantal density of the normalized
characters `φₖ`, `k < n`, is `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`. By Weyl's integration
formula (`TauCeti.haarProb_unitaryGroup_eq_map`) this is the density of the eigenangles of a Haar
unitary matrix on `[0, 2π) ^ n`. -/
theorem determinantalDensity_cueFunction (θ : Fin n → ℝ) :
    determinantalDensity (fun k : Fin n ↦ cueFunction k) θ =
      ((2 * Real.pi) ^ n * n !)⁻¹ *
        ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2 := by
  rw [determinantalDensity_def, norm_det_cueFunction_sq, Fintype.card_fin, mul_inv]
  ring

/-- **The normalization of the CUE eigenangle density**:
`∫_{[0, 2π) ^ n} ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ = (2π) ^ n n!`. -/
theorem integral_prod_norm_exp_mul_I_sub_sq (n : ℕ) :
    ∫ θ : Fin n → ℝ, ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2
      ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) =
      (2 * Real.pi) ^ n * n ! := by
  have h := integral_norm_det_sq (fun k : Fin n ↦ memLp_two_cueFunction k)
    integral_cueFunction_mul_star
  simp_rw [norm_det_cueFunction_sq, integral_const_mul, Fintype.card_fin] at h
  have hπ : ((2 * Real.pi) ^ n : ℝ) ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  rw [inv_mul_eq_iff_eq_mul₀ hπ] at h
  exact h

/-- **The normalization of the CUE eigenangle density**, as a Lebesgue integral:
`∫_{[0, 2π) ^ n} ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|² dθ = (2π) ^ n n!`. -/
theorem lintegral_prod_norm_exp_mul_I_sub_sq (n : ℕ) :
    ∫⁻ θ : Fin n → ℝ, ENNReal.ofReal
        (∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2)
      ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) =
      ENNReal.ofReal ((2 * Real.pi) ^ n * n !) := by
  rw [← integral_prod_norm_exp_mul_I_sub_sq n, ofReal_integral_eq_lintegral_ofReal ?_
    (.of_forall fun θ ↦ by positivity)]
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_prod_norm_exp_mul_I_sub_sq n]
  positivity

/-- The determinantal ensemble of the normalized characters is a probability measure. -/
instance isProbabilityMeasure_determinantalEnsemble_cueFunction (n : ℕ) :
    IsProbabilityMeasure (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
      (fun k : Fin n ↦ cueFunction k)) :=
  isProbabilityMeasure_determinantalEnsemble (fun k : Fin n ↦ memLp_two_cueFunction k)
    integral_cueFunction_mul_star

/-- The determinantal ensemble of the normalized characters is Lebesgue measure on `[0, 2π) ^ n`
with density `((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`, the CUE eigenangle law of Weyl's
integration formula (`TauCeti.haarProb_unitaryGroup_eq_map`). -/
theorem determinantalEnsemble_cueFunction (n : ℕ) :
    determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k) =
      (Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))).withDensity fun θ ↦
        ENNReal.ofReal (((2 * Real.pi) ^ n * n !)⁻¹ *
          ∏ i : Fin n, ∏ j ∈ Ioi i, ‖exp (θ j * I) - exp (θ i * I)‖ ^ 2) := by
  rw [determinantalEnsemble_def]
  simp_rw [determinantalDensity_cueFunction]

/-- Under the CUE eigenangle density, almost every tuple has all its angles in `[0, 2π)`. -/
theorem ae_mem_Ico_determinantalEnsemble_cueFunction (n : ℕ) :
    ∀ᵐ θ ∂determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
      (fun k : Fin n ↦ cueFunction k), ∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [determinantalEnsemble_cueFunction]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.ae_pi_of_ae fun _ ↦ ae_restrict_mem measurableSet_Ico)

/-- **The CUE eigenangle density defines a determinantal point process**: under the density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`, the point measure `∑ⱼ δ_{θⱼ}` is a
determinantal point process with the CUE kernel, for Lebesgue measure on `[0, 2π)`. -/
theorem isDeterminantal_ofTuple_determinantalEnsemble_cueFunction (n : ℕ) :
    IsDeterminantal (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)) PointMeasure.ofTuple (cueKernel n)
      (volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
  have hk : cueKernel n = finiteRankKernel fun k : Fin n ↦ cueFunction k :=
    funext₂ (cueKernel_def n)
  rw [hk]
  exact isDeterminantal_determinantalEnsemble (fun k ↦ (continuous_cueFunction k).measurable)
    (fun k ↦ memLp_two_cueFunction k) integral_cueFunction_mul_star

/-- Over a window `B`, the Gram matrix of the normalized characters is the Toeplitz matrix of the
Fourier coefficients of the indicator of `B ∩ [0, 2π)`. -/
private theorem setIntegral_cueFunction_mul_star (B : Set ℝ) (j k : Fin n) :
    ∫ θ in B, cueFunction j θ * star (cueFunction k θ)
        ∂volume.restrict (Set.Ico 0 (2 * Real.pi)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in B ∩ Set.Ico 0 (2 * Real.pi), exp (((j : ℤ) - k : ℤ) * θ * I) := by
  simp only [RCLike.star_def, cueFunction_mul_conj_self,
    Measure.restrict_restrict' measurableSet_Ico]
  rw [integral_const_mul]

/-- **The count generating function of the CUE is a Toeplitz determinant**: for the number
`N(B)` of eigenangles in the window `B`, `E z ^ N(B) = det (δⱼₖ + (z - 1) Tⱼₖ)` with
`Tⱼₖ = (2π)⁻¹ ∫_{B ∩ [0, 2π)} e^{i(j-k)θ} dθ`. -/
theorem integral_pow_particleCount_determinantalEnsemble_cueFunction (n : ℕ) {B : Set ℝ}
    (hB : NullMeasurableSet B (volume.restrict (Set.Ico 0 (2 * Real.pi)))) (z : ℂ) :
    ∫ θ, z ^ particleCount θ B ∂determinantalEnsemble
        (volume.restrict (Set.Ico 0 (2 * Real.pi))) (fun k : Fin n ↦ cueFunction k) =
      det (1 + (z - 1) • Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in B ∩ Set.Ico 0 (2 * Real.pi), exp (((j : ℤ) - k : ℤ) * θ * I)) := by
  rw [integral_pow_particleCount_determinantalEnsemble
    (fun k : Fin n ↦ memLp_two_cueFunction k) integral_cueFunction_mul_star hB]
  simp_rw [setIntegral_cueFunction_mul_star]

/-- **Gap probabilities of the CUE are Toeplitz determinants**: no eigenangle lies in the window
`B` with probability `det (δⱼₖ - (2π)⁻¹ ∫_{B ∩ [0, 2π)} e^{i(j-k)θ} dθ)`. -/
theorem measureReal_determinantalEnsemble_cueFunction_particleCount_eq_zero (n : ℕ)
    {B : Set ℝ} (hB : NullMeasurableSet B (volume.restrict (Set.Ico 0 (2 * Real.pi)))) :
    (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)).real {θ | particleCount θ B = 0} =
      RCLike.re (det (1 - Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in B ∩ Set.Ico 0 (2 * Real.pi), exp (((j : ℤ) - k : ℤ) * θ * I))) := by
  rw [measureReal_determinantalEnsemble_particleCount_eq_zero
    (fun k : Fin n ↦ memLp_two_cueFunction k) integral_cueFunction_mul_star hB]
  simp_rw [setIntegral_cueFunction_mul_star]

end TauCeti.Probability
