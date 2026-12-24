/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Bochner.Gaussian.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import TauCeti.Analysis.Bochner.Gaussian.Measure
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.PositiveDefinite.CompletelyMonotone
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-!
# Gaussian, Laplace and inverse multiquadric kernels

On `ℝᵈ`, written `EuclideanSpace ℝ (Fin d)`, this file defines three translation-invariant
kernels of kernel methods in statistics and machine learning:

* the Gaussian kernel `gaussianKernel σ x y = exp (-‖x - y‖² / (2σ²))`;
* the Laplace kernel `laplaceKernel σ x y = exp (-‖x - y‖ / σ)`;
* the inverse multiquadric kernel `imqKernel c β x y = (c² + ‖x - y‖²) ^ (-β)`.

In the parameter ranges of the literature, `σ ≠ 0` for the Gaussian kernel, `σ > 0` for the
Laplace kernel, and `c ≠ 0` and `β > 0` for the inverse multiquadric kernel, all three are scale
mixtures `∫ exp (-t ‖x - y‖²) dρ(t)` of Gaussians, which is how one proves that they are positive
semidefinite and characteristic (Wendland, Theorems 7.13–7.15). This file does not prove these
facts for the Laplace kernel, nor that the inverse multiquadric kernel is characteristic. It proves
the positive semidefiniteness of the Gaussian kernel, for every `σ`, as the real part of the complex
Gaussian kernel of `TauCeti.posSemidef_cexp_neg_mul_sq_norm`, its strict positive definiteness for
`σ ≠ 0`, from `TauCeti.posDef_exp_neg_mul_sq_norm`, and the strict positive definiteness of the
inverse multiquadric kernel for `c ≠ 0` and `β > 0`, from the complete monotonicity of
`t ↦ (c² + t) ^ (-β)`, and records the elementary properties of all three kernels.
It also proves that the Gaussian kernels `exp (-c ‖x - y‖²)` with `c > 0` are characteristic, on
every second-countable real inner product space and not only on `ℝᵈ`: their mean embeddings are
injective on finite Borel measures (`TauCeti.kernelMeanEmbedding_exp_neg_mul_sq_norm_inj`).

The definitions accept every parameter value, and outside these ranges they are other kernels.
For `σ = 0`, `x / 0 = 0` makes the Gaussian and Laplace kernels the constant kernel `1`. For
`β = 0` the inverse multiquadric kernel is the constant kernel `1`. For `d ≥ 1` the following are
not positive semidefinite: the Laplace kernel `exp (‖x - y‖ / |σ|)` for `σ < 0`; the multiquadric
kernel `(c² + ‖x - y‖²) ^ |β|`, which is `imqKernel c β` for `β < 0`; and `imqKernel 0 β` for
`β > 0`, which vanishes on the diagonal.

## Main definitions

* `TauCeti.gaussianKernel`, `TauCeti.laplaceKernel`, `TauCeti.imqKernel`: the three kernels.

## Main results

* `TauCeti.posSemidef_gaussianKernel`: the Gaussian kernel is positive semidefinite.
* `TauCeti.posDef_gaussianKernel`: for `σ ≠ 0` the Gaussian kernel is strictly positive definite.
* `TauCeti.posDef_imqKernel`: for `c ≠ 0` and `β > 0` the inverse multiquadric kernel is strictly
  positive definite.
* `TauCeti.integrable_kolmogorovFeature_exp_neg_mul_sq_norm` and
  `TauCeti.kernelMeanEmbedding_exp_neg_mul_sq_norm_inj` give integrability and injectivity of
  Gaussian mean embeddings for finite measures on second-countable real inner product spaces.
* `TauCeti.gaussianKernel_self`, `TauCeti.laplaceKernel_self`, `TauCeti.imqKernel_self`: the
  values on the diagonal.
* `TauCeti.gaussianKernel_comm`, `TauCeti.laplaceKernel_comm`, `TauCeti.imqKernel_comm`: the
  kernels are symmetric.
* `TauCeti.gaussianKernel_pos`, `TauCeti.gaussianKernel_le_one`, `TauCeti.laplaceKernel_pos`,
  `TauCeti.laplaceKernel_le_one`, `TauCeti.imqKernel_pos`: bounds on the values.
* `TauCeti.continuous_gaussianKernel`, `TauCeti.continuous_laplaceKernel`,
  `TauCeti.continuous_imqKernel`: the kernels are jointly continuous.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press (2005), Theorem 6.10,
  p. 74, and Theorems 7.13–7.15, pp. 93–95.
-/

public section

namespace TauCeti

variable {d : ℕ}

/-! ### The Gaussian kernel -/

/-- The Gaussian kernel `exp (-‖x - y‖² / (2σ²))` on `ℝᵈ` with bandwidth `σ`. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- The defining formula of `gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- The Gaussian kernel is `exp (-t ‖x - y‖²)` at the scale `t = (2σ²)⁻¹`. -/
theorem gaussianKernel_eq_exp_neg_mul (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-((2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ 2)) := by
  rw [gaussianKernel_def, neg_div, div_eq_inv_mul]

/-- The Gaussian kernel is `1` on the diagonal. -/
@[simp]
theorem gaussianKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : gaussianKernel σ x x = 1 := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel is symmetric. -/
theorem gaussianKernel_comm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]

/-- The Gaussian kernel is positive. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- The Gaussian kernel is at most `1`. -/
theorem gaussianKernel_le_one (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y ≤ 1 := by
  rw [gaussianKernel_eq_exp_neg_mul, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The Gaussian kernel depends on the bandwidth `σ` only through `σ²`. -/
@[simp]
theorem gaussianKernel_neg (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel (-σ) x y = gaussianKernel σ x y := by
  simp [gaussianKernel_def]

/-- At bandwidth `0` the formula of the Gaussian kernel gives the constant kernel `1`, since
`-‖x - y‖² / 0 = 0` in Lean's division. -/
@[simp]
theorem gaussianKernel_zero (x y : EuclideanSpace ℝ (Fin d)) : gaussianKernel 0 x y = 1 := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel takes the value `1` exactly on the diagonal, or everywhere when
`σ = 0`. -/
@[simp]
theorem gaussianKernel_eq_one_iff {σ : ℝ} {x y : EuclideanSpace ℝ (Fin d)} :
    gaussianKernel σ x y = 1 ↔ σ = 0 ∨ x = y := by
  simp [gaussianKernel_eq_exp_neg_mul, sub_eq_zero]

/-- Off the diagonal, the Gaussian kernel with `σ ≠ 0` is less than `1`. -/
theorem gaussianKernel_lt_one {σ : ℝ} (hσ : σ ≠ 0) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) : gaussianKernel σ x y < 1 :=
  (gaussianKernel_le_one σ x y).lt_of_ne fun h ↦ (gaussianKernel_eq_one_iff.1 h).elim hσ hxy

/-- The Gaussian kernel is jointly continuous. -/
theorem continuous_gaussianKernel (σ : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ p.1 p.2 := by
  simp only [gaussianKernel_def]
  fun_prop

/-- **The Gaussian kernel is positive semidefinite** (Wendland, Theorem 6.10). For `σ = 0` it is
the constant kernel `1`. -/
theorem posSemidef_gaussianKernel (σ : ℝ) : Matrix.PosSemidef (gaussianKernel (d := d) σ) := by
  have h := posSemidef_exp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2))
  refine (congrArg Matrix.PosSemidef ?_).mp h
  ext x y
  exact (gaussianKernel_eq_exp_neg_mul σ x y).symm

/-- **The Gaussian kernel is strictly positive definite** for `σ ≠ 0` (Wendland, Theorem 6.10).
For `σ = 0` it is the constant kernel `1`, which is not strictly positive definite for `d ≥ 1`. -/
theorem posDef_gaussianKernel {σ : ℝ} (hσ : σ ≠ 0) : Matrix.PosDef (gaussianKernel (d := d) σ) := by
  simpa only [← gaussianKernel_eq_exp_neg_mul] using posDef_exp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (inv_pos.2 (by positivity : (0 : ℝ) < 2 * σ ^ 2))

section MeanEmbedding

open MeasureTheory

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] {c : ℝ}

/-- For `c ≥ 0`, the canonical feature map of `exp (-c ‖x - y‖²)` is integrable for every
finite measure. -/
theorem integrable_kolmogorovFeature_exp_neg_mul_sq_norm [OpensMeasurableSpace E]
    (hc : 0 ≤ c) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (posSemidef_exp_neg_mul_sq_norm (V := E) hc).kolmogorovFeature μ :=
  Matrix.PosSemidef.integrable_kolmogorovFeature_of_le _ (by fun_prop) (C := 1) (by simp) μ

/-- For `c > 0`, the Gaussian kernel `exp (-c ‖x - y‖²)` has an injective mean embedding on
finite Borel measures. -/
theorem kernelMeanEmbedding_exp_neg_mul_sq_norm_inj [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hc : 0 < c) :
    (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).kernelMeanEmbedding μ =
      (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).kernelMeanEmbedding ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  refine Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq hc (.of_forall fun x ↦ ?_)
  rw [← Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _
      (integrable_kolmogorovFeature_exp_neg_mul_sq_norm hc.le μ), h,
    Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _
      (integrable_kolmogorovFeature_exp_neg_mul_sq_norm hc.le ν)]

end MeanEmbedding

/-! ### The Laplace kernel -/

/-- The Laplace kernel `exp (-‖x - y‖ / σ)` on `ℝᵈ` with bandwidth `σ`. It is the Laplace kernel of
the literature for `σ > 0`; for `σ = 0` it is the constant `1`. -/
noncomputable def laplaceKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ / σ)

/-- The defining formula of `laplaceKernel`. -/
theorem laplaceKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ) := (rfl)

/-- The Laplace kernel is `1` on the diagonal. -/
@[simp]
theorem laplaceKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : laplaceKernel σ x x = 1 := by
  simp [laplaceKernel_def]

/-- The Laplace kernel is symmetric. -/
theorem laplaceKernel_comm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y = laplaceKernel σ y x := by
  rw [laplaceKernel_def, laplaceKernel_def, norm_sub_rev]

/-- The Laplace kernel is positive. -/
theorem laplaceKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 < laplaceKernel σ x y :=
  Real.exp_pos _

/-- For a nonnegative bandwidth, the Laplace kernel is at most `1`. -/
theorem laplaceKernel_le_one {σ : ℝ} (hσ : 0 ≤ σ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y ≤ 1 := by
  rw [laplaceKernel_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  positivity

/-- The Laplace kernel is jointly continuous. -/
theorem continuous_laplaceKernel (σ : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      laplaceKernel σ p.1 p.2 := by
  simp only [laplaceKernel_def]
  fun_prop

/-! ### The inverse multiquadric kernel -/

/-- The inverse multiquadric kernel `(c² + ‖x - y‖²) ^ (-β)` on `ℝᵈ`. It is the inverse
multiquadric kernel of the literature for `c ≠ 0` and `β > 0`; for `β < 0` it is the multiquadric
kernel, and for `β = 0` the constant `1`. -/
noncomputable def imqKernel (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c ^ 2 + ‖x - y‖ ^ 2) ^ (-β)

/-- The defining formula of `imqKernel`. -/
theorem imqKernel_def (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = (c ^ 2 + ‖x - y‖ ^ 2) ^ (-β) := (rfl)

/-- The inverse multiquadric kernel is `(c²) ^ (-β)` on the diagonal. -/
@[simp]
theorem imqKernel_self (c β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x x = (c ^ 2) ^ (-β) := by
  simp [imqKernel_def]

/-- The inverse multiquadric kernel is symmetric. -/
theorem imqKernel_comm (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = imqKernel c β y x := by
  rw [imqKernel_def, imqKernel_def, norm_sub_rev]

/-- For `c ≠ 0`, the inverse multiquadric kernel is positive. -/
theorem imqKernel_pos {c : ℝ} (hc : c ≠ 0) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < imqKernel c β x y :=
  Real.rpow_pos_of_pos (by positivity) _

/-- For `c ≠ 0`, the inverse multiquadric kernel is jointly continuous. -/
theorem continuous_imqKernel {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      imqKernel c β p.1 p.2 := by
  simp only [imqKernel_def]
  exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)

/-- **The inverse multiquadric kernel is strictly positive definite** for `c ≠ 0` and `β > 0`
(Wendland, Theorem 7.15). For `β = 0` it is the constant kernel `1`, which is not strictly positive
definite for `d ≥ 1`, and `imqKernel 0 β` vanishes on the diagonal for `β ≠ 0`. -/
theorem posDef_imqKernel {c β : ℝ} (hc : c ≠ 0) (hβ : 0 < β) :
    Matrix.PosDef (imqKernel (d := d) c β) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hcm : IsContinuousCompletelyMonotoneOnIoi fun t ↦ (t + c ^ 2) ^ (-β) :=
    .of_isCompletelyMonotone
      ((isCompletelyMonotoneOnIoi_rpow_neg hβ.le).isCompletelyMonotone_comp_add_const hc2)
  have hne : (1 + c ^ 2) ^ (-β) ≠ (0 + c ^ 2) ^ (-β) :=
    (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (neg_neg_of_pos hβ)).ne
  simpa only [← imqKernel_def, add_comm] using
    hcm.posDef_sq_norm (V := EuclideanSpace ℝ (Fin d)) ⟨1, zero_le_one, hne⟩

end TauCeti
