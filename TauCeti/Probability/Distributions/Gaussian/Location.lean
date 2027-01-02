/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Kernel.Randomization

/-!
# Gaussian location kernels

`TauCeti.gaussianLocationKernel E σ` is the Gaussian location experiment on a finite-dimensional
real inner product space: at `θ`, it is the law of `θ + σ Z` for standard Gaussian noise `Z`.
On Euclidean space this is `multivariateGaussian θ (σ ^ 2 • 1)`, including at `σ = 0`. Its
coordinates are independent (`TauCeti.gaussianLocationKernel_eq_map_pi`), and the coordinate `j` has
the law `gaussianReal (θ j) (σ ^ 2).toNNReal` (`TauCeti.gaussianLocationKernel_map_eval`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

section LocationKernel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Gaussian location experiment** `θ ↦ N(θ, σ² I)` on a finite-dimensional real inner
product space: the law of `θ + σ Z` for a standard Gaussian `Z`. -/
def gaussianLocationKernel (σ : ℝ) : Kernel E E :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const E (stdGaussian E)).map
    (fun q ↦ q.1 + σ • q.2)

variable {E}

/-- The Gaussian location experiment at `θ` is the image of the standard Gaussian under
`z ↦ θ + σ • z`. -/
theorem gaussianLocationKernel_apply (σ : ℝ) (θ : E) :
    gaussianLocationKernel E σ θ = (stdGaussian E).map (fun z ↦ θ + σ • z) :=
  Kernel.map_id_prod_const_apply (stdGaussian E) _ (by fun_prop) θ

instance (σ : ℝ) : IsMarkovKernel (gaussianLocationKernel E σ) := by
  rw [gaussianLocationKernel]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The likelihood ratio of the Gaussian location experiment at `θ` relative to its law at
zero is `exp ((⟪y, θ⟫ - ‖θ‖² / 2) / σ²)` for nonzero noise level `σ`. -/
theorem gaussianLocationKernel_eq_withDensity {σ : ℝ} (hσ : σ ≠ 0) (θ : E) :
    gaussianLocationKernel E σ θ =
      (gaussianLocationKernel E σ 0).withDensity fun y ↦
        ENNReal.ofReal (Real.exp ((⟪y, θ⟫ - ‖θ‖ ^ 2 / 2) / σ ^ 2)) := by
  -- Translate the standard Gaussian by θ / σ before rescaling.
  have hmap : (fun z : E ↦ θ + σ • z) = (σ • ·) ∘ (· + σ⁻¹ • θ) := by
    funext z
    simp [smul_add, smul_inv_smul₀ hσ, add_comm]
  simp only [gaussianLocationKernel_apply, zero_add]
  rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop),
    Probability.map_add_right_stdGaussian_eq_withDensity,
    ← Measure.map_withDensity_comp (by fun_prop) (by fun_prop)]
  congr 2
  funext z
  simp only [Function.comp_apply, real_inner_smul_right, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  congr 2
  field_simp

/-- The sign of the noise level does not matter, since the standard Gaussian law is symmetric. -/
@[simp]
theorem gaussianLocationKernel_neg (σ : ℝ) :
    gaussianLocationKernel E (-σ) = gaussianLocationKernel E σ := by
  refine Kernel.ext fun θ ↦ ?_
  rw [gaussianLocationKernel_apply, gaussianLocationKernel_apply]
  conv_lhs => rw [← stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E)),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  simp

/-- The Gaussian location experiment depends on the noise level only through its absolute value. -/
@[simp]
theorem gaussianLocationKernel_abs (σ : ℝ) :
    gaussianLocationKernel E |σ| = gaussianLocationKernel E σ := by
  rcases abs_choice σ with h | h <;> simp [h]

/-- On `EuclideanSpace ℝ ι`, the Gaussian location experiment at `θ` is the multivariate Gaussian
law with mean `θ` and covariance matrix `σ² I`. -/
theorem gaussianLocationKernel_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (θ : EuclideanSpace ℝ ι) :
    gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ = multivariateGaussian θ (σ ^ 2 • 1) := by
  rw [gaussianLocationKernel_apply,
    EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian]

/-- On `EuclideanSpace ℝ ι`, the Gaussian location experiment at `θ` is the product of the laws
`N(θⱼ, σ²)`, transported to Euclidean space. -/
theorem gaussianLocationKernel_eq_map_pi {ι : Type*} [Fintype ι] (σ : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ =
      (Measure.pi fun j ↦ gaussianReal (θ j) (σ ^ 2).toNNReal).map (WithLp.toLp 2) := by
  classical
  rw [gaussianLocationKernel_eq_multivariateGaussian,
    ← Probability.multivariateGaussian_smul_one_eq_map_pi, Real.coe_toNNReal _ (sq_nonneg σ)]

/-- On `EuclideanSpace ℝ ι`, the coordinate `j` of `Y ~ N(θ, σ² I)` has the law `N(θⱼ, σ²)`. -/
theorem gaussianLocationKernel_map_eval {ι : Type*} [Fintype ι] (σ : ℝ)
    (θ : EuclideanSpace ℝ ι) (j : ι) :
    (gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ).map (fun y ↦ y j) =
      gaussianReal (θ j) (σ ^ 2).toNNReal := by
  classical
  rw [gaussianLocationKernel_eq_multivariateGaussian,
    (measurePreserving_eval_multivariateGaussian
      (Matrix.PosSemidef.one.smul (sq_nonneg σ))).map_eq]
  simp

end LocationKernel

end TauCeti
