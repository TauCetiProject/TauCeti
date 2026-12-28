/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.EnergyForm
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Divergence of a field of Sobolev functions

The trace of the gradient matrix defines a bounded map from componentwise W¹ᵖ to Lᵖ.
For zero-boundary velocities the L² norm of the divergence is bounded by the gradient
seminorm with constant one, independently of the dimension. This is the continuity
bound for the pressure term in the Stokes equations.

The pointwise trace bound would cost the square root of the dimension. Instead,
`TauCeti.W1p.setIntegral_inner_gradient_mul_inner_gradient_comm` interchanges the
derivative directions in the integrated products of diagonal entries.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.W1p

open PDE

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Divergence as a continuous linear map on fields with components in W¹ᵖ. -/
def divergenceL : (ι → W1p μ Ω p) →L[ℝ] Lp ℝ p (μ.restrict Ω) :=
  ∑ i, (directionalGradientL (EuclideanSpace.basisFun ι ℝ i)).comp
    (ContinuousLinearMap.proj i)

/-- The divergence is the sum of the diagonal directional derivatives in Lᵖ. -/
theorem divergenceL_apply (v : ι → W1p μ Ω p) :
    divergenceL v = ∑ i, directionalGradientL (EuclideanSpace.basisFun ι ℝ i) (v i) := by
  simp [divergenceL]

/-- Almost everywhere the divergence is the trace of the gradient matrix. -/
theorem coeFn_divergenceL (v : ι → W1p μ Ω p) :
    ⇑(divergenceL v) =ᵐ[μ.restrict Ω] fun x ↦ ∑ i, gradient (v i) x i := by
  rw [divergenceL_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun i ↦ gradMatrix_ae_eq_directionalGradientL v (i, i)]
    with x hx
  exact Finset.sum_congr rfl fun i _ ↦ by simpa only [gradMatrix_apply] using (hx i).symm

/-- Pairing a pressure with the divergence in L² gives the integral of their product. -/
theorem inner_divergenceL (v : ι → W1p μ Ω 2)
    (f : Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    ⟪f, divergenceL v⟫ = ∫ x in Ω, (∑ i, gradient (v i) x i) * f x ∂μ := by
  rw [L2.inner_eq_integral_mul (coeFn_divergenceL v)]
  simp only [mul_comm]

/-- The squared L² norms of the entries of the gradient matrix sum to the squared
gradient seminorm of the field. -/
theorem sum_norm_directionalGradientL_sq {κ : Type*} [Fintype κ]
    (v : κ → W1p μ Ω 2) :
    ∑ i, ∑ j, ‖directionalGradientL (EuclideanSpace.basisFun ι ℝ j) (v i)‖ ^ 2 =
      ∑ i, ‖gradient (v i)‖ ^ 2 := by
  rw [← setIntegral_sum_sq_gradMatrix v, integral_finsetSum, Fintype.sum_prod_type]
  · simp only [sq, setIntegral_gradMatrix_mul_gradMatrix, real_inner_self_eq_norm_mul_norm]
  · intro q _
    simp only [sq]
    exact integrableOn_gradMatrix_mul_gradMatrix v v q q

/-- **Divergence bound for zero-boundary fields.** On any open set, the H¹ seminorm
of a field in H¹₀ bounds the L² norm of its divergence with constant one. -/
theorem norm_divergenceL_le {v : ι → W1p μ Ω 2} (hv : ∀ i, v i ∈ w1p0Submodule μ Ω 2) :
    ‖divergenceL v‖ ≤ √(∑ i, ‖gradient (v i)‖ ^ 2) := by
  let D (i j : ι) := directionalGradientL (EuclideanSpace.basisFun ι ℝ j) (v i)
  have hcomm (i j : ι) : ⟪D i i, D j j⟫ = ⟪D i j, D j i⟫ := by
    rw [← setIntegral_gradMatrix_mul_gradMatrix v v (i, i) (j, j),
      ← setIntegral_gradMatrix_mul_gradMatrix v v (i, j) (j, i)]
    simpa only [gradMatrix_apply, EuclideanSpace.inner_basisFun_real] using
      setIntegral_inner_gradient_mul_inner_gradient_comm (v i) (hv j)
        (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)
  apply Real.le_sqrt_of_sq_le
  rw [← sum_norm_directionalGradientL_sq v, ← real_inner_self_eq_norm_sq, divergenceL_apply,
    sum_inner]
  calc
    _ = ∑ i, ∑ j, ⟪D i j, D j i⟫ := by
      simp only [inner_sum, ← hcomm, D]
    _ ≤ ∑ i, ∑ j, (‖D i j‖ ^ 2 + ‖D j i‖ ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine (real_inner_le_norm _ _).trans ((le_div_iff₀' (by norm_num)).mpr ?_)
      rw [← mul_assoc]
      exact two_mul_le_add_sq _ _
    _ = ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ ‖D j i‖ ^ 2)]
      exact add_self_div_two _

end TauCeti.W1p
