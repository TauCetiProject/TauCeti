/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Divergence of a field of Sobolev functions

The trace of the weak gradient matrix defines a bounded linear map from componentwise
W¹ᵖ to Lᵖ. For p = 2 its pairing with a pressure is the integral of the pressure times
the sum of the diagonal derivatives.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.W1p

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
  filter_upwards [ae_all_iff.2 fun i ↦
    coeFn_directionalGradientL (EuclideanSpace.basisFun ι ℝ i) (v i)] with x hx
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, EuclideanSpace.basisFun_inner]

/-- Pairing a pressure with the divergence in L² gives the integral of their product. -/
theorem inner_divergenceL (v : ι → W1p μ Ω 2)
    (f : Lp ℝ 2 (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    ⟪f, divergenceL v⟫ = ∫ x in Ω, (∑ i, gradient (v i) x i) * f x ∂μ := by
  rw [L2.inner_eq_integral_mul (coeFn_divergenceL v)]
  simp only [mul_comm]

end TauCeti.W1p
