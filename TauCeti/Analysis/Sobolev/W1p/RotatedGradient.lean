/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# Orthogonality of a gradient and a rotated zero-trace gradient

On an open subset `Ω` of the complex plane, with any additive Haar measure, the weak gradient of any
`u ∈ W^{1,2}(Ω)` is `L²`-orthogonal to the weak gradient of a zero-trace `v ∈ W^{1,2}_0(Ω)` rotated
by `I` (`TauCeti.W1p.inner_gradient_compLpL_I_smul_gradient_eq_zero`). For a test function `v` this
is the commutation of the mixed partial derivatives `∂₁∂₂ v = ∂₂∂₁ v` after integration by parts,
and density extends it to all of `W^{1,2}_0(Ω)`. It is the cancellation behind the energy identity
`4 ‖(∇u + I ∇v) / 2‖² = ‖∇u‖² + ‖∇v‖²` of the Cauchy–Riemann operator with zero imaginary trace.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti

variable {Ω : Opens ℂ} {mu : Measure ℂ} [mu.IsAddHaarMeasure]

private theorem real_inner_I_smul (z w : ℂ) :
    ⟪z, (Complex.I • ContinuousLinearMap.id ℝ ℂ) w⟫_ℝ =
      ⟪z, Complex.I⟫_ℝ * ⟪w, 1⟫_ℝ - ⟪z, 1⟫_ℝ * ⟪w, Complex.I⟫_ℝ := by
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ← Complex.inner_one_smul_I_sub_inner_I_smul_one, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private theorem inner_gradient_compLpL_I_smul_gradient_test (u : W1p mu Ω 2)
    (φ : 𝓓(Ω, ℝ)) :
    ⟪W1p.gradient u, (Complex.I • ContinuousLinearMap.id ℝ ℂ).compLpL 2
      (mu.restrict (Ω : Set ℂ)) (W1p.gradient (W1p.ofTestFunctionₗ mu Ω 2 φ))⟫_ℝ = 0 := by
  let v := W1p.ofTestFunctionₗ mu Ω 2 φ
  let ρ : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hpair (a b : ℂ) : Integrable
      (fun z ↦ ⟪W1p.gradient u z, a⟫_ℝ * ⟪W1p.gradient v z, b⟫_ℝ)
        (mu.restrict (Ω : Set ℂ)) := by
    have h := ((innerSL ℝ a).comp_memLp (W1p.gradient u)).integrable_mul
      ((innerSL ℝ b).comp_memLp (W1p.gradient v))
    convert h using 1
    funext z
    -- Unbundle the pointwise product of the two composed scalar functions.
    change _ = ⟪a, W1p.gradient u z⟫_ℝ * ⟪b, W1p.gradient v z⟫_ℝ
    rw [real_inner_comm a, real_inner_comm b]
  have htest (a b : ℂ) :
      ∫ z in Ω, ⟪W1p.gradient u z, a⟫_ℝ * ⟪W1p.gradient v z, b⟫_ℝ ∂mu =
        -(∫ z in Ω, lineDeriv ℝ (TestFunction.lineDerivCLM ℝ (k := ⊤) b φ) z a *
          W1p.value u z ∂mu) := by
    let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (k := ⊤) b φ
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
      (ψ.contDiff.of_le (by simp) : ContDiff ℝ 1 ψ) one_ne_zero
    have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤) u
      hK ψ.hasCompactSupport ψ.tsupport_subset a
    rw [hibp, neg_neg]
    apply integral_congr_ae
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with z hz
    have hgrad : W1p.gradient v z = ∇ (φ : ℂ → ℝ) z := by
      simpa only [v, W1p.gradient_ofTestFunctionₗ] using hz
    rw [hgrad, TestFunction.lineDerivCLM_apply_of_le le_top, TestFunction.lineDeriv_eq_fderiv,
      ← inner_gradient_left, mul_comm]
    exact le_top
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z in Ω, ⟪W1p.gradient u z, ρ (W1p.gradient v z)⟫_ℝ ∂mu := by
      apply integral_congr_ae
      filter_upwards [ρ.coeFn_compLpL (W1p.gradient v)] with z hz
      rw [hz]
    _ = (∫ z in Ω, ⟪W1p.gradient u z, Complex.I⟫_ℝ * ⟪W1p.gradient v z, 1⟫_ℝ ∂mu) -
        ∫ z in Ω, ⟪W1p.gradient u z, 1⟫_ℝ * ⟪W1p.gradient v z, Complex.I⟫_ℝ ∂mu := by
      simp_rw [ρ, real_inner_I_smul]
      exact integral_sub (hpair Complex.I 1) (hpair 1 Complex.I)
    _ = 0 := by
      rw [htest, htest]
      exact sub_eq_zero.mpr (congrArg (fun g : ℂ → ℝ ↦ - ∫ z in Ω, g z * W1p.value u z ∂mu)
        (funext fun z ↦ by
          simpa only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] using
            TestFunction.lineDeriv_lineDerivOp_comm φ (1 : ℂ) Complex.I z))

/-- On an open subset of the complex plane, for an additive Haar measure, the weak gradient of
`u ∈ W^{1,2}(Ω)` is `L²`-orthogonal to the weak gradient of a zero-trace `v ∈ W^{1,2}_0(Ω)`
rotated by `I`. -/
theorem W1p.inner_gradient_compLpL_I_smul_gradient_eq_zero (u : W1p mu Ω 2)
    (v : W1p0 mu Ω 2) :
    ⟪W1p.gradient u, (Complex.I • ContinuousLinearMap.id ℝ ℂ).compLpL 2
      (mu.restrict (Ω : Set ℂ)) (W1p.gradient (v : W1p mu Ω 2))⟫_ℝ = 0 := by
  let ρ := (Complex.I • ContinuousLinearMap.id ℝ ℂ).compLpL 2 (mu.restrict (Ω : Set ℂ))
  have hcont : Continuous (fun w : W1p mu Ω 2 ↦ ⟪W1p.gradient u, ρ (W1p.gradientL w)⟫_ℝ) :=
    continuous_const.inner (ρ.continuous.comp W1p.gradientL.continuous)
  have hclosed : IsClosed {w : W1p mu Ω 2 | ⟪W1p.gradient u, ρ (W1p.gradientL w)⟫_ℝ = 0} :=
    isClosed_eq hcont continuous_const
  simpa only [ρ, Set.mem_ofPred_eq, W1p.gradientL_apply] using
    w1p0Submodule_subset_of_isClosed hclosed
      (fun φ ↦ by simpa only [ρ, Set.mem_ofPred_eq, W1p.gradientL_apply] using
        inner_gradient_compLpL_I_smul_gradient_test u φ) v.property

end TauCeti
