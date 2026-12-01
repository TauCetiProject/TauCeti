/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Ricci.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite ambient stability energies in Euclidean space

The standard Euclidean metric has vanishing Ricci curvature. Consequently, the Dirichlet
energy minus the normal Ricci term in the ambient stability inequality equals the Dirichlet
energy alone.
-/

public section

open Bundle CovariantDerivative MeasureTheory TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [MeasurableSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F} {μ : Measure M} {ζ : F → ℝ}

local notation "cov" => leviCivitaConnection 𝓘(ℝ, F) F
local notation "G" => (fun x : M ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2)
/-- Euclidean ambient Ricci curvature vanishes, leaving the Dirichlet energy. -/
theorem ambientTestDirichletSubRicci_euclidean :
    ambientTestDirichletSubRicci (I := I) cov f μ ζ = ∫ x, G x ∂μ := by
  have hRic (x : M) : normalRicciTrace cov (I := I) f x = 0 := by
    rw [normalRicciTrace_eq_sum cov (stdOrthonormalBasis ℝ (orthogonalNormalSpace I 𝓘(ℝ, F) f x))]
    simp only [ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
      Finset.sum_const_zero]
  simp only [ambientTestDirichletSubRicci_def, hRic, zero_mul, integral_zero, sub_zero]

local notation "K" => (fun x : M ↦
  immersionSecondFundamentalFormNormSq (I := I) cov f x * ζ (f x) ^ 2)
local notation "W" w => (fun x : M ↦ ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2)

/-- When all three energies of a Euclidean ambient test are finite and the weight is positive
along the immersion, the weighted strict stability inequality is an ordinary real inequality. -/
theorem ambientTest_strictStability_inequality_iff_integral {w : C(F, ℝ≥0)} (d : ℝ≥0)
    (hw_pos : ∀ x, 0 < w (f x))
    (hg : Integrable G μ) (hk : Integrable K μ) (hw : Integrable (W w) μ) :
    ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
        (d : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) ≤
      (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal) ↔
    (d : ℝ) * ((∫ x, G x ∂μ) + ∫ x, (W w) x ∂μ) ≤
      (∫ x, G x ∂μ) - ∫ x, K x ∂μ := by
  have hk0 : 0 ≤ᵐ[μ] K := .of_forall fun _ ↦
    mul_nonneg immersionSecondFundamentalFormNormSq_nonneg (sq_nonneg _)
  have hG0 : 0 ≤ ∫ x, G x ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hW0 : 0 ≤ ∫ x, (W w) x ∂μ := integral_nonneg fun _ ↦ by positivity
  have hD0 := mul_nonneg d.coe_nonneg (add_nonneg hG0 hW0)
  rw [ambientTestDirichletSubRicci_euclidean, ambientTestWeightedEnergy_eq_ofReal_integral_add
      hw_pos hg hw, ambientTestSecondFundamentalEnergy_def,
    ← ofReal_integral_eq_lintegral_ofReal hk hk0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul d.coe_nonneg, ← ENNReal.ofReal_add (integral_nonneg_of_ae hk0) hD0,
    EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg (integral_nonneg_of_ae hk0) hD0),
    EReal.coe_le_coe_iff]
  exact le_sub_iff_add_le'.symm

end TauCeti
