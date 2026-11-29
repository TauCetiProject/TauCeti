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
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite ambient stability energies in Euclidean space

When the curvature, Dirichlet and weighted mass integrands are integrable, the ambient
inequalities with extended-real terms can be expressed using ordinary real integrals.
The normal Ricci trace vanishes for the standard Euclidean metric.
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
local notation "K" =>
  (fun x : M ↦ immersionSecondFundamentalFormNormSq (I := I) cov f x * ζ (f x) ^ 2)

/-- Euclidean ambient Ricci curvature vanishes, leaving the Dirichlet energy. -/
theorem ambientTestDirichletSubRicci_euclidean :
    ambientTestDirichletSubRicci (I := I) cov f μ ζ = ∫ x, G x ∂μ := by
  have hRic (x : M) : normalRicciTrace cov (I := I) f x = 0 := by
    rw [normalRicciTrace_eq_sum cov (stdOrthonormalBasis ℝ (orthogonalNormalSpace I 𝓘(ℝ, F) f x))]
    simp only [ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
      Finset.sum_const_zero]
  simp only [ambientTestDirichletSubRicci_def, hRic, zero_mul, integral_zero, sub_zero]

/-- An integrable second-fundamental-form contribution has its ordinary real integral as energy. -/
theorem coe_ambientTestSecondFundamentalEnergy_eq_integral (hK : Integrable K μ) :
    (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) = (↑(∫ x, K x ∂μ) : EReal) := by
  have hnn : 0 ≤ᵐ[μ] K := .of_forall fun x ↦
    mul_nonneg
      (show 0 ≤ immersionSecondFundamentalFormNormSq (I := I) cov f x from
        immersionSecondFundamentalFormNormSq_nonneg) (sq_nonneg _)
  rw [ambientTestSecondFundamentalEnergy_def, ← ofReal_integral_eq_lintegral_ofReal hK hnn,
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hnn)]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Under integrability and positivity of the weight along the immersion, the weighted energy
is the sum of the real gradient and weighted mass integrals. -/
theorem ambientTestWeightedEnergy_eq_ofReal_integral_add {w : C(F, ℝ≥0)}
    (hw : ∀ x, 0 < w (f x))
    (hG : Integrable G μ)
    (hW : Integrable (fun x ↦ ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2) μ) :
    ambientTestWeightedEnergy I f μ w ζ =
      ENNReal.ofReal ((∫ x, G x ∂μ) + ∫ x, ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2 ∂μ) := by
  have hnn : 0 ≤ᵐ[μ] (fun x ↦ G x + ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2) :=
    .of_forall fun x ↦ add_nonneg (sq_nonneg _) (by positivity)
  have hfinite := ofReal_integral_eq_lintegral_ofReal (hG.add hW) hnn
  simp only [Pi.add_apply] at hfinite
  rw [ambientTestWeightedEnergy_def, ← integral_add hG hW, hfinite]
  apply lintegral_congr
  intro x
  have hp : 0 < (w (f x) : ℝ) := hw x
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (pow_pos hp 2), ENNReal.ofReal_pow hp.le]
  simp only [ENNReal.ofReal_coe_nnreal, ENNReal.inv_pow]

end TauCeti
