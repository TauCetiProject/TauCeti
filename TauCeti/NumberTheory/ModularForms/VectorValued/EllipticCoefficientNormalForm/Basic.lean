/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.RotationEquivariant
public import TauCeti.Analysis.Complex.UpperHalfPlane.Elliptic.WeightGauge

/-!
# Local coefficient normal forms at elliptic points
At an elliptic fixed point the weight gauge turns the local automorphy law into rotation
equivariance. The resulting Taylor coefficients satisfy the corresponding eigenvalue relation
on a positive disc.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.1 (p. 4) and §2.3, Lemma 2.1, equations (13)–(14) (pp. 6–7).
-/
public section
open scoped BigOperators MatrixGroups UpperHalfPlane
namespace TauCeti.EllipticCoefficientNormalForm
open Filter Topology _root_.UpperHalfPlane RotationEquivariant
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A locally analytic automorphic function has an equivariant gauge on a positive disk.
Its Taylor coefficients satisfy the weight-corrected coefficient relation and sum normally on
a positive disk. -/
theorem exists_coefficientRelation_and_hasFPowerSeriesOnBall_of_analyticAt_automorphic
    [CompleteSpace V] {k : ℤ}
    (γ : SL(2, ℝ)) (τ₀ : ℍ) (ρ : V →L[ℂ] V) (F : ℍ → V)
    (hfix : γ • τ₀ = τ₀)
    (hAnalytic : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ))
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (ellipticWeightGauge τ₀ k F) (Metric.ball 0 r) ∧
      Set.EqOn
        (fun t ↦ ellipticWeightGauge τ₀ k F
          ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t))
        (fun t ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
          ρ (ellipticWeightGauge τ₀ k F t)) (Metric.ball 0 r) ∧
      CoefficientRelation ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2)
        (Complex.taylorCoeff (ellipticWeightGauge τ₀ k F) 0) ∧
      HasFPowerSeriesOnBall (ellipticWeightGauge τ₀ k F)
        (mkPiRingSeries ℂ (Complex.taylorCoeff (ellipticWeightGauge τ₀ k F) 0)) 0
          (ENNReal.ofReal r) ∧
      ∀ {z : ℂ}, z ∈ Metric.eball 0 (ENNReal.ofReal r) →
        Summable fun n : ℕ ↦ ‖z ^ n • Complex.taylorCoeff (ellipticWeightGauge τ₀ k F) 0 n‖ := by
  have hHa : AnalyticAt ℂ (ellipticWeightGauge τ₀ k F) 0 :=
    analyticAt_ellipticWeightGauge τ₀ (by simp)
      (by simpa only [discCoordinateInv_zero] using hAnalytic)
  have hHeq : ∀ᶠ t in 𝓝 0, ellipticWeightGauge τ₀ k F
      ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
          (ellipticWeightGauge τ₀ k F t) := by
    simpa only [ContinuousLinearMap.coe_coe, _root_.smul_apply] using
      (ellipticWeightGauge_eventually_equivariant γ τ₀ ρ.toLinearMap F hfix
        (by simpa only [ContinuousLinearMap.coe_coe] using hF))
  obtain ⟨r, hr, -, hd, he, hc, hp, hs⟩ :=
    exists_coefficientRelation_and_hasFPowerSeriesOnBall_of_analyticAt Filter.univ_mem hHa hHeq
  exact ⟨r, hr, hd, by simpa only [_root_.smul_apply] using he, hc, hp, hs⟩
end TauCeti.EllipticCoefficientNormalForm
