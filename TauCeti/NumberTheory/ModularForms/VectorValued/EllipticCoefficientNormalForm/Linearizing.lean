/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.RotationEquivariant
public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Linearizing

/-!
# Elliptic coefficient normal forms in a linearizing coordinate

An analytic germ at the centre that is rotation-equivariant near the centre pulls back along the
inverse of a `Subgroup.LinearizingCoordinate` to a germ whose Taylor coefficients satisfy the
rotation eigenvalue relation.
-/

public noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane TauCeti.RotationEquivariant
open scoped MatrixGroups

namespace TauCeti.EllipticCoefficientNormalForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} {ε : ℝ} [Finite (stabilizer Γ z)]

/-- An analytic germ at the centre of the disc chart that is rotation-equivariant near the centre
remains holomorphic and equivariant on a positive disk in the linearizing coordinate. Its Taylor
coefficients satisfy the rotation relation and the series converges normally on that disk. -/
theorem exists_coefficientRelation_and_hasFPowerSeriesOnBall_linearizingCoordinate
    [CompleteSpace V] (ψ : Γ.LinearizingCoordinate z ε)
    (ζ : rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ) (A : V →L[ℂ] V) (H : ℂ → V)
    (hH : AnalyticAt ℂ H 0)
    (hEquiv : ∀ᶠ t in 𝓝 0, H (((ζ : ℂˣ) : ℂ) * t) = A (H t)) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ ψ.toEquiv.target ∧
      DifferentiableOn ℂ (fun u ↦ H (ψ.toEquiv.invFun u)) (Metric.ball 0 r) ∧
      Set.EqOn (fun u ↦ H (ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u)))
        (fun u ↦ A (H (ψ.toEquiv.invFun u))) (Metric.ball 0 r) ∧
      CoefficientRelation A ((ζ : ℂˣ) : ℂ)
        (Complex.taylorCoeff (fun u ↦ H (ψ.toEquiv.invFun u)) 0) ∧
      HasFPowerSeriesOnBall (fun u ↦ H (ψ.toEquiv.invFun u))
        (mkPiRingSeries ℂ (Complex.taylorCoeff (fun u ↦ H (ψ.toEquiv.invFun u)) 0))
        0 (ENNReal.ofReal r) ∧
      ∀ {u : ℂ}, u ∈ Metric.eball 0 (ENNReal.ofReal r) →
        Summable fun n : ℕ ↦
          ‖u ^ n • Complex.taylorCoeff (fun u ↦ H (ψ.toEquiv.invFun u)) 0 n‖ := by
  have hr₀ : 0 < Real.tanh (ε / 2) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono (half_pos ψ.ε_pos)
  have hinv0 : ψ.toEquiv.invFun 0 = 0 := by
    have h := ψ.toEquiv.left_inv' (by rw [ψ.toEquiv_source]; exact mem_ball_self hr₀)
    rwa [ψ.map_zero] at h
  have htarget : ψ.toEquiv.target ∈ 𝓝 (0 : ℂ) := ψ.isOpen_target.mem_nhds ψ.zero_mem_target
  have hinv : AnalyticAt ℂ ψ.toEquiv.invFun 0 :=
    ψ.differentiableOn_invFun.analyticAt htarget
  have hG : AnalyticAt ℂ (fun u ↦ H (ψ.toEquiv.invFun u)) 0 :=
    (hinv0.symm ▸ hH : AnalyticAt ℂ H (ψ.toEquiv.invFun 0)).comp hinv
  have hpull : ∀ᶠ u in 𝓝 (0 : ℂ),
      H (((ζ : ℂˣ) : ℂ) * ψ.toEquiv.invFun u) = A (H (ψ.toEquiv.invFun u)) :=
    hinv.continuousAt.tendsto.eventually (hinv0.symm ▸ hEquiv)
  have he : ∀ᶠ u in 𝓝 (0 : ℂ),
      H (ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u)) = A (H (ψ.toEquiv.invFun u)) := by
    filter_upwards [htarget, hpull] with u hu hpu
    rw [show ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u) = ((ζ : ℂˣ) : ℂ) * ψ.toEquiv.invFun u by
      simpa only [rootsOfUnity.smul_eq_mul] using ψ.invFun_smul hu ζ]
    exact hpu
  exact exists_coefficientRelation_and_hasFPowerSeriesOnBall_of_analyticAt htarget hG he

end TauCeti.EllipticCoefficientNormalForm
