/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.EllipticCoefficientNormalForm.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Automorphy.Basic

/-!
# Elliptic coefficient normal forms in a linearizing coordinate

An equivariant holomorphic function pulls back along the inverse of a
`Subgroup.LinearizingCoordinate` to a germ whose Taylor coefficients satisfy the rotation
eigenvalue relation.
-/

public noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane TauCeti.RotationEquivariant
open scoped MatrixGroups

namespace TauCeti.EllipticCoefficientNormalForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} {ε : ℝ} [Finite (stabilizer Γ z)]

/-- An equivariant holomorphic germ in the disc chart remains holomorphic and equivariant
on a positive disk in the linearizing coordinate. Its Taylor coefficients satisfy the
rotation relation and the series converges normally on that disk. -/
theorem exists_coefficientRelation_and_hasFPowerSeriesOnBall_linearizingCoordinate
    [CompleteSpace V] (ψ : Γ.LinearizingCoordinate z ε)
    (ζ : rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ) (A : V →L[ℂ] V) (H : ℂ → V)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 (Real.tanh (ε / 2))))
    (hEquiv : Set.EqOn (fun t ↦ H (((ζ : ℂˣ) : ℂ) * t)) (fun t ↦ A (H t))
      (Metric.ball 0 (Real.tanh (ε / 2)))) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ ψ.toEquiv.target ∧
      DifferentiableOn ℂ (fun u ↦ H (ψ.toEquiv.invFun u)) (Metric.ball 0 r) ∧
      Set.EqOn (fun u ↦ H (ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u)))
        (fun u ↦ A (H (ψ.toEquiv.invFun u))) (Metric.ball 0 r) ∧
      CoefficientRelation A ((ζ : ℂˣ) : ℂ)
        (taylorCoeff (fun u ↦ H (ψ.toEquiv.invFun u)) 0) ∧
      HasFPowerSeriesOnBall (fun u ↦ H (ψ.toEquiv.invFun u))
        (mkPiRingSeries ℂ (taylorCoeff (fun u ↦ H (ψ.toEquiv.invFun u)) 0))
        0 (ENNReal.ofReal r) ∧
      ∀ {u : ℂ}, u ∈ Metric.eball 0 (ENNReal.ofReal r) →
        Summable fun n : ℕ ↦
          ‖u ^ n • taylorCoeff (fun u ↦ H (ψ.toEquiv.invFun u)) 0 n‖ := by
  let G : ℂ → V := fun u ↦ H (ψ.toEquiv.invFun u)
  have hd : DifferentiableOn ℂ G ψ.toEquiv.target :=
    hH.comp ψ.differentiableOn_invFun (fun u hu ↦ ψ.mem_ball_invFun hu)
  have he : Set.EqOn (fun u ↦ G (((ζ : ℂˣ) : ℂ) * u)) (fun u ↦ A (G u))
      ψ.toEquiv.target := by
    intro u hu
    dsimp only [G]
    rw [show ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u) = ((ζ : ℂˣ) : ℂ) * ψ.toEquiv.invFun u by
      simpa only [rootsOfUnity.smul_eq_mul] using ψ.invFun_smul hu ζ]
    exact hEquiv (ψ.mem_ball_invFun hu)
  rcases Metric.mem_nhds_iff.mp (ψ.isOpen_target.mem_nhds ψ.zero_mem_target) with
    ⟨r, hr, hrt⟩
  have hc := coefficientRelation_of_equivariantOnBall A ((ζ : ℂˣ) : ℂ) G r hr
    (hd.mono hrt) (he.mono hrt)
  have hp := hasFPowerSeriesOnBall_taylorCoeff (H := G)
    (by simpa only [Metric.eball_ofReal] using hd.mono hrt) (ENNReal.ofReal_pos.mpr hr)
  refine ⟨r, hr, hrt, hd.mono hrt, he.mono hrt, hc, hp, ?_⟩
  intro u hu
  simpa only [mkPiRingSeries_apply] using (mkPiRingSeries ℂ (taylorCoeff G 0)).summable_norm_apply
    (Metric.eball_subset_eball hp.r_le hu)

end TauCeti.EllipticCoefficientNormalForm
