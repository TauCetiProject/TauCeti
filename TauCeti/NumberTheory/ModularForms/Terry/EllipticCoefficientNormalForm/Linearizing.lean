/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EllipticCoefficientNormalForm
public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Automorphy.Basic

/-!
# Vector coefficient normal forms in the existing linearizing coordinates

`PrincipalPartsOfVectorValuedModularForms` §2.1 needs elliptic local exponents and the dictionary
between actual holomorphic vector germs and local sections. This file transports the coefficient
normal form through `Subgroup.LinearizingCoordinate.toEquiv.invFun`; it uses the existing
holomorphic inverse and `invFun_smul`, without constructing a coordinate or quotient carrier.
The residue decomposition in the imported module then gives analytic quotient germs in `u ^ m`.
The global bundle, its prescribed cusp lattice and its index remain separate targets.
-/

public noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.EllipticCoefficientNormalForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} {ε : ℝ} [Finite (stabilizer Γ z)]

/-- The original inverse integer-weight gauge, evaluated in an existing local linearizing
coordinate. The coefficient germ is composed with its existing reparametrization. -/
theorem inverseLocalEllipticGauge_linearizingCoordinate
    (ψ : Γ.LinearizingCoordinate z ε) (k : ℤ) (H : ℂ → V)
    (τ : MulAction.stabilizerBall Γ z ε) :
    inverseLocalEllipticGauge z k (fun t ↦ H (ψ.toEquiv t)) (τ : ℍ) =
      (((τ : ℍ) : ℂ) - star (z : ℂ)) ^ (-k) • H (ψ.coordinate τ) := by
  simp only [inverseLocalEllipticGauge_apply, Subgroup.LinearizingCoordinate.coordinate_def,
    UpperHalfPlane.discCoordinate_def, starRingEnd_apply]

/-- Scalar reconstruction in an existing finite-stabilizer coordinate is the native
weight-`-k` untwisted section. The arbitrary Banach-valued, arbitrary-fixed-point reconstruction
in the imported module remains its more general adapter. -/
theorem inverseLocalEllipticGauge_eq_automorphyUntwist
    (ψ : Γ.LinearizingCoordinate z ε) (k : ℤ) (H : ℂ → ℂ)
    (τ : MulAction.stabilizerBall Γ z ε) :
    inverseLocalEllipticGauge z k (fun t ↦ H (ψ.toEquiv t)) (τ : ℍ) =
      ψ.automorphyUntwist (-k)
        (fun w ↦ H (ψ.toEquiv (UpperHalfPlane.discCoordinate z w))) (ψ.coordinate τ) := by
  rw [Subgroup.LinearizingCoordinate.automorphyUntwist_coordinate]
  simp only [inverseLocalEllipticGauge_linearizingCoordinate,
    Subgroup.LinearizingCoordinate.coordinate_def, smul_eq_mul, starRingEnd_apply]

/-- Pulling a holomorphic equivariant vector germ through the inverse of any existing
linearizing coordinate gives its forced Taylor eigenspaces and normal convergence on a positive
disk in that coordinate's own image. No assumption identifies that image with the unit disk. -/
theorem exists_localCoefficientNormalForm_linearizingCoordinate [CompleteSpace V]
    (ψ : Γ.LinearizingCoordinate z ε)
    (ζ : rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ) (A : V →L[ℂ] V) (H : ℂ → V)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 (Real.tanh (ε / 2))))
    (hEquiv : Set.EqOn (fun t ↦ H (((ζ : ℂˣ) : ℂ) * t)) (fun t ↦ A (H t))
      (Metric.ball 0 (Real.tanh (ε / 2)))) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ ψ.toEquiv.target ∧
      CoefficientRelation A ((ζ : ℂˣ) : ℂ)
        (taylorCoefficient (fun u ↦ H (ψ.toEquiv.invFun u))) ∧
      ∃ R : ENNReal,
        HasFPowerSeriesOnBall (fun u ↦ H (ψ.toEquiv.invFun u))
          (mkPiRingSeries ℂ (taylorCoefficient (fun u ↦ H (ψ.toEquiv.invFun u))))
          0 R ∧
        ∀ {u : ℂ}, u ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦
            ‖u ^ n • taylorCoefficient (fun u ↦ H (ψ.toEquiv.invFun u)) n‖ := by
  let G : ℂ → V := fun u ↦ H (ψ.toEquiv.invFun u)
  have hd : DifferentiableOn ℂ G ψ.toEquiv.target :=
    hH.comp ψ.differentiableOn_invFun (fun u hu ↦ ψ.mem_ball_invFun hu)
  have he : Set.EqOn (fun u ↦ G (((ζ : ℂˣ) : ℂ) * u)) (fun u ↦ A (G u))
      ψ.toEquiv.target := by
    intro u hu
    change H (ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u)) = A (H (ψ.toEquiv.invFun u))
    rw [show ψ.toEquiv.invFun (((ζ : ℂˣ) : ℂ) * u) = ((ζ : ℂˣ) : ℂ) * ψ.toEquiv.invFun u by
      simpa only [rootsOfUnity.smul_eq_mul] using ψ.invFun_smul hu ζ]
    exact hEquiv (ψ.mem_ball_invFun hu)
  rcases Metric.mem_nhds_iff.mp (ψ.isOpen_target.mem_nhds ψ.zero_mem_target) with
    ⟨r, hr, hrt⟩
  have : NeZero (Nat.card (stabilizer Γ z)) := ⟨Nat.card_pos.ne'⟩
  exact ⟨r, hr, hrt, localCoefficientNormalForm A ((ζ : ℂˣ) : ℂ) G r hr (hd.mono hrt)
    (fun u hu ↦ he (hrt hu))⟩

end TauCeti.EllipticCoefficientNormalForm
