/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PSL2R
public import TauCeti.Geometry.Manifold.Complex.Ball.Quotient

/-!
# Examples of ball quotients

* The quotient of the ball by a torsion-free uniform lattice is a compact Kähler manifold with
  negative Ricci curvature.
* The modular group has torsion, and the projection of the unit disc to its quotient is not a
  covering map: the class of `[[0, -1], [1, 0]]` acts as `w ↦ -w`, so the projection is not
  injective near the origin, which corresponds to the point `i` of the upper half-plane.
-/

public section

open Bundle CovariantDerivative Manifold MeasureTheory TauCeti.Matrix
open scoped MatrixGroups

noncomputable section

namespace TauCeti.BallQuotientExamples

/-- **A torsion-free uniform lattice gives a compact Kähler manifold with negative Ricci
curvature.** -/
example {q : Type*} [Fintype q] [DecidableEq q]
    [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
    [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
    {μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [μ.IsHaarMeasure]
    (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)) [DiscreteTopology Γ]
    [IsMulTorsionFree Γ] (hΓ : Γ.IsUniformLattice μ) :
    CompactSpace (BallQuotient Γ) ∧ IsKahlerMetric (BallQuotient.riemannianMetric Γ) ∧
      ∀ (y : BallQuotient Γ) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y), v ≠ 0 →
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ)).ricciTensor y v v < 0 :=
  ⟨((BallQuotient.isUniformLattice_iff Γ).1 hΓ).2,
    BallQuotient.isKahlerMetric_riemannianMetric Γ,
    fun _ _ hv ↦ BallQuotient.ricciTensor_self_neg Γ hv⟩

/-- The homomorphism from `SL(2, ℤ)` to `PU(1, 1)`, through the Cayley transform. Its image is the
modular group `PSL(2, ℤ)`. -/
def modularHom : SL(2, ℤ) →* ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ :=
  ((QuotientGroup.mk' _).comp cayleyHom).comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

/-- The matrix `S = [[0, -1], [1, 0]]` acts on the disc as `w ↦ -w`. -/
theorem coe_modularHom_S_smul (x : ComplexUnitBall (EuclideanSpace ℂ (Fin 1))) :
    ((modularHom ModularGroup.S • x : ComplexUnitBall (EuclideanSpace ℂ (Fin 1))) :
      EuclideanSpace ℂ (Fin 1)) = -x := by
  rw [modularHom, MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    ComplexUnitBall.projective_mk_smul, ComplexUnitBall.coe_smul]
  refine ballMap_cayleyHom_eq_neg ?_ _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-- **The projection of the disc to its quotient by the modular group is not locally injective**,
since the class of `S` fixes the origin. So it is not a local homeomorphism, and not a covering
map. -/
example : ¬ IsLocallyInjective (Quotient.mk (MulAction.orbitRel modularHom.range
    (ComplexUnitBall (EuclideanSpace ℂ (Fin 1))))) := by
  intro h
  have := BallQuotient.isCancelSMul_of_isLocallyInjective_quotientMk _ h
  let γ : modularHom.range := ⟨modularHom ModularGroup.S, ModularGroup.S, rfl⟩
  have hγ : γ • (0 : ComplexUnitBall (EuclideanSpace ℂ (Fin 1))) = 0 :=
    ComplexUnitBall.ext ((coe_modularHom_S_smul 0).trans (by simp))
  have h1 : γ = 1 := isCancelSMul_iff_eq_one_of_smul_eq.1 ‹_› _ _ hγ
  -- So `S` acts trivially, but it moves the point `1 / 2`.
  let x : ComplexUnitBall (EuclideanSpace ℂ (Fin 1)) :=
    .mk (EuclideanSpace.single 0 (1 / 2)) (by simp; norm_num)
  have hx := coe_modularHom_S_smul x
  rw [show modularHom ModularGroup.S = 1 from congrArg Subtype.val h1, one_smul,
    ComplexUnitBall.coe_mk] at hx
  have hx0 : (1 / 2 : ℂ) = -(1 / 2) := by simpa using congrArg (fun v ↦ v 0) hx
  norm_num at hx0

end TauCeti.BallQuotientExamples
