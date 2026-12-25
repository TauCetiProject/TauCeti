/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator

/-!
# The Seiberg–Witten map

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of a Riemannian four-manifold `B`, with
half-spinor bundles `W⁺ = W^1` and `W⁻ = W^{-1}` and bundle `Λ⁺` of self-dual two-forms, and let `∇`
be a smooth metric connection on `TB`. A connection form `A` on the determinant circle bundle, a
smooth section `ψ` of `W⁺` and a smooth section `η` of `Λ⁺` have the *Seiberg–Witten map*

`(F_A⁺ - q(ψ) - η, D_A ψ)`,

a smooth section of `Λ⁺` and one of `W⁻`. Here `F_A⁺` is the self-dual part of the curvature of `A`,
`q` is the quadratic map of the Seiberg–Witten equations, and `D_A` is the chiral Dirac operator.
The zeros are the solutions of the Seiberg–Witten equations with perturbation `η`: `F_A⁺ = q(ψ) + η`
and `D_A ψ = 0`.

As in `TauCeti.SpinCStructure.quadraticTwoFormSelfDual`, a real self-dual form `α` stands for the
imaginary form `i α`.

## Main definitions

* `TauCeti.SpinCStructure.monopoleMap`: the Seiberg–Witten map.

## Main results

* `TauCeti.SpinCStructure.monopoleMap_eq_zero_iff`: the zeros are the solutions of the
  Seiberg–Witten equations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [IB.Boundaryless]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

variable {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable (o hQ b ρ hρ) in
/-- **The Seiberg–Witten map**: the pair `(F_A⁺ - q(ψ) - η, D_A ψ)` of a smooth section of `Λ⁺` and
a smooth section of `W⁻`, for the determinant connection `A` of the connection form `A'`, a positive
spinor `ψ` and a self-dual perturbation `η`. As for `q`, a real self-dual form `α` stands for
`i α`. The negative chirality is a parameter `ε` with `ε = -1`. -/
def monopoleMap (hε : ε = -1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ ×
      Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯ :=
  (s.selfDualCurvatureSection o hQ b hs hA' -
      ⟨fun x ↦ s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x),
        ψ.contMDiff.quadraticTwoFormSelfDual⟩ - η,
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ)

/-- The defining formula of the Seiberg–Witten map. -/
theorem monopoleMap_def (hε : ε = -1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA' ψ η =
      (s.selfDualCurvatureSection o hQ b hs hA' -
          ⟨fun x ↦ s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x),
            ψ.contMDiff.quadraticTwoFormSelfDual⟩ - η,
        s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ) :=
  (rfl)

/-- **The zeros of the Seiberg–Witten map are the solutions of the Seiberg–Witten equations**
`F_A⁺ = q(ψ) + η`, `D_A ψ = 0`. -/
theorem monopoleMap_eq_zero_iff (hε : ε = -1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA' ψ η = 0 ↔
      (∀ x, s.selfDualCurvatureSection o hQ b hs hA' x =
          s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x) + η x) ∧
        ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x = 0 := by
  rw [monopoleMap_def, Prod.mk_eq_zero, sub_sub, sub_eq_zero]
  refine and_congr ⟨fun h x ↦ ?_, fun h ↦ ContMDiffSection.ext h⟩
    ⟨fun h x ↦ ?_, fun h ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  · exact congrArg (fun σ : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ ↦ σ x) h
  · rw [← s.halfSpinorDiracSection_apply hs cov hε hcov hA', h]
    rfl
  · rw [halfSpinorDiracSection_apply, h x]
    rfl

end TauCeti.SpinCStructure
