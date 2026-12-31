/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Equiv

/-!
# Equivalences of `Spinᶜ` structures intertwine the Dirac operators

Let `φ : s ≃ t` be a smooth equivalence of `Spinᶜ` structures on a Riemannian four-manifold `B`. It
induces isomorphisms `Φ : W^ε(s) ≃ W^ε(t)`, `[p, ψ] ↦ [φ p, ψ]`, of half-spinor bundles, and carries
a connection `A` on the determinant line of `s` to a connection `φ_* A` on that of `t`
(`TauCeti.OrthonormalFrameLift.Equiv.detConnectionEquiv`). The `Spinᶜ` connection forms of `(∇, A)`
and `(∇, φ_* A)`, for a metric connection `∇` on `TB`, are related by `φ`, and `Φ` commutes with
Clifford multiplication. Hence the chiral Dirac operators correspond:

`D_{φ_* A} (Φ ψ) = Φ (D_A ψ)`.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.halfSpinorDiracOperator_associatedContinuousLinearEquiv`: the
  relation for spinor fields differentiable at a point.
* `TauCeti.OrthonormalFrameLift.Equiv.halfSpinorDiracSection_associatedSectionEquiv`: the relation
  for smooth spinors.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 3.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.OrthonormalFrameLift.Equiv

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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s t : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC t.P IB IC]
  (φ : s.Equiv t)
  (hφ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (ht : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber))
  (A : s.DetConnection IB)
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hε : ε' = -ε)
  (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)

/-- **Equivalences of `Spinᶜ` structures intertwine the Dirac operators**: for a section `ψ` of
`W^ε(s)` differentiable at `x`, `D_{φ_* A} (Φ ψ) = Φ (D_A ψ)` at `x`. -/
theorem halfSpinorDiracOperator_associatedContinuousLinearEquiv
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x) :
    t.halfSpinorDiracOperator o hQ b ρ hρ ht (φ.detConnectionEquiv hφ A).val cov hε hcov
        (fun y ↦ φ.associatedContinuousLinearEquiv ℝ (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x =
      φ.associatedContinuousLinearEquiv ℝ (o.HalfSpinModel hQ b ρ hρ ε') x
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A.val cov hε hcov ψ x) := by
  -- Read both operators in one orthonormal frame of `T_x B`.
  let e := stdOrthonormalBasis ℝ (TangentSpace IB x)
  rw [SpinCStructure.halfSpinorDiracOperator_eq_sum _ _ _ _ _ _ _ _ e,
    SpinCStructure.halfSpinorDiracOperator_eq_sum _ _ _ _ _ _ _ _ e, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [φ.covariantDerivative_connectionForm hφ hs ht
      (cov.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) hcov)
      (by apply CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm) A hψ,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ,
    cliffordMul_associatedContinuousLinearEquiv]

/-- **Equivalences of `Spinᶜ` structures intertwine the Dirac operators of smooth spinors**:
`D_{φ_* A} (Φ ψ) = Φ (D_A ψ)`. -/
theorem halfSpinorDiracSection_associatedSectionEquiv
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    t.halfSpinorDiracSection o hQ b ρ hρ ht cov hε hcov
        (φ.detConnectionEquiv hφ A).isConnectionForm
        (φ.associatedSectionEquiv (o.HalfSpinModel hQ b ρ hρ ε) hφ ψ) =
      φ.associatedSectionEquiv (o.HalfSpinModel hQ b ρ hρ ε') hφ
        (s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov A.isConnectionForm ψ) := by
  ext x : 1
  rw [SpinCStructure.halfSpinorDiracSection_apply,
    PrincipalBundle.Equiv.associatedSectionEquiv_apply,
    SpinCStructure.halfSpinorDiracSection_apply,
    funext (φ.associatedSectionEquiv_apply hφ ψ)]
  exact φ.halfSpinorDiracOperator_associatedContinuousLinearEquiv hφ hs ht A cov hε hcov
    (ψ.contMDiff.mdifferentiable (by simp) x)

end TauCeti.OrthonormalFrameLift.Equiv
