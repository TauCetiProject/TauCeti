/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator
public import TauCeti.Geometry.Manifold.DifferentialOperator.DiracType
import TauCeti.Geometry.Manifold.DifferentialOperator.DiracType.UniqueContinuation

/-!
# Unique continuation for the chiral `Spinᶜ` Dirac operators

Let `B` be a boundaryless Riemannian four-manifold with a `Spinᶜ` structure, let `A` be a connection
on the determinant circle bundle, and let `D_A^ε : Γ(W^ε) → Γ(W^{ε'})`, `ε' = -ε`, be the chiral
Dirac operator over a metric connection of the tangent bundle. Its principal symbol `c(ξ♯)`
satisfies `‖c(ξ♯) ψ‖ = ‖ξ‖ ‖ψ‖`, so `D_A^ε` is of Dirac type for the real inner products
`Re ⟪·, ·⟫` of the half-spinor bundles
(`TauCeti.SpinCStructure.isDiracType_halfSpinorDiracSection`). By weak unique continuation for
operators of Dirac type (`TauCeti.IsDiracType.eq_zero_of_eventually_eq_zero`), a harmonic spinor on
a connected manifold which vanishes on a nonempty open set is zero, and a nonzero harmonic spinor is
nonzero on a dense set.

For the Seiberg–Witten equations this says that at an irreducible solution `(A, ψ)` on a connected
four-manifold the spinor `ψ` does not vanish on any nonempty open set.

## Main results

* `TauCeti.SpinCStructure.isDiracType_halfSpinorDiracSection`: the chiral Dirac operators are of
  Dirac type.
* `TauCeti.SpinCStructure.eq_zero_of_halfSpinorDiracOperator_eq_zero_of_eventually_eq_zero`: a
  harmonic spinor on a connected manifold which vanishes near a point is zero.
* `TauCeti.SpinCStructure.dense_setOf_ne_zero_of_halfSpinorDiracOperator_eq_zero`: a nonzero
  harmonic spinor on a connected manifold is nonzero on a dense set.

## References

* B. Booß-Bavnbek, M. Marcolli and B.-L. Wang, *Weak UCP and perturbed monopole equations*,
  Internat. J. Math. 13 (2002), 987–1008.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace Topology

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelUniqueContinuation {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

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
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε ε' : ℂ}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

local notation "S[" ε "]" => o.HalfSpinModel hQ b ρ hρ ε

/-- **The chiral Dirac operator is of Dirac type** for the real inner products `Re ⟪·, ·⟫` of the
half-spinor bundles: its principal symbol `c(ξ♯)` satisfies
`Re ⟪c(ξ♯) ψ, c(ξ♯) φ⟫ = ‖ξ‖² Re ⟪ψ, φ⟫`. -/
theorem isDiracType_halfSpinorDiracSection (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') :
    IsDiracType ⟨s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA',
      s.halfSpinorDiracSection_mem_differentialOperators_one hs cov hε hcov hA'⟩ := by
  refine isDiracType_iff.2 fun x hx ξ ψ φ ↦ ?_
  have hnorm (χ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
      ‖s.cliffordMulL o hQ b ρ hρ hε x (Riemannian.Tensor.rieszDual (I := IB) x ξ) χ‖ =
        ‖ξ‖ * ‖χ‖ := by
    rw [cliffordMulL_apply_apply, norm_cliffordMul, LinearIsometryEquiv.norm_map]
  rw [sectionPrincipalSymbol_halfSpinorDiracSection, ContinuousLinearMap.coe_coe,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    hnorm, hnorm, hnorm,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

variable [BoundarylessManifold IB B] [PreconnectedSpace B]

/-- **Unique continuation for harmonic spinors.** On a connected four-manifold, a smooth
half-spinor `ψ` with `D_A ψ = 0` which vanishes near a point is zero. -/
theorem eq_zero_of_halfSpinorDiracOperator_eq_zero_of_eventually_eq_zero (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') {ψ : Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯}
    (hψ : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x = 0) {z : B}
    (hz : ∀ᶠ y in 𝓝 z, ψ y = 0) : ψ = 0 :=
  (s.isDiracType_halfSpinorDiracSection hs cov hε hcov hA').eq_zero_of_eventually_eq_zero
    (fun _ ↦ ⟨0, .of_forall fun y ↦ by simp [hψ y]⟩) hz

/-- **The zeros of a harmonic spinor have no interior.** On a connected four-manifold, a nonzero
smooth half-spinor `ψ` with `D_A ψ = 0` is nonzero on a dense set. -/
theorem dense_setOf_ne_zero_of_halfSpinorDiracOperator_eq_zero (hε : ε' = -ε)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA' : IsConnectionForm A') {ψ : Cₛ^∞⟮IB; S[ε], s.halfSpinorBundle o hQ b ρ hρ ε⟯}
    (hψ : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov ψ x = 0) (hψ₀ : ψ ≠ 0) :
    Dense {x | ψ x ≠ 0} :=
  (s.isDiracType_halfSpinorDiracSection hs cov hε hcov hA').dense_setOf_ne_zero
    (fun _ ↦ ⟨0, .of_forall fun y ↦ by simp [hψ y]⟩) hψ₀

end TauCeti.SpinCStructure
