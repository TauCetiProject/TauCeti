/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Determinant

/-!
# The Dirac operator of a twisted `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold, `L` a smooth principal
`U(1)`-bundle with Hermitian line `E = L ×_{U(1)} ℂ`, and `s.twist L` the twist, with half-spinors
`W^ε(s.twist L) ≃ W^ε(s) ⊗ E` (`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`). This file
computes the chiral Dirac operator of the twist on tensor products of sections.

The central circle acts trivially on tangent vectors, so Clifford multiplication acts on the spinor
factor, `c(v) (φ ⊗ e) = c(v) φ ⊗ e`. If `A'` and `a` are connections on the determinant circle
bundle of `s` and on `L`, the `Spinᶜ` connection of `A' + 2 a` on the twist is the tensor product of
those of `A'` and `a`. Hence, in an orthonormal basis `eᵢ` of the tangent space,

`D_{A' + 2 a} (φ ⊗ σ) = D_{A'} φ ⊗ σ + ∑ᵢ c(eᵢ) φ ⊗ ∇^a_{eᵢ} σ`.

In particular, if `D_{A'} φ = 0` then `D_{A' + 2 a} (φ ⊗ σ)` is the Dirac symbol of `∇^a σ` on `φ`.

## Main results

* `TauCeti.SpinCStructure.cliffordMul_twist_halfSpinorBundleTwistEquiv_symm_tmul`: Clifford
  multiplication on the twist.
* `TauCeti.SpinCStructure.halfSpinorDiracOperator_twist_halfSpinorBundleTwistEquiv_symm_tmul`: the
  Leibniz rule for the Dirac operator.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §5, and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 3.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace TensorProduct TauCeti.ModuleTopology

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

/-! ### Clifford multiplication on the twist -/

section CliffordMul

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E]
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- **Clifford multiplication by vectors on a twist acts on the spinor factor**: under
`W^ε(s.twist L)_x ≃ W^ε(s)_x ⊗ E_x`, `c(v) (φ ⊗ e) = c(v) φ ⊗ e`. -/
@[simp]
theorem cliffordMul_twist_halfSpinorBundleTwistEquiv_symm_tmul (s : SpinCStructure F E 4)
    (hε : ε' = -ε) {x : X} (v : E x) (φ : s.halfSpinorBundle o hQ b ρ hρ ε x)
    (e : AssociatedBundle Circle L ℂ x) :
    (s.twist L).cliffordMul o hQ b ρ hρ hε x v
        ((s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε x).symm (φ ⊗ₜ[ℂ] e)) =
      (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε' x).symm
        (s.cliffordMul o hQ b ρ hρ hε x v φ ⊗ₜ[ℂ] e) := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  obtain ⟨q, a, rfl⟩ := AssociatedBundle.exists_mk e
  rw [cliffordMul_mk, halfSpinorBundleTwistEquiv_symm_tmul, halfSpinorBundleTwistEquiv_symm_tmul,
    cliffordMul_mk, vectorFrame_twist_twistInl, _root_.map_smul]

end CliffordMul

/-! ### The Dirac operator of the twist -/

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)

/-- The connection form of `cov` on the orthonormal frame bundle, abbreviated in this file. -/
local notation "fr" =>
  CovariantDerivative.orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4)) cov hcov

/-- The determinant connection `A' + 2 a` of the twist, abbreviated in this file. -/
local notation "tw(" A' ", " a ")" => SpinCStructure.detConnectionForm
  (SpinCStructure.twist _ _)
  (SpinCStructure.twistConnectionForm _ (SpinCStructure.connectionForm _ hs fr A') a)

/-- **The Leibniz rule for the Dirac operator of a twist.** Let `A'` and `a` be connections on the
determinant circle bundle of `s` and on `L`, with `E = L ×_{U(1)} ℂ`. For sections `φ` of `W^ε(s)`
and `σ` of `E` differentiable at `x`, and every orthonormal basis `eᵢ` of the tangent space at `x`,

`D_{A' + 2 a} (φ ⊗ σ) = D_{A'} φ ⊗ σ + ∑ᵢ c(eᵢ) φ ⊗ ∇^a_{eᵢ} σ`

at `x`, where `φ ⊗ σ` is read as a section of `W^ε(s.twist L) ≃ W^ε(s) ⊗ E`. -/
theorem halfSpinorDiracOperator_twist_halfSpinorBundleTwistEquiv_symm_tmul (hε : ε' = -ε)
    (hA' : IsConnectionForm A') (ha : IsConnectionForm a)
    {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {σ : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ (TangentSpace IB x)) :
    (s.twist L).halfSpinorDiracOperator o hQ b ρ hρ (contMDiff_fiberwiseMap_frameFiber_twist L hs)
        tw(A', a) cov hε hcov
        (fun y ↦ (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ y ⊗ₜ[ℂ] σ y)) x =
      (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε' x).symm
        (s.halfSpinorDiracOperator o hQ b ρ hρ hs A' cov hε hcov φ x ⊗ₜ[ℂ] σ x +
          ∑ i, s.cliffordMul o hQ b ρ hρ hε x (e i) (φ x) ⊗ₜ[ℂ]
            AssociatedBundle.covariantDerivative a σ x (e i)) := by
  have hfr := CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
    (V := EuclideanSpace ℝ (Fin 4)) (E := fun x : B ↦ TangentSpace IB x) cov
    hcov
  rw [halfSpinorDiracOperator_eq_sum _ _ _ cov hε hcov _ x e,
    halfSpinorDiracOperator_eq_sum _ _ _ cov hε hcov _ x e,
    ← twistConnectionForm_connectionForm ha hs hfr hA', TensorProduct.sum_tmul,
    ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covariantDerivative_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ ε
    (s.isConnectionForm_connectionForm hs _ A' hfr hA') ha hφ hσ, map_add, map_add,
    cliffordMul_twist_halfSpinorBundleTwistEquiv_symm_tmul,
    cliffordMul_twist_halfSpinorBundleTwistEquiv_symm_tmul, map_add]

end TauCeti.SpinCStructure
