/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Weitzenbock
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Determinant
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Twist

/-!
# The Dirac operator of a twisted `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold, `L` a smooth principal
`U(1)`-bundle with Hermitian line `E = L ×_{U(1)} ℂ`, and `s.twist L` the twist, with half-spinors
`W^ε(s.twist L) ≃ W^ε(s) ⊗ E` (`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`). This file
computes the chiral Dirac operator of the twist on tensor products of sections.

The central circle acts trivially on tangent vectors, so Clifford multiplication acts on the spinor
factor, `c(v) (φ ⊗ e) = c(v) φ ⊗ e`
(`TauCeti.SpinCStructure.cliffordMul_twist_halfSpinorBundleTwistEquiv_symm_tmul`). If `A'` and `a`
are connections on the determinant circle bundle of `s` and on `L`, the `Spinᶜ` connection of
`A' + 2 a` on the twist is the tensor product of those of `A'` and `a`, so it satisfies the Leibniz
rule `∇_{A' + 2 a} (φ ⊗ σ) = ∇_{A'} φ ⊗ σ + φ ⊗ ∇_a σ`, and the curvature term of the Weitzenböck
formula acts on the spinor factor, `R_G (φ ⊗ σ) = R_G φ ⊗ σ`. Hence, in an orthonormal basis `eᵢ`
of the tangent space,

`D_{A' + 2 a} (φ ⊗ σ) = D_{A'} φ ⊗ σ + ∑ᵢ c(eᵢ) φ ⊗ ∇^a_{eᵢ} σ`.

In particular, if `D_{A'} φ = 0` then `D_{A' + 2 a} (φ ⊗ σ)` is the Dirac symbol of `∇^a σ` on `φ`.

## Main results

* `TauCeti.SpinCStructure.weitzenbockTerm_twist_halfSpinorBundleTwistEquiv_symm_tmul`: the curvature
  term acts on the spinor factor.
* `TauCeti.SpinCStructure.`
  `covariantDerivative_connectionForm_twist_halfSpinorBundleTwistEquiv_symm_tmul`: the Leibniz rule
  for the `Spinᶜ` connection.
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

/-! ### The curvature term of the twist -/

section CurvatureTerm

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- **The curvature term of a twist acts on the spinor factor**: `R_G (φ ⊗ z) = (R_G φ) ⊗ z` for
every two-vector `G`, as Clifford multiplication does. -/
@[simp]
theorem weitzenbockTerm_twist_halfSpinorBundleTwistEquiv_symm_tmul
    (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4) {x : B}
    (G : ⋀[ℝ]^2 (TangentSpace IB x)) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x)
    (z : AssociatedBundle Circle L ℂ x) :
    (s.twist L).weitzenbockTerm o hQ b ρ hρ x G
        ((s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm (φ ⊗ₜ[ℂ] z)) =
      (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ 1 x).symm
        (s.weitzenbockTerm o hQ b ρ hρ x G φ ⊗ₜ[ℂ] z) := by
  rw [weitzenbockTerm_apply, weitzenbockTerm_apply,
    cliffordRestriction_twist_halfSpinorBundleTwistEquiv_symm_tmul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', map_add, _root_.map_smul]

end CurvatureTerm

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

/-- **The Leibniz rule for the `Spinᶜ` connection of a twist.** Let `A'` and `a` be connections on
the determinant circle bundle of `s` and on `L`, with `E = L ×_{U(1)} ℂ`. For sections `φ` of
`W^ε(s)` and `σ` of `E` differentiable at `x`,

`∇_{A' + 2 a} (φ ⊗ σ) = ∇_{A'} φ ⊗ σ + φ ⊗ ∇_a σ`

at `x`, where `φ ⊗ σ` is read as a section of `W^ε(s.twist L) ≃ W^ε(s) ⊗ E` and the `Spinᶜ`
connections lie over `cov`. -/
theorem covariantDerivative_connectionForm_twist_halfSpinorBundleTwistEquiv_symm_tmul
    (hA' : IsConnectionForm A') (ha : IsConnectionForm a)
    {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {σ : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε)
        ((s.twist L).connectionForm (contMDiff_fiberwiseMap_frameFiber_twist L hs) fr tw(A', a))
        (fun y ↦ (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ y ⊗ₜ[ℂ] σ y)) x v =
      (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε x).symm
        (AssociatedBundle.covariantDerivative (s.connectionForm hs fr A') φ x v ⊗ₜ[ℂ] σ x +
          φ x ⊗ₜ[ℂ] AssociatedBundle.covariantDerivative a σ x v) := by
  have hfr := CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm
    (V := EuclideanSpace ℝ (Fin 4)) (E := fun x : B ↦ TangentSpace IB x) cov hcov
  rw [← twistConnectionForm_connectionForm ha hs hfr hA']
  exact covariantDerivative_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ ε
    (s.isConnectionForm_connectionForm hs _ A' hfr hA') ha hφ hσ v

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
