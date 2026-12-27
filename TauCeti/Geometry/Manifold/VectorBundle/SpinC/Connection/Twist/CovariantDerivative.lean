/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.FiberProd
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor

/-!
# The covariant derivatives of a twisted `Spinᶜ` connection

Let `s` be a smooth `Spinᶜ` structure, `L` a smooth principal `U(1)`-bundle with Hermitian line
`E = L ×_{U(1)} ℂ`, and `C ⊗ a` the connection form on `s.twist L` given by connection forms `C` on
the principal bundle of `s` and `a` on `L` (`TauCeti.SpinCStructure.twistConnectionForm`). The
half-spinor bundles and the determinant line of the twist are

`W^ε(s.twist L) ≃ W^ε(s) ⊗ E` and `L(s.twist L) ≃ L(s) ⊗ (E ⊗ E)`

(`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`,
`TauCeti.SpinCStructure.determinantLineTwistEquiv`). Under these isomorphisms the twisted
connection is the tensor product connection: on pure tensors of sections,

`∇^{C ⊗ a} (φ ⊗ σ) = ∇^C φ ⊗ σ + φ ⊗ ∇^a σ`,

`∇^{C ⊗ a} (δ ⊗ (σ ⊗ τ)) = ∇^C δ ⊗ (σ ⊗ τ) + δ ⊗ (∇^a σ ⊗ τ + σ ⊗ ∇^a τ)`.

So `a` enters once on the spinors and twice on the determinant line, as the central circle acts with
weights one and two. Both are cases of the Leibniz rules for fibre products of principal bundles
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_eq_mk`,
`TauCeti.AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_mk_eq_mk`).

## Main results

* `TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleTwistEquiv_symm_tmul`: the Leibniz
  rule on the half-spinor bundles.
* `TauCeti.SpinCStructure.covariantDerivative_determinantLineTwistEquiv_symm_tmul`: the Leibniz
  rule on the determinant line.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold TensorProduct TauCeti.ModuleTopology

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hpos(" n ")" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The structure group `Spinᶜ(n)`. -/
local notation "SpinC(" n ")" => spinCGroup (realCliffordForm n 0) hpos(n)

/-- The model of the Lie algebra of `Spinᶜ(n)`. -/
local notation "SpinCLieModel(" n ")" => realSpinLieModel n × EuclideanSpace ℝ (Fin 1)

/-- Multiplication by the central circle, `μ (a, w) = a [1, w]`. -/
local notation "μ(" n ")" => mulCircle (realCliffordForm n 0) hpos(n)

/-- Multiplication of the determinant model by two complex numbers, `(w, z, z') ↦ z z' w`, as a
continuous real-trilinear map. -/
private def determinantModelMul (n : ℕ) :
    DeterminantModel n →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] DeterminantModel n :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ →L[ℝ] DeterminantModel n)).flip.comp
    (ContinuousLinearMap.lsmul ℝ ℂ).flip

private theorem determinantModelMul_apply {n : ℕ} (w : DeterminantModel n) (z z' : ℂ) :
    determinantModelMul n w z z' = z • z' • w := by
  simp [determinantModelMul]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ b, TopologicalSpace (L b)]
  [FiberBundle Circle L] [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]
  {a : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle L) (EuclideanSpace ℝ (Fin 1)) 1}

/-! ### The half-spinor bundles -/

section HalfSpinor

variable {s : SpinCStructure F E 4}
  [ContMDiffFiberBundle ∞ SpinC(4) s.P IB IC(4)]
  {C : SmoothForm (IB.prod IC(4)) (ManifoldTotalSpace SpinC(4) s.P) SpinCLieModel(4) 1}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 4)]
  {qf : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hqf : ∀ v, qf v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra qf →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι qf v)) = -ρ (ι qf v)) (ε : ℂ)

/-- **The twisted connection on half-spinors is `∇^C ⊗ 1 + 1 ⊗ ∇^a`.** For sections `φ` of
`W^ε(s)` and `σ` of the line `E = L ×_{U(1)} ℂ` differentiable at `x`, and `φ ⊗ σ` read as a section
of `W^ε(s.twist L) ≃ W^ε(s) ⊗ E`,

`∇^{C ⊗ a}_v (φ ⊗ σ) = ∇^C_v φ ⊗ σ + φ ⊗ ∇^a_v σ`. -/
theorem covariantDerivative_halfSpinorBundleTwistEquiv_symm_tmul
    (hC : IsConnectionForm C) (ha : IsConnectionForm a)
    {φ : ∀ y, s.halfSpinorBundle o hqf b ρ hρ ε y} {σ : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hqf b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hqf b ρ hρ ε) y (φ y)) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.twistConnectionForm C a)
        (fun y ↦ (s.halfSpinorBundleTwistEquiv L o hqf b ρ hρ ε y).symm (φ y ⊗ₜ[ℂ] σ y)) x v =
      (s.halfSpinorBundleTwistEquiv L o hqf b ρ hρ ε x).symm
        (AssociatedBundle.covariantDerivative C φ x v ⊗ₜ[ℂ] σ x +
          φ x ⊗ₜ[ℂ] AssociatedBundle.covariantDerivative a σ x v) := by
  rw [map_add]
  exact AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_eq_mk (P := s.P) (Q := L)
    (R := (s.twist L).P) (μ := μ(4)) (f := s.twistInl L) (C := s.twistConnectionForm C a)
    ((contMDiff_realMulCircle 4 hpos(4)).mdifferentiableAt (by simp))
    s.contMDiff_fiberwiseMap_twistInl (ContinuousLinearMap.lsmul ℝ ℂ).flip (fun g w ψ z ↦ by
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, mulCircle_apply,
        mul_smul g, Orientation.HalfSpinModel.ofCircle_smul, Circle.smul_def, smul_comm g (_ : ℂ),
        smul_smul, smul_eq_mul])
    (fun y φ₀ σ₀ ↦ (s.halfSpinorBundleTwistEquiv L o hqf b ρ hρ ε y).symm (φ₀ ⊗ₜ[ℂ] σ₀))
    -- The comparison reads the class in the extension of the fibre product, which is
    -- `(s.twist L).P` by definition of the twist; `rfl` closes this difference.
    (fun y p q ψ z ↦ (s.halfSpinorBundleTwistEquiv_symm_tmul L o hqf b ρ hρ ε p q ψ z).trans
      (by rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]; rfl))
    (isConnectionForm_twistConnectionForm hC ha) (mpullback_twistConnectionForm hC ha) hφ hσ v

end HalfSpinor

/-! ### The determinant line -/

section DeterminantLine

variable {n : ℕ} [NeZero n] {s : SpinCStructure F E n}
  [ContMDiffFiberBundle ∞ SpinC(n) s.P IB IC(n)]
  {C : SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace SpinC(n) s.P) SpinCLieModel(n) 1}

/-- **The twisted connection on the determinant line is `∇^C ⊗ 1 + 1 ⊗ ∇^{a, a}`.** For sections
`δ` of the determinant line of `s` and `σ`, `τ` of the line `E = L ×_{U(1)} ℂ` differentiable at
`x`, and `δ ⊗ (σ ⊗ τ)` read as a section of the determinant line `L(s) ⊗ (E ⊗ E)` of `s.twist L`,

`∇^{C ⊗ a}_v (δ ⊗ (σ ⊗ τ)) = ∇^C_v δ ⊗ (σ ⊗ τ) + δ ⊗ (∇^a_v σ ⊗ τ + σ ⊗ ∇^a_v τ)`.

The connection `a` enters twice. -/
theorem covariantDerivative_determinantLineTwistEquiv_symm_tmul
    (hC : IsConnectionForm C) (ha : IsConnectionForm a)
    {δ : ∀ y, s.determinantLine y} {σ τ : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
    (hδ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DeterminantModel n))
      (fun y ↦ TotalSpace.mk' (DeterminantModel n) y (δ y)) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (τ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (s.twistConnectionForm C a)
        (fun y ↦ (s.determinantLineTwistEquiv L y).symm (δ y ⊗ₜ[ℂ] (σ y ⊗ₜ[ℂ] τ y))) x v =
      (s.determinantLineTwistEquiv L x).symm
        (AssociatedBundle.covariantDerivative C δ x v ⊗ₜ[ℂ] (σ x ⊗ₜ[ℂ] τ x) +
          δ x ⊗ₜ[ℂ] (AssociatedBundle.covariantDerivative a σ x v ⊗ₜ[ℂ] τ x +
            σ x ⊗ₜ[ℂ] AssociatedBundle.covariantDerivative a τ x v)) := by
  have h := AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_mk_eq_mk (P := s.P) (Q := L)
    (R := (s.twist L).P) (μ := μ(n)) (f := s.twistInl L) (C := s.twistConnectionForm C a)
    ((contMDiff_realMulCircle n hpos(n)).mdifferentiableAt (by simp))
    s.contMDiff_fiberwiseMap_twistInl (determinantModelMul n) (fun g w δ₀ z z' ↦ by
      simp only [determinantModelMul_apply, mulCircle_apply, mul_smul g,
        DeterminantModel.ofCircle_smul, Circle.smul_def, smul_comm g (_ : ℂ), smul_smul,
        smul_eq_mul]
      ring_nf)
    (fun y δ₀ σ₀ τ₀ ↦ (s.determinantLineTwistEquiv L y).symm (δ₀ ⊗ₜ[ℂ] (σ₀ ⊗ₜ[ℂ] τ₀)))
    -- As for half-spinors, `rfl` identifies the extension of the fibre product with
    -- `(s.twist L).P`.
    (fun y p q w z z' ↦ (s.determinantLineTwistEquiv_symm_tmul L p q w z z').trans
      (by rw [determinantModelMul_apply, smul_smul]; rfl))
    (isConnectionForm_twistConnectionForm hC ha) (mpullback_twistConnectionForm hC ha) hδ hσ hτ v
  rw [h, map_add, TensorProduct.tmul_add, map_add, add_assoc]

end DeterminantLine

end TauCeti.SpinCStructure
