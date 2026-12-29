/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.FiberProd
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Twist.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor

/-!
# Smooth sections of the half-spinor bundles of a twisted `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure of rank four over `B` and `L` a smooth principal
`U(1)`-bundle with Hermitian line `E = L ×_{U(1)} ℂ`. The half-spinor bundles of the twist are
`W^ε(s.twist L) ≃ W^ε(s) ⊗ E` (`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`). This file
compares sections of the two sides.

* If `φ` and `σ` are differentiable, or `C^n`, sections of `W^ε(s)` and `E`, so is the section
  `φ ⊗ σ` of `W^ε(s.twist L)`.
* Conversely, a section `α` of `E` can be read off from a section `ψ` of `W^ε(s.twist L)` by
  contraction with a `C^n` section `φ` of `W^ε(s)`: if `⟪σ, α⟫ = ⟪φ ⊗ σ, ψ⟫` for every `σ` and `ψ`
  is `C^n`, then `α` is `C^n`. In a local unit section `σ₀` of `E` the coordinate of `α` is
  `⟪φ ⊗ σ₀, ψ⟫`. For the canonical spinor `φ = u₀` of an almost complex four-manifold this
  contraction is the component `α` of a positive spinor `u₀ ⊗ α + β`.

## Main results

* `TauCeti.SpinCStructure.mdifferentiableAt_halfSpinorBundleTwistEquiv_symm_tmul`,
  `TauCeti.SpinCStructure.contMDiffAt_halfSpinorBundleTwistEquiv_symm_tmul`: the section `φ ⊗ σ`.
* `TauCeti.SpinCStructure.contMDiffAt_of_inner_eq_inner_halfSpinorBundleTwistEquiv_symm_tmul`: the
  contraction of a `C^n` section is `C^n`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Filter Manifold CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open scoped ContDiff InnerProductSpace Manifold TensorProduct TauCeti.ModuleTopology

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

/-- The structure group `Spinᶜ(4)`. -/
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {L : B → Type} [TopologicalSpace (TotalSpace Circle L)] [∀ b, TopologicalSpace (L b)]
  [FiberBundle Circle L] [∀ b, MulAction Circleᵐᵒᵖ (L b)] [PrincipalBundle Circle L]
  {s : SpinCStructure F E 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (ε : ℂ)
  {φ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ ε y} {σ : ∀ y, AssociatedBundle Circle L ℂ y} {x : B}
  {n : ℕ∞ω} [ENat.LEInfty n]

/-- The tensor product of sections of `W^ε(s)` and of the line `E = L ×_{U(1)} ℂ` differentiable at
`x`, read as a section of `W^ε(s.twist L) ≃ W^ε(s) ⊗ E`, is differentiable at `x`. -/
theorem mdifferentiableAt_halfSpinorBundleTwistEquiv_symm_tmul
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y
        ((s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ y ⊗ₜ[ℂ] σ y))) x :=
  AssociatedBundle.mdifferentiableAt_of_apply_mk_mk_eq_mk (P := s.P) (Q := L)
    (R := (s.twist L).P) (f := s.twistInl L) (ContinuousLinearMap.lsmul ℝ ℂ).flip
    (fun y φ₀ σ₀ ↦ (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ₀ ⊗ₜ[ℂ] σ₀))
    (s.contMDiff_fiberwiseMap_twistInl.of_le (by simp))
    (fun y p q ψ z ↦ (s.halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ ε p q ψ z).trans
      (by rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply])) hφ hσ

/-- The tensor product of sections of `W^ε(s)` and of the line `E = L ×_{U(1)} ℂ` that are `C^n` at
`x`, read as a section of `W^ε(s.twist L) ≃ W^ε(s) ⊗ E`, is `C^n` at `x`. -/
theorem contMDiffAt_halfSpinorBundleTwistEquiv_symm_tmul
    (hφ : ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (hσ : ContMDiffAt IB (IB.prod 𝓘(ℝ, ℂ)) n (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y
        ((s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ y ⊗ₜ[ℂ] σ y))) x :=
  AssociatedBundle.contMDiffAt_of_apply_mk_mk_eq_mk (P := s.P) (Q := L)
    (R := (s.twist L).P) (f := s.twistInl L) (ContinuousLinearMap.lsmul ℝ ℂ).flip
    (fun y φ₀ σ₀ ↦ (s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ₀ ⊗ₜ[ℂ] σ₀))
    (s.contMDiff_fiberwiseMap_twistInl.of_le ENat.LEInfty.out)
    (fun y p q ψ z ↦ (s.halfSpinorBundleTwistEquiv_symm_tmul L o hQ b ρ hρ ε p q ψ z).trans
      (by rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply])) hφ hσ

/-- **The contraction of a `C^n` section of `W^ε(s) ⊗ E` with a `C^n` section of `W^ε(s)` is
`C^n`.** Let `φ` and `ψ` be sections of `W^ε(s)` and `W^ε(s.twist L) ≃ W^ε(s) ⊗ E` that are `C^n`
at `x`, for the line `E = L ×_{U(1)} ℂ`. A section `α` of `E` with `⟪z, α⟫ = ⟪φ ⊗ z, ψ⟫` for every
`z ∈ E` is `C^n` at `x`. -/
theorem contMDiffAt_of_inner_eq_inner_halfSpinorBundleTwistEquiv_symm_tmul
    {ψ : ∀ y, (s.twist L).halfSpinorBundle o hQ b ρ hρ ε y}
    {α : ∀ y, AssociatedBundle Circle L ℂ y}
    (hφ : ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (φ y)) x)
    (hψ : ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) n
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x)
    (hα : ∀ y (z : AssociatedBundle Circle L ℂ y), ⟪z, α y⟫_ℂ =
      ⟪(s.halfSpinorBundleTwistEquiv L o hQ b ρ hρ ε y).symm (φ y ⊗ₜ[ℂ] z), ψ y⟫_ℂ) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, ℂ)) n (fun y ↦ TotalSpace.mk' ℂ y (α y)) x := by
  have := fun y ↦ nonempty_fiber_of_nonempty Circle L y
  -- The section of `E` with coordinate `1` in the trivialization at `x`.
  let σ₀ : ∀ y, AssociatedBundle Circle L ℂ y := fun y ↦
    AssociatedBundle.mk Circle ((trivializationAt Circle L x).symm y 1) 1
  have hbase : ∀ᶠ y in nhds x, y ∈ (trivializationAt Circle L x).baseSet :=
    (trivializationAt Circle L x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt Circle L x)
  have hcoord : ∀ y ∈ (trivializationAt Circle L x).baseSet,
      (trivializationAt ℂ (AssociatedBundle Circle L ℂ) x ⟨y, σ₀ y⟩).2 = 1 := fun y hy ↦
    AssociatedBundle.trivializationAt_mk_symm_one_snd hy 1
  have hσ₀ : ContMDiffAt IB (IB.prod 𝓘(ℝ, ℂ)) n (fun y ↦ TotalSpace.mk' ℂ y (σ₀ y)) x := by
    rw [contMDiffAt_section_iff]
    exact (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq (hbase.mono hcoord)
  rw [contMDiffAt_section_iff]
  refine ((contMDiffAt_halfSpinorBundleTwistEquiv_symm_tmul o hQ b ρ hρ ε hφ
    hσ₀).inner_associatedBundle (𝕜 := ℂ) hψ).congr_of_eventuallyEq (hbase.mono fun y hy ↦ ?_)
  dsimp only
  rw [← hα, ← AssociatedBundle.inner_trivializationAt (𝕜' := ℂ) hy, hcoord y hy]
  simp

end TauCeti.SpinCStructure
