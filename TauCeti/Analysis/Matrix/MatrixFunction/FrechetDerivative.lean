/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MatrixFunction.HolomorphicCalculus
import TauCeti.Analysis.Contour.Cycle.Matrix
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.ResolventDerivative
import TauCeti.LinearAlgebra.Matrix.Block.Resolvent

/-!
# The Fréchet derivative of a holomorphic matrix function

For a complex matrix `A` and a function `f` holomorphic near its spectrum, the derivative of
`A ↦ f(A)` in direction `H` is the upper right block of `f` on the block matrix with diagonal
blocks `A`, upper right block `H` and lower left block zero.

A single contour cycle works for all nearby matrices. On its compact trace the resolvent
is the inverse of the continuous function `z ↦ z I - A`. Differentiate inversion in the
Banach algebra of continuous functions, then apply the bounded linear operation of integration
against `f`. This gives the integral of `f(z) R(z) H R(z)`, where `R(z) = (z I - A)⁻¹`.
The same product occurs in the resolvent of the block matrix.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 3.8.
-/

public section

open Complex Filter Set TauCeti TauCeti.Contour
open scoped Real Topology Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a cycle surrounding the spectrum of `A`, the derivative is given by the integral
of the resolvent with the direction inserted. -/
theorem exists_hasFDerivAt_matrixFunction_integral (A : Matrix n n ℂ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hA : spectrum ℂ A ⊆ D) :
    ∃ (Γ : Cycle) (L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ), Γ.IsIn (D \ spectrum ℂ A) ∧
      Γ.IsNullHomologous D ∧ (∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = 1) ∧
      HasFDerivAt (matrixFunction f) L A ∧ ∀ H,
        L H = (2 * π * I)⁻¹ •
          Cycle.integral (fun z => f z • (resolvent A z * H * resolvent A z)) Γ := by
  obtain ⟨Γ, hn, hΓ⟩ := Cycle.exists_cycle_eventually_surrounding_spectrum A hD hA
  obtain ⟨hi, hw⟩ := hΓ.self_of_nhds
  have hc := hf.continuousOn.mono ((Cycle.isIn_iff.mp hi).trans sdiff_subset)
  obtain ⟨L, hd, he⟩ := Cycle.exists_hasFDerivAt_integral_smul_resolvent hc
    (a := A) (hi.mono fun _ hz => spectrum.notMem_iff.mp hz.2)
  refine ⟨Γ, _, hi, hn, hw, (hd.const_smul ((2 * π * I)⁻¹)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hΓ] with B hb
    exact matrixFunction_eq_integral B hD hf Γ hb.1 hn hb.2
  · intro H
    rw [_root_.smul_apply, he]

/-- **Fréchet derivative of a holomorphic matrix function.** No diagonalizability
assumption is needed. The upper right block gives the derivative in direction `H`. -/
theorem exists_hasFDerivAt_matrixFunction (A : Matrix n n ℂ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hA : spectrum ℂ A ⊆ D) :
    ∃ L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ, HasFDerivAt (matrixFunction f) L A ∧
      ∀ H, matrixFunction f (fromBlocks A H 0 A) =
        fromBlocks (matrixFunction f A) (L H) 0 (matrixFunction f A) := by
  obtain ⟨Γ, L, hi, hn, hw, hd, he⟩ := exists_hasFDerivAt_matrixFunction_integral A hD hf hA
  refine ⟨L, hd, fun H => ?_⟩
  have hs : spectrum ℂ (fromBlocks A H 0 A) = spectrum ℂ A := by
    rw [spectrum_fromBlocks_zero₂₁, union_self]
  have ha : Γ.IsIn (resolventSet ℂ A) := hi.mono fun _ hz => spectrum.notMem_iff.mp hz.2
  have hR := Cycle.continuousOn_resolvent ha
  have hc := hf.continuousOn.mono ((Cycle.isIn_iff.mp hi).trans sdiff_subset)
  have hH : ContinuousOn (fun _ => H) (Cycle.trace Γ) := continuousOn_const
  have hg : ContinuousOn (fun z => f z • resolvent A z) (Cycle.trace Γ) := hc.smul hR
  have hh : ContinuousOn (fun z => f z • (resolvent A z * H * resolvent A z)) (Cycle.trace Γ) :=
    hc.smul ((hR.mul hH).mul hR)
  rw [matrixFunction_eq_integral (fromBlocks A H 0 A) hD hf Γ (by rwa [hs]) hn (by rwa [hs]),
    matrixFunction_eq_integral A hD hf Γ hi hn hw, he H]
  have hzero : Cycle.integral (fun _ ↦ (0 : Matrix n n ℂ)) Γ = 0 := by
    simpa using Cycle.integral_smul (0 : ℂ) (fun _ : ℂ ↦ (1 : Matrix n n ℂ)) Γ
  have hb := Cycle.integral_fromBlocks (C := fun _ ↦ (0 : Matrix n n ℂ))
    hg hh continuousOn_const hg
  rw [hzero] at hb
  simp_rw [resolvent_fromBlocks_zero₂₁_self, fromBlocks_smul, smul_zero]
  rw [hb, fromBlocks_smul, smul_zero]

end Matrix
