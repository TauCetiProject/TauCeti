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
against `f`. With `R(z) = (z I - A)⁻¹`, the derivative is
`Df(A)[H] = (2πi)⁻¹ ∫Γ f(z) R(z) H R(z) dz`. The product `R(z) H R(z)` is the upper right
block of the block matrix's resolvent.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 3.8.
-/

public section

open Complex Filter Set TauCeti TauCeti.Contour
open scoped Real Topology Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `f` is holomorphic on an open neighbourhood `D` of the spectrum of `A`, there is a cycle
`Γ` in `D` that avoids the spectrum, is null-homologous in `D` and winds once around each
eigenvalue. For this cycle, the Fréchet derivative of `matrixFunction f` at `A` is
`H ↦ (2πi)⁻¹ ∫Γ f(z) R(z) H R(z) dz`, where `R(z) = (z I - A)⁻¹`. -/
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
  obtain ⟨L, hd, he⟩ := Cycle.exists_hasFDerivAt_integral_smul_resolvent (f := f)
    (fun _ h ↦ Cycle.intervalIntegrable_of_mem_support hc h) (a := A)
    (hi.mono fun _ hz => spectrum.notMem_iff.mp hz.2)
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
  have ha : Γ.IsIn (resolventSet ℂ (fromBlocks A H 0 A)) := by
    apply hi.mono
    intro z hz
    exact spectrum.notMem_iff.mp (by rw [hs]; exact hz.2)
  have hc := hf.continuousOn.mono ((Cycle.isIn_iff.mp hi).trans sdiff_subset)
  have hg : ContinuousOn (fun z ↦ f z • resolvent (fromBlocks A H 0 A) z) (Cycle.trace Γ) :=
    hc.smul (Cycle.continuousOn_resolvent ha)
  rw [matrixFunction_eq_integral (fromBlocks A H 0 A) hD hf Γ (by rwa [hs]) hn (by rwa [hs]),
    matrixFunction_eq_integral A hD hf Γ hi hn hw, he H]
  simp_rw [resolvent_fromBlocks_zero₂₁_self, fromBlocks_smul, smul_zero] at hg ⊢
  rw [Cycle.integral_fromBlocks, Cycle.integral_zero, fromBlocks_smul, smul_zero]
  exact fun _ h ↦ Cycle.intervalIntegrable_of_mem_support hg h

end Matrix
