/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Contour.Cycle.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Matrix-valued contour integrals

For complex matrices with the Euclidean operator norm, cycle integration commutes with
entry evaluation, submatrices and block assembly when the contour integrand is interval-integrable
along each curve in the support of the cycle. Continuity on the trace suffices by
`TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support`.
-/

public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Contour.Cycle

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {Γ : Cycle}

/-- Entry evaluation commutes with cycle integration if the contour integrand is
interval-integrable on each supporting curve. -/
theorem integral_matrix_apply {g : ℂ → Matrix m n ℂ}
    (hg : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable (fun t ↦ deriv γ t • g (γ t)) volume γ.a γ.b) (i : m) (j : n) :
    integral g Γ i j = integral (fun z ↦ g z i j) Γ :=
  (integral_comp_comm hg (entryContinuousLinearMap ℂ ℂ i j)).symm

/-- Taking a submatrix commutes with integration along a cycle. The row and column
maps may repeat indices. -/
theorem integral_submatrix {l o : Type*} [Fintype l] [Fintype o] [DecidableEq o]
    {g : ℂ → Matrix m n ℂ} (hg : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable (fun t ↦ deriv γ t • g (γ t)) volume γ.a γ.b) (r : l → m) (c : o → n) :
    (integral g Γ).submatrix r c = integral (fun z ↦ (g z).submatrix r c) Γ := by
  simpa only [LinearMap.coe_toContinuousLinearMap', submatrixLinearMap_apply] using
    (integral_comp_comm hg (submatrixLinearMap ℂ r c).toContinuousLinearMap).symm

/-- Integration acts blockwise when the contour integrand of the assembled matrix is
interval-integrable on each supporting curve. -/
theorem integral_fromBlocks {l o : Type*} [Fintype l] [Fintype o] [DecidableEq l]
    {A : ℂ → Matrix m n ℂ} {B : ℂ → Matrix m l ℂ}
    {C : ℂ → Matrix o n ℂ} {D : ℂ → Matrix o l ℂ}
    (h : ∀ γ ∈ FreeAddCommGroup.support Γ, IntervalIntegrable
      (fun t ↦ deriv γ t • fromBlocks (A (γ t)) (B (γ t)) (C (γ t)) (D (γ t))) volume γ.a γ.b) :
    integral (fun z ↦ fromBlocks (A z) (B z) (C z) (D z)) Γ =
      fromBlocks (integral A Γ) (integral B Γ) (integral C Γ) (integral D Γ) := by
  let g := fun z ↦ fromBlocks (A z) (B z) (C z) (D z)
  rw [ext_iff_blocks]
  exact ⟨integral_submatrix (g := g) h Sum.inl Sum.inl,
    integral_submatrix (g := g) h Sum.inl Sum.inr,
    integral_submatrix (g := g) h Sum.inr Sum.inl,
    integral_submatrix (g := g) h Sum.inr Sum.inr⟩

end TauCeti.Contour.Cycle
