/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Contour.Cycle.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix

/-!
# Matrix-valued contour integrals

For complex matrices with the Euclidean operator norm, cycle integration commutes with
entry evaluation and block assembly when the integrands are continuous on the trace.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Contour.Cycle

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {Γ : Cycle}

/-- Each entry of the integral of a matrix-valued function continuous on the trace
is the integral of that entry. -/
theorem integral_matrix_apply {g : ℂ → Matrix m n ℂ}
    (hg : ContinuousOn g (Cycle.trace Γ)) (i : m) (j : n) :
    integral g Γ i j = integral (fun z ↦ g z i j) Γ :=
  (integral_comp_comm (fun _ h ↦ intervalIntegrable_of_mem_support hg h)
    (entryContinuousLinearMap ℂ ℂ i j)).symm

/-- The cycle integral of a block matrix whose four blocks are continuous on the trace
is the block matrix of their integrals. -/
theorem integral_fromBlocks {l o : Type*} [Fintype l] [Fintype o] [DecidableEq l]
    {A : ℂ → Matrix m n ℂ} {B : ℂ → Matrix m l ℂ}
    {C : ℂ → Matrix o n ℂ} {D : ℂ → Matrix o l ℂ}
    (hA : ContinuousOn A (Cycle.trace Γ)) (hB : ContinuousOn B (Cycle.trace Γ))
    (hC : ContinuousOn C (Cycle.trace Γ)) (hD : ContinuousOn D (Cycle.trace Γ)) :
    integral (fun z ↦ fromBlocks (A z) (B z) (C z) (D z)) Γ =
      fromBlocks (integral A Γ) (integral B Γ) (integral C Γ) (integral D Γ) := by
  have h : ContinuousOn (fun z ↦ fromBlocks (A z) (B z) (C z) (D z)) (Cycle.trace Γ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuousOn_iff_continuous_domRestrict.mp hA).matrix_fromBlocks
      (continuousOn_iff_continuous_domRestrict.mp hB)
      (continuousOn_iff_continuous_domRestrict.mp hC)
      (continuousOn_iff_continuous_domRestrict.mp hD)
  ext (i | i) (j | j) <;>
    simp only [integral_matrix_apply h, integral_matrix_apply hA, integral_matrix_apply hB,
      integral_matrix_apply hC, integral_matrix_apply hD, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂]

end TauCeti.Contour.Cycle
