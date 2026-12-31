/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HyperbolicParabolic.ShizutaKawashima
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The Shizuta–Kawashima condition for the viscous `p`-system

The linearization of the viscous `p`-system at a state with sound speed `c` is the system
`A₀ ∂ₜw + A¹ ∂ₓw = B ∂ₓ²w` with `A₀ = diag(c², 1)`, `A¹ = [[0, -c²], [-c², 0]]` and
`B = diag(0, μ)`.
Only the second equation is dissipative, but for `c ≠ 0` and `μ ≠ 0` the Shizuta–Kawashima condition
holds: the kernel of `B` is spanned by `(1, 0)`, which is not an eigenvector of `A₀⁻¹ A¹`.

The condition fails when a decoupled transport equation `∂ₜz + ∂ₓz = 0` is added to the system.
-/

namespace TauCeti.Examples

open Matrix

/-- The linearized viscous `p`-system satisfies the Shizuta–Kawashima condition. -/
example {c μ : ℝ} (hc : c ≠ 0) (hμ : μ ≠ 0) :
    ShizutaKawashimaCondition (ι := Fin 1) !![c ^ 2, 0; 0, 1] (fun _ ↦ !![0, -c ^ 2; -c ^ 2, 0])
      (of fun p q ↦ !![0, 0; 0, μ] p.1 q.1) := by
  refine shizutaKawashimaCondition_iff.2 fun σ hσ φ hφ hB ν hA ↦ hφ ?_
  have hσ0 : σ 0 ≠ 0 := fun h ↦ hσ (by ext i; fin_cases i; exact h)
  have h₁ : φ 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, hσ0, hμ] using congrFun hB 1
  have h₀ : φ 0 = 0 := by
    simpa [advectionSymbol_def, mulVec, dotProduct, Fin.sum_univ_two, hσ0, hc, h₁] using
      congrFun hA 1
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- With a decoupled transport equation the Shizuta–Kawashima condition fails. -/
example (c μ : ℝ) :
    ¬ ShizutaKawashimaCondition (ι := Fin 1) !![c ^ 2, 0, 0; 0, 1, 0; 0, 0, 1]
      (fun _ ↦ !![0, -c ^ 2, 0; -c ^ 2, 0, 0; 0, 0, 1])
      (of fun p q ↦ !![0, 0, 0; 0, μ, 0; 0, 0, 0] p.1 q.1) := by
  intro h
  refine shizutaKawashimaCondition_iff.1 h (EuclideanSpace.single 0 1) (by simp) ![0, 0, 1]
    (fun h ↦ by simpa using congrFun h 2) ?_ 1 ?_
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [advectionSymbol_def, mulVec, dotProduct, Fin.sum_univ_three]

end TauCeti.Examples
