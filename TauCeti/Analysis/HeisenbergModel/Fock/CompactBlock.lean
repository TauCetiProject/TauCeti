/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.CompactBlock
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic

/-!
# The sign blocks of the Fock model and the compact block of `gl n`

The Fock model uses signatures `σ : n → ℤˣ` and the algebra `TauCeti.Fock.blockDiagonalSubalgebra σ`
of matrices commuting with `diag σ`. As a Lie algebra it is the compact block
`TauCeti.glCompactBlock` of the Boolean signature `i ↦ decide (σ i = 1)`.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The compact block for the Boolean signature of `σ` is the algebra of matrices commuting with
`diag σ`, as a Lie algebra. -/
theorem glCompactBlock_decide_eq_blockDiagonalSubalgebra {n : Type*} [Fintype n] [DecidableEq n]
    (σ : n → ℤˣ) :
    glCompactBlock (R := ℂ) (fun i ↦ decide (σ i = 1)) =
      lieSubalgebraOfSubalgebra ℂ (Matrix n n ℂ) (Fock.blockDiagonalSubalgebra σ) := by
  have h_iff (u v : ℤˣ) : (u = 1 ↔ v = 1) ↔ u = v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide
  ext A
  refine mem_glCompactBlock_iff.trans (Iff.trans ?_
    Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.symm)
  simp only [ne_eq, decide_eq_decide, h_iff]

end TauCeti
