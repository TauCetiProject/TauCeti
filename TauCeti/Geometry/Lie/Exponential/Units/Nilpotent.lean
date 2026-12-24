/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# One-parameter subgroups through unipotent units

The exponential of the finite logarithm of a unipotent unit recovers that unit.
Each real multiple of this logarithm exponentiates to a unipotent unit.
-/

public section

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

/-- The exponential of the finite logarithm of a unipotent unit is that unit. -/
@[simp] theorem _root_.IsNilpotent.expUnit_log {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {g : Rˣ} (hn : IsNilpotent (g.val - 1)) :
    expUnit (IsNilpotent.log g.val) = g := by
  apply Units.ext
  rw [expUnit_coe, hn.isNilpotent_log.normedSpace_exp_eq_exp, hn.exp_log]

/-- Each unipotent unit is the exponential of an element whose real multiples
also exponentiate to unipotent units. -/
theorem _root_.IsNilpotent.exists_expUnit_eq {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {g : Rˣ} (hn : IsNilpotent (g.val - 1)) :
    ∃ X : R, expUnit X = g ∧ ∀ t : ℝ, IsNilpotent ((expUnit (t • X)).val - 1) := by
  refine ⟨IsNilpotent.log g.val, hn.expUnit_log, fun t ↦ ?_⟩
  have h := hn.isNilpotent_log.smul t
  rw [expUnit_coe, h.normedSpace_exp_eq_exp]
  exact h.isNilpotent_exp_sub_one

end TauCeti
