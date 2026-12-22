/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL` and `Pi.single` occur in the statement below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Functions supported on invertible matrices as sums of point indicators

Let `R` be a finite ring. A function `f` on `n × n` matrices over `R` that vanishes off `GL_n(R)`
is the sum over `y ∈ GL_n(R)` of `f(y)` times the indicator of `y`
(`Matrix.eq_sum_smul_single_of_isUnit`).

## Attribution

Adapted from the proof of `New.Rows.detPeriod_eq_stdClassSum_sum` in
`src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is the step for `χ ∘ det`.
-/

public section

namespace Matrix

/-- A function on square matrices over a finite ring that vanishes off `GL_n` is the sum over
`y ∈ GL_n` of its value at `y` times the indicator of `y`. -/
theorem eq_sum_smul_single_of_isUnit {n R M : Type*} [Fintype n] [DecidableEq n] [Ring R]
    [Fintype R] [DecidableEq R] [NonAssocSemiring M] (f : Matrix n n R → M)
    (hf : ∀ x, ¬IsUnit x → f x = 0) :
    f = ∑ y : GL n R, f (y : Matrix n n R) • Pi.single (y : Matrix n n R) 1 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp only [Units.val_inj]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · rw [hf x hx]
    refine (Finset.sum_eq_zero fun y _ ↦ ite_eq_right ?_).symm
    rintro rfl
    exact hx y.isUnit

end Matrix
