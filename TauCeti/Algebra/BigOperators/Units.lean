/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Aˣ` and `Pi.single` occur in the statement below.
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Functions supported on the units as sums of point indicators

Let `A` be a finite monoid. A function `f` on `A` that vanishes off the units of `A` is the sum
over `y ∈ Aˣ` of `f(y)` times the indicator of `y`
(`TauCeti.eq_sum_units_smul_single_of_support_subset`). For `A` the `n × n` matrices over a finite
ring, the units are `GL_n`.

## Attribution

Adapted from the proof of `New.Rows.detPeriod_eq_stdClassSum_sum` in
`src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is the step for `χ ∘ det` on
`GL_n`.
-/

public section

namespace TauCeti

/-- A function on a finite monoid whose support lies in the units is the sum over the units `y`
of its value at `y` times the indicator of `y`. -/
theorem eq_sum_units_smul_single_of_support_subset {A M : Type*} [Monoid A] [Fintype A]
    [DecidableEq A] [NonAssocSemiring M] (f : A → M)
    (hf : Function.support f ⊆ {x | IsUnit x}) :
    f = ∑ y : Aˣ, f y • Pi.single (y : A) 1 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp only [Units.val_inj]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · rw [Function.notMem_support.1 fun h ↦ hx (hf h)]
    refine (Finset.sum_eq_zero fun y _ ↦ ite_eq_right ?_).symm
    rintro rfl
    exact hx y.isUnit

end TauCeti
