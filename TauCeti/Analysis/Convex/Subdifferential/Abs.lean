/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Sign
import TauCeti.Basic.Real.Sign

/-!
# The sign is a subgradient of the absolute value

On `ℝ`, the sign `Real.sign x` (with `Real.sign 0 = 0`) satisfies the subgradient inequality
`|x| + ⟪Real.sign x, u - x⟫ ≤ |u|` of the absolute value at `x`, so it lies in the subdifferential
of `|·|` at `x` for the pairing `innerₗ ℝ`.

## Main results

* `Real.abs_add_inner_sign_le`: the subgradient inequality of the absolute value at the sign.
* `Real.sign_mem_subdifferential_abs`: the sign is a subgradient of the absolute value.
-/

public section

open scoped RealInnerProductSpace

open TauCeti

namespace Real

/-- The subgradient inequality of the absolute value at the sign. -/
theorem abs_add_inner_sign_le (x u : ℝ) : |x| + ⟪Real.sign x, u - x⟫ ≤ |u| := by
  rw [Real.inner_apply, ← le_sub_iff_add_le']
  simpa only [one_mul] using (Real.forall_mul_sub_le_mul_abs_sub_abs_iff zero_le_one).2
    ⟨fun _ ↦ (one_mul _).symm, fun _ ↦ Real.abs_sign_le_one x⟩ u

/-- The sign is a subgradient of the absolute value. -/
theorem sign_mem_subdifferential_abs (x : ℝ) :
    Real.sign x ∈ subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) x :=
  (mem_subdifferential_coe_iff _ _).2 fun u ↦ by
    simpa only [innerₗ_apply_apply, real_inner_comm] using abs_add_inner_sign_le x u

end Real
