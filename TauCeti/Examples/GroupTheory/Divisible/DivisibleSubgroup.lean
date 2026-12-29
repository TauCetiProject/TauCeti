/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.GroupTheory.Divisible.DivisibleSubgroup

/-!
# Checks for the subgroup of elements divisible by every positive integer

* `div ℚ` and `div (ℚ/ℤ)` are the whole groups, while `div ℤ = 0` and `div (ℤ/4) = 0`.
* `div (ℚ × ℤ/4) = ℚ × 0`.
* In `ℤ/4` the subgroup `T = 2A` is killed by `2`, but `T ⊓ 2A = T` is not `div (ℤ/4) = 0`: a
  modulus annihilating `T` need not be one at which the intersections `T ⊓ m A` reach `div A`.
* In `ℤ/8` with `T = 4A`, the intersections `T ⊓ 2^ν A` equal `T` for `ν < 3` (shown at `ν = 1`)
  and vanish at `ν = 3`, so repeated equal intersections give no stabilization bound.
-/

namespace TauCeti.Examples.DivisibleSubgroup

open TauCeti.AddCommGroup

example : divisibleSubgroup ℚ = ⊤ := divisibleSubgroup_eq_top

example : divisibleSubgroup (AddCircle (1 : ℚ)) = ⊤ := divisibleSubgroup_eq_top

example : divisibleSubgroup ℤ = ⊥ := divisibleSubgroup_int

example : divisibleSubgroup (ZMod 4) = ⊥ := divisibleSubgroup_eq_bot_of_residuallyFinite

example : divisibleSubgroup (ℚ × ZMod 4) = (⊤ : AddSubgroup ℚ).prod ⊥ := by
  simp

example : (∀ t ∈ (nsmulAddMonoidHom (α := ZMod 4) 2).range, 2 • t = 0) ∧
    (nsmulAddMonoidHom (α := ZMod 4) 2).range ⊓ (nsmulAddMonoidHom (α := ZMod 4) 2).range ≠
      divisibleSubgroup (ZMod 4) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    revert y
    decide
  · rw [inf_idem, divisibleSubgroup_eq_bot_of_residuallyFinite, Ne, AddSubgroup.eq_bot_iff_forall]
    exact fun h ↦ absurd (h 2 ⟨1, by decide⟩) (by decide)

example : (nsmulAddMonoidHom (α := ZMod 8) 4).range ⊓ (nsmulAddMonoidHom (α := ZMod 8) 2).range =
    (nsmulAddMonoidHom (α := ZMod 8) 4).range := by
  ext x
  simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  revert x
  decide

example : (nsmulAddMonoidHom (α := ZMod 8) 4).range ⊓ (nsmulAddMonoidHom (α := ZMod 8) 8).range =
    ⊥ := by
  ext x
  simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply,
    AddSubgroup.mem_bot]
  revert x
  decide

end TauCeti.Examples.DivisibleSubgroup
