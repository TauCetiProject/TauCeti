/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.ControlledClosure

/-!
# Successive approximation for additive maps of normed groups

Let `f : X → G` be a bounded additive map from a complete normed group to a normed group, and let
`j : D → X` be additive. Suppose that every `f (j u)` is the image of an element whose norm is at
most a fixed multiple of `‖f (j u)‖`. Then every limit of elements `f (j u)` is in the range of `f`
(`AddMonoidHom.exists_apply_eq_of_mem_closure_range`). This is Mathlib's
`controlled_closure_of_complete` for the subgroup of all `f (j u)`, the range of an additive map,
without a sign condition on the constants (and without the norm bound on the preimage).
-/

public section

namespace AddMonoidHom

/-- **Successive approximation.** Let `f : X → G` be additive and bounded on a complete normed group
`X`, and let `j : D → X` be additive, such that every `f (j u)` is the image of an element with norm
at most `C ‖f (j u)‖`. Then every element of the closure of the set of all `f (j u)` is in the range
of `f`. -/
theorem exists_apply_eq_of_mem_closure_range {X G D : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [NormedAddCommGroup G] [AddCommGroup D] (f : X →+ G) {B C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B * ‖x‖) (j : D →+ X)
    (hC : ∀ u, ∃ x, f x = f (j u) ∧ ‖x‖ ≤ C * ‖f (j u)‖) {g : G}
    (hg : g ∈ closure (Set.range fun u ↦ f (j u))) : ∃ x, f x = g := by
  have hsurj : (f.mkNormedAddGroupHom B hf).SurjectiveOnWith (f.comp j).range (|C| + 1) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, hx, hxC⟩ := hC u
    refine ⟨x, hx, hxC.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    linarith [le_abs_self C]
  obtain ⟨x, hx, -⟩ := controlled_closure_of_complete (by positivity) one_pos hsurj g hg
  exact ⟨x, hx⟩

end AddMonoidHom
