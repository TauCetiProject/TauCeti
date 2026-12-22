/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Data.Int.Interval
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Discrete primitives along permutation orbits

If a permutation raises an integer coordinate by one, the slice at zero meets each orbit
once. Summing from that slice solves the difference equation on the entire product of
coefficient groups. In an ultrametric group this also works on bounded functions.
-/

public section

namespace Equiv.Perm

open _root_.Finset

variable {X E : Type*} (T : Perm X) (h : X → ℤ)

section
variable [AddCommGroup E]

/-- Signed sum of the values of `a` along the orbit, from the point indexed by zero
to the point indexed by `h x`, excluding the upper endpoint in each direction. -/
def orbitPrimitive (a : X → E) (x : X) : E :=
  ∑ j ∈ Ico 0 (h x), a ((T ^ (j - h x)) x) -
    ∑ j ∈ Ico (h x) 0, a ((T ^ (j - h x)) x)

/-- At each point the primitive is a finite signed sum, including at negative heights. -/
theorem orbitPrimitive_apply (a : X → E) (x : X) :
    T.orbitPrimitive h a x = ∑ j ∈ Ico 0 (h x), a ((T ^ (j - h x)) x) -
      ∑ j ∈ Ico (h x) 0, a ((T ^ (j - h x)) x) := (rfl)

/-- The primitive vanishes on the chosen slice. -/
@[simp]
theorem orbitPrimitive_eq_zero (a : X → E) {x : X} (hx : h x = 0) :
    T.orbitPrimitive h a x = 0 := by
  simp [orbitPrimitive_apply, hx]

/-- The orbit sum is a right inverse to the difference operator. -/
theorem orbitPrimitive_apply_sub (hh : ∀ x, h (T x) = h x + 1) (a : X → E) (x : X) :
    T.orbitPrimitive h a (T x) - T.orbitPrimitive h a x = a x := by
  have step (j : ℤ) : (T ^ (j - (h x + 1))) (T x) = (T ^ (j - h x)) x := by
    rw [← mul_apply, ← zpow_add_one, sub_add_eq_sub_sub, sub_add_cancel]
  rw [sub_eq_iff_eq_add', orbitPrimitive_apply, orbitPrimitive_apply, hh]
  simp only [step]
  simpa using sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero
    (fun j => a ((T ^ (j - h x)) x)) (h x)

end

/-- In an ultrametric group, summing from the zero slice does not enlarge a uniform bound. -/
theorem norm_orbitPrimitive_le [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {a : X → E} {C : ℝ} (ha : ∀ x, ‖a x‖ ≤ C) (x : X) :
    ‖T.orbitPrimitive h a x‖ ≤ C := by
  have hC := (norm_nonneg _).trans (ha x)
  rw [orbitPrimitive_apply]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_) <;>
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun _ _ => ha _

end Equiv.Perm
