/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Cover

/-!
# Left steps along a finite set

For a finite set `s` in a linear order with a bottom element, `Finset.leftStep s t` is the largest
point of `insert ⊥ s` strictly below `t`, and `⊥` when `t = ⊥`. The function `leftStep s` is a
monotone step function, constant on the intervals `(a, b]` between consecutive points of
`insert ⊥ s`. Composing a function `f` with it samples `f` at a point of `insert ⊥ s`: at a time
`t ≠ ⊥` this point is strictly before `t`, so that the sampled function depends on the strict past
only, and at `⊥` the sampled value is `f ⊥`.

## Main definitions

* `Finset.leftStep s t`: the largest point of `insert ⊥ s` strictly below `t`, or `⊥`.

## Main statements

* `Finset.leftStep_def`: the defining equation, as the maximum of a filtered finite set.
* `Finset.leftStep_le_iff`, `Finset.lt_leftStep_iff`: comparison of a left step with a point.
* `Finset.leftStep_lt`, `Finset.le_leftStep`: the left step at `t ≠ ⊥` is strictly below `t`, and
  above every point of `s` strictly below `t`.
* `Finset.leftStep_insert_of_le`, `Finset.leftStep_insert_of_lt`: the effect of inserting a point.
* `Finset.leftStep_eq_of_covBy`: if `t` covers `p ∈ s`, the left step at `t` is `p`.

## Provenance

The definition of `leftStep` is taken from the file
`BrownianMotion/StochasticIntegral/Predictable.lean` of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, by Kexing Ying,
Greg Neustroev and Shehzad Hathi, at commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`.
-/

public section

namespace Finset

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] {s s' : Finset ι} {a p t : ι}

/-- `leftStep s t` is the largest point of `insert ⊥ s` strictly below `t`, or `⊥` if there is
none, that is if `t = ⊥`. -/
def leftStep (s : Finset ι) (t : ι) : ι :=
  (insert ⊥ {j ∈ s | j < t}).max' (insert_nonempty _ _)

/-- The defining equation of `leftStep`: it is the maximum of `⊥` and the points of `s` strictly
below `t`. -/
theorem leftStep_def (s : Finset ι) (t : ι) :
    leftStep s t = (insert ⊥ {j ∈ s | j < t}).max' (insert_nonempty _ _) :=
  (rfl)

/-- A left step is below `a` exactly when all the points of `s` strictly below `t` are. -/
theorem leftStep_le_iff : leftStep s t ≤ a ↔ ∀ j ∈ s, j < t → j ≤ a := by
  simp [leftStep, max'_le_iff]

/-- A left step is strictly above `a` exactly when some point of `s` lies strictly between `a`
and `t`. -/
theorem lt_leftStep_iff : a < leftStep s t ↔ ∃ j ∈ s, j < t ∧ a < j := by
  simpa only [not_le, not_forall, exists_prop] using (leftStep_le_iff (s := s) (t := t)).not

/-- A left step is a point of the finite set or the bottom element. -/
theorem leftStep_mem_insert_bot (s : Finset ι) (t : ι) : leftStep s t ∈ insert ⊥ s :=
  insert_subset_insert _ (filter_subset _ _) (max'_mem _ _)

/-- Every point of `s` strictly below `t` is below the left step at `t`. -/
theorem le_leftStep (ha : a ∈ s) (hat : a < t) : a ≤ leftStep s t :=
  leftStep_le_iff.1 le_rfl a ha hat

/-- The left step at `t` is at most `t`. -/
theorem leftStep_le (s : Finset ι) (t : ι) : leftStep s t ≤ t :=
  leftStep_le_iff.2 fun _ _ h ↦ h.le

/-- The left step at `t ≠ ⊥` is strictly below `t`. -/
theorem leftStep_lt (ht : t ≠ ⊥) : leftStep s t < t :=
  (max'_lt_iff _ _).2 (by simp [bot_lt_iff_ne_bot, ht])

@[simp]
theorem leftStep_bot (s : Finset ι) : leftStep s ⊥ = ⊥ :=
  le_bot_iff.1 (leftStep_le s ⊥)

@[simp]
theorem leftStep_empty (t : ι) : leftStep ∅ t = ⊥ :=
  le_bot_iff.1 (leftStep_le_iff.2 (by simp))

/-- The left step is monotone in time. -/
theorem leftStep_mono (s : Finset ι) : Monotone (leftStep s) := fun _ _ h ↦
  leftStep_le_iff.2 fun _ hj hjt ↦ le_leftStep hj (hjt.trans_le h)

/-- Left steps along a larger finite set are larger. -/
theorem leftStep_le_leftStep_of_subset (h : s ⊆ s') (t : ι) : leftStep s t ≤ leftStep s' t :=
  leftStep_le_iff.2 fun _ hj hjt ↦ le_leftStep (h hj) hjt

/-- Inserting a point changes no left step at the times up to that point. -/
@[simp]
theorem leftStep_insert_of_le (h : t ≤ a) : leftStep (insert a s) t = leftStep s t :=
  eq_of_forall_ge_iff fun c ↦ by simp [leftStep_le_iff, h.not_gt]

/-- Inserting a point strictly below `t` replaces the left step at `t` by its maximum with that
point. -/
@[simp]
theorem leftStep_insert_of_lt (h : a < t) :
    leftStep (insert a s) t = max a (leftStep s t) :=
  eq_of_forall_ge_iff fun c ↦ by simp [leftStep_le_iff, h]

/-- After inserting a point `a` larger than all the others, the left step at every time strictly
after `a` is `a`. -/
theorem leftStep_insert_of_forall_lt (hs : ∀ j ∈ s, j < a) (h : a < t) :
    leftStep (insert a s) t = a := by
  rw [leftStep_insert_of_lt h, max_eq_left (leftStep_le_iff.2 fun j hj _ ↦ (hs j hj).le)]

/-- If `t` covers a point `p` of the finite set, the left step at `t` is `p`. -/
theorem leftStep_eq_of_covBy (hp : p ∈ s) (h : p ⋖ t) : leftStep s t = p :=
  (h.le_of_lt (leftStep_lt h.lt.ne_bot)).antisymm (le_leftStep hp h.lt)

end Finset
