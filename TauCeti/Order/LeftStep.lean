/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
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

* `Finset.leftStep_def`: the defining equation, as the supremum of a filtered finite set, the
  form in which `Finset.sum_tsub_sup_filter_lt` states the spacings of a finite set.
* `Finset.leftStep_le_iff`, `Finset.lt_leftStep_iff`: comparison of a left step with a point.
* `Finset.leftStep_lt`, `Finset.le_leftStep`: the left step at `t ≠ ⊥` is strictly below `t`, and
  above every point of `s` strictly below `t`.
* `Finset.leftStep_insert_of_le`, `Finset.leftStep_insert_of_lt`: the effect of inserting a point.
* `Finset.leftStep_filter_lt`, `Finset.leftStep_insert_filter_lt`: cutting a finite set at `t`
  changes no left step up to `t`.
* `Finset.leftStep_eq_of_covBy`: if `t` covers `p ∈ s`, the left step at `t` is `p`.
* `Finset.leftStep_eq_of_monotoneOn`: along a monotone enumeration of `insert ⊥ s`, the left
  step at the end of a strict step is its start.

## Provenance

The definition of `leftStep` is adapted from the file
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
  (s.filter (· < t)).sup id

/-- The defining equation of `leftStep`: it is the supremum of the points of `s` strictly below
`t`, which is `⊥` if there are none. -/
theorem leftStep_def (s : Finset ι) (t : ι) :
    leftStep s t = (s.filter (· < t)).sup id :=
  (rfl)

/-- A left step is below `a` exactly when all the points of `s` strictly below `t` are. -/
theorem leftStep_le_iff : leftStep s t ≤ a ↔ ∀ j ∈ s, j < t → j ≤ a := by
  simp [leftStep]

/-- A left step is strictly above `a` exactly when some point of `s` lies strictly between `a`
and `t`. -/
theorem lt_leftStep_iff : a < leftStep s t ↔ ∃ j ∈ s, j < t ∧ a < j := by
  simpa only [not_le, not_forall, exists_prop] using (leftStep_le_iff (s := s) (t := t)).not

/-- A left step is a point of the finite set or the bottom element. -/
theorem leftStep_mem_insert_bot (s : Finset ι) (t : ι) : leftStep s t ∈ insert ⊥ s :=
  sup_induction (p := (· ∈ insert ⊥ s)) (mem_insert_self _ _) (fun _ hx _ hy ↦ max_rec' _ hx hy)
    fun _ hj ↦ mem_insert_of_mem (mem_of_mem_filter _ hj)

/-- Every point of `s` strictly below `t` is below the left step at `t`. -/
theorem le_leftStep (ha : a ∈ s) (hat : a < t) : a ≤ leftStep s t :=
  leftStep_le_iff.1 le_rfl a ha hat

/-- The left step at `t` is at most `t`. -/
theorem leftStep_le (s : Finset ι) (t : ι) : leftStep s t ≤ t :=
  leftStep_le_iff.2 fun _ _ h ↦ h.le

/-- The left step at `t ≠ ⊥` is strictly below `t`. -/
theorem leftStep_lt (ht : t ≠ ⊥) : leftStep s t < t :=
  (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 ht)).2 fun _ hj ↦ (mem_filter.1 hj).2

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

/-- Keeping only the points of a finite set strictly below `t` changes no left step at the times up
to `t`. -/
@[simp]
theorem leftStep_filter_lt (s : Finset ι) (h : a ≤ t) :
    leftStep (s.filter (· < t)) a = leftStep s a := by
  rw [leftStep_def, leftStep_def, filter_filter]
  exact congrArg (sup · id) (filter_congr fun _ _ ↦ and_iff_right_of_imp fun hx ↦ hx.trans_le h)

/-- Cutting a finite set at `t`, that is keeping its points strictly below `t` and adding `t`,
changes no left step at the times up to `t`. -/
theorem leftStep_insert_filter_lt (s : Finset ι) (h : a ≤ t) :
    leftStep (insert t (s.filter (· < t))) a = leftStep s a := by
  rw [leftStep_insert_of_le h, leftStep_filter_lt s h]

/-- If `t` covers a point `p` of the finite set, the left step at `t` is `p`. -/
theorem leftStep_eq_of_covBy (hp : p ∈ s) (h : p ⋖ t) : leftStep s t = p :=
  (h.le_of_lt (leftStep_lt h.lt.ne_bot)).antisymm (le_leftStep hp h.lt)

/-- Let `u 0 ≤ u 1 ≤ ⋯ ≤ u n` run through the points of `insert ⊥ s`, possibly with repetitions.
If `u i < u (i + 1)`, the left step at `u (i + 1)` is `u i`. -/
theorem leftStep_eq_of_monotoneOn (s : Finset ι) {u : ℕ → ι} {n i : ℕ}
    (hu : MonotoneOn u (Set.Iic n)) (hus : u '' Set.Iic n = insert ⊥ (s : Set ι)) (hi : i < n)
    (hlt : u i < u (i + 1)) : leftStep s (u (i + 1)) = u i := by
  refine le_antisymm (leftStep_le_iff.2 fun j hj hji ↦ ?_) ?_
  · obtain ⟨m, hm, rfl⟩ := hus.ge (Set.mem_insert_of_mem ⊥ (mem_coe.2 hj))
    exact hu hm hi.le (Nat.le_of_lt_succ (lt_of_not_ge fun h ↦ hji.not_ge (hu hi hm h)))
  · obtain h | h := hus.le (Set.mem_image_of_mem u hi.le)
    · exact h ▸ bot_le
    · exact le_leftStep h hlt

end Finset
