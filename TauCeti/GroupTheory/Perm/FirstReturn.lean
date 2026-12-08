/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The first-return permutation on a summand

Let `σ` be a permutation of a finite sum `α ⊕ β`. Starting from `Sum.inl a`, the iterates of `σ`
come back to the left summand, at the latest after `orderOf σ` steps. The **first-return map**
sends `a` to the point of `α` where they first come back
(`Equiv.Perm.firstReturnInl`). It is a permutation of `α`: the cycles of `σ` with the points of
`β` skipped. This is the operation that deletes vertices from the cycles of a permutation, for
instance the auxiliary nodes through which a curve passes from one piece of a surface to another
when two pieces are glued together.

The first-return map keeps the cycle structure on the left summand: two points of `α` lie on one
cycle of the first-return map exactly when they lie on one cycle of `σ`
(`Equiv.Perm.sameCycle_firstReturnInl_iff`), so a cycle of `σ` on a set `s` gives a cycle of the
first-return map on the points of `α` in `s` (`Equiv.Perm.IsCycleOn.firstReturnInl`).

A function on `α ⊕ β` that is constant along each step of `σ` into `β` takes the same value at the
first-return predecessor of a point as at its `σ`-predecessor
(`Equiv.Perm.apply_inl_firstReturnInl_symm`). For curves cut into segments labelled by the regions
beside them, this says that deleting nodes along which the labels do not change does not change the
labels of the merged segments.

## Main definitions

* `Equiv.Perm.returnTimeInl`: the number of steps until the first return to the left summand.
* `Equiv.Perm.firstReturnInl`: the first-return permutation of the left summand.

## Main results

* `Equiv.Perm.inl_firstReturnInl_apply`: the first return is a power of `σ`.
* `Equiv.Perm.firstReturnInl_apply_of_apply_inl`: it agrees with `σ` when `σ` stays in `α`, and
  `Equiv.Perm.firstReturnInl_apply_of_apply_inr` skips one step through `β`.
* `Equiv.Perm.sameCycle_firstReturnInl_iff`: it has the cycles of `σ` on `α`.
* `Equiv.Perm.IsCycleOn.firstReturnInl`: a cycle of `σ` restricts to a cycle of it.
* `Equiv.Perm.apply_inl_firstReturnInl_symm`: labels constant along the skipped steps agree at the
  two predecessors.
-/

public section

namespace Equiv.Perm

open Function

variable {α β : Type*} [Finite α] [Finite β] (σ : Perm (α ⊕ β))

/-- The iterates of `σ` starting in the left summand return to it: after `orderOf σ` steps they are
back at the start. -/
theorem exists_pos_isLeft_pow_apply_inl (a : α) :
    ∃ k, 0 < k ∧ ((σ ^ k) (.inl a)).isLeft := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [pow_orderOf_eq_one]
  rfl

/-- The **first return time** of `a` to the left summand: the least `k > 0` such that
`σ ^ k` carries `Sum.inl a` into `α`. -/
noncomputable def returnTimeInl (a : α) : ℕ :=
  Nat.find (σ.exists_pos_isLeft_pow_apply_inl a)

theorem returnTimeInl_pos (a : α) : 0 < σ.returnTimeInl a :=
  (Nat.find_spec (σ.exists_pos_isLeft_pow_apply_inl a)).1

theorem isLeft_pow_returnTimeInl_apply (a : α) :
    ((σ ^ σ.returnTimeInl a) (.inl a)).isLeft :=
  (Nat.find_spec (σ.exists_pos_isLeft_pow_apply_inl a)).2

/-- Before the first return time, the iterates stay in the right summand. -/
theorem not_isLeft_pow_apply_of_lt {a : α} {i : ℕ} (hi : 0 < i) (h : i < σ.returnTimeInl a) :
    ¬ ((σ ^ i) (.inl a)).isLeft :=
  fun h' => Nat.find_min (σ.exists_pos_isLeft_pow_apply_inl a) h ⟨hi, h'⟩

/-- The first return time is at most every positive time at which the iterate is in `α`. -/
theorem returnTimeInl_le {a : α} {k : ℕ} (hk : 0 < k) (h : ((σ ^ k) (.inl a)).isLeft) :
    σ.returnTimeInl a ≤ k :=
  Nat.find_min' (σ.exists_pos_isLeft_pow_apply_inl a) ⟨hk, h⟩

/-- The first return of `σ` to the left summand, as a function. -/
private noncomputable def firstReturnInlFun (a : α) : α :=
  ((σ ^ σ.returnTimeInl a) (.inl a)).getLeft (σ.isLeft_pow_returnTimeInl_apply a)

private theorem inl_firstReturnInlFun (a : α) :
    (Sum.inl (σ.firstReturnInlFun a) : α ⊕ β) = (σ ^ σ.returnTimeInl a) (.inl a) :=
  Sum.inl_getLeft _ _

/-- Two points returning to the same point return after the same number of steps, so they are
equal. -/
private theorem firstReturnInlFun_injective : Injective σ.firstReturnInlFun := by
  have key : ∀ a b, σ.returnTimeInl a ≤ σ.returnTimeInl b →
      σ.firstReturnInlFun a = σ.firstReturnInlFun b → a = b := by
    intro a b hle hab
    have heq := congrArg (Sum.inl (β := β)) hab
    rw [inl_firstReturnInlFun, inl_firstReturnInlFun] at heq
    have hb : (Sum.inl a : α ⊕ β) = (σ ^ (σ.returnTimeInl b - σ.returnTimeInl a)) (.inl b) := by
      apply (σ ^ σ.returnTimeInl a).injective
      rw [heq, ← mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
    rcases Nat.eq_zero_or_pos (σ.returnTimeInl b - σ.returnTimeInl a) with h0 | hpos
    · rw [h0, pow_zero, one_apply] at hb
      exact Sum.inl_injective hb
    · exact absurd (hb ▸ rfl) (σ.not_isLeft_pow_apply_of_lt hpos
        (Nat.sub_lt (σ.returnTimeInl_pos b) (σ.returnTimeInl_pos a)))
  intro a b hab
  rcases le_total (σ.returnTimeInl a) (σ.returnTimeInl b) with h | h
  · exact key a b h hab
  · exact (key b a h hab.symm).symm

/-- The **first-return permutation** of `σ` on the left summand: it sends `a` to the first point
of `α` among `σ (inl a), σ² (inl a), …`. Its cycles are those of `σ` with the points of `β`
skipped. -/
noncomputable def firstReturnInl : Perm α :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp σ.firstReturnInlFun_injective)

/-- The first return is the iterate of `σ` at the first return time. -/
theorem inl_firstReturnInl_apply (a : α) :
    (Sum.inl (σ.firstReturnInl a) : α ⊕ β) = (σ ^ σ.returnTimeInl a) (.inl a) :=
  σ.inl_firstReturnInlFun a

/-- When `σ` carries `inl a` to a point of `α`, that point is the first return. -/
theorem firstReturnInl_apply_of_apply_inl {a b : α} (h : σ (.inl a) = .inl b) :
    σ.firstReturnInl a = b := by
  have h1 : σ.returnTimeInl a = 1 :=
    le_antisymm (σ.returnTimeInl_le one_pos (by simp [h])) (σ.returnTimeInl_pos a)
  have := σ.inl_firstReturnInl_apply a
  rw [h1, pow_one, h] at this
  exact Sum.inl_injective this

/-- When `σ` carries `inl a` to a point `inr b` of `β` and then to a point `inl c` of `α`, the
first return of `a` is `c`. -/
theorem firstReturnInl_apply_of_apply_inr {a c : α} {b : β} (h₁ : σ (.inl a) = .inr b)
    (h₂ : σ (.inr b) = .inl c) : σ.firstReturnInl a = c := by
  have h2 : (σ ^ 2) (.inl a) = .inl c := by rw [pow_two, mul_apply, h₁, h₂]
  have hle : σ.returnTimeInl a ≤ 2 := σ.returnTimeInl_le two_pos (by simp [h2])
  have hne : σ.returnTimeInl a ≠ 1 := fun h => by
    have := σ.isLeft_pow_returnTimeInl_apply a
    rw [h, pow_one, h₁] at this
    simp at this
  have ht : σ.returnTimeInl a = 2 := by have := σ.returnTimeInl_pos a; omega
  have := σ.inl_firstReturnInl_apply a
  rw [ht, h2] at this
  exact Sum.inl_injective this

/-- When `σ` carries `inl b` to `inl a`, the first-return predecessor of `a` is `b`. -/
theorem firstReturnInl_symm_apply_of_apply_inl {a b : α} (h : σ (.inl b) = .inl a) :
    σ.firstReturnInl.symm a = b := by
  rw [Equiv.symm_apply_eq, σ.firstReturnInl_apply_of_apply_inl h]

/-- A point and its first return lie on one cycle of `σ`. -/
theorem sameCycle_inl_firstReturnInl (a : α) :
    σ.SameCycle (.inl a) (.inl (σ.firstReturnInl a)) := by
  rw [inl_firstReturnInl_apply]
  exact sameCycle_pow_right.mpr (SameCycle.refl _ _)

/-- **The first-return permutation has the cycles of `σ` on the left summand.** -/
theorem sameCycle_firstReturnInl_iff {a b : α} :
    σ.firstReturnInl.SameCycle a b ↔ σ.SameCycle (.inl a) (.inl b) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact ih.trans (σ.sameCycle_inl_firstReturnInl _)
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    induction n using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, one_apply] at hn
        rw [Sum.inl_injective hn]
      · have hle : σ.returnTimeInl a ≤ n := σ.returnTimeInl_le hpos (by simp [hn])
        have hstep : (σ ^ (n - σ.returnTimeInl a)) (.inl (σ.firstReturnInl a)) = .inl b := by
          rw [inl_firstReturnInl_apply, ← mul_apply, ← pow_add, Nat.sub_add_cancel hle, hn]
        have := ih _ (Nat.sub_lt hpos (σ.returnTimeInl_pos a)) hstep
        exact sameCycle_apply_left.mp this

/-- **A cycle of `σ` restricts to a cycle of the first-return permutation** on its points in the
left summand. -/
theorem IsCycleOn.firstReturnInl {s : Set (α ⊕ β)} (h : σ.IsCycleOn s) :
    σ.firstReturnInl.IsCycleOn (Sum.inl ⁻¹' s) := by
  have hmaps : Set.MapsTo σ.firstReturnInl (Sum.inl ⁻¹' s) (Sum.inl ⁻¹' s) := by
    intro a ha
    rw [Set.mem_preimage, inl_firstReturnInl_apply, coe_pow]
    exact (h.1.mapsTo.iterate _) ha
  refine ⟨((Set.toFinite _).injOn_iff_bijOn_of_mapsTo hmaps).mp
    σ.firstReturnInl.injective.injOn, fun a ha b hb => ?_⟩
  exact (σ.sameCycle_firstReturnInl_iff).mpr (h.2 ha hb)

section Labels

variable {γ : Type*} {f : α ⊕ β → γ}

/-- Along the iterates of `inl a` before its first return, a function constant along each step of
`σ` into `β` keeps its value at `inl a`. -/
theorem apply_pow_apply_inl_of_lt (hf : ∀ u b, σ u = .inr b → f (.inr b) = f u) {a : α} :
    ∀ i < σ.returnTimeInl a, f ((σ ^ i) (.inl a)) = f (.inl a) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hnot := σ.not_isLeft_pow_apply_of_lt (Nat.succ_pos i) hi
    obtain ⟨b, hb⟩ : ∃ b, (σ ^ (i + 1)) (.inl a) = .inr b := by
      rcases h : (σ ^ (i + 1)) (.inl a) with x | b
      · rw [h] at hnot; simp at hnot
      · exact ⟨b, rfl⟩
    have hσ : σ ((σ ^ i) (.inl a)) = .inr b := by rw [← mul_apply, ← pow_succ', hb]
    rw [hb, hf _ b hσ, ih (Nat.lt_of_succ_lt hi)]

/-- **Labels at the two predecessors.** If `f` does not change along the steps of `σ` into `β`, it
takes the same value at the first-return predecessor of a point as at its `σ`-predecessor. -/
theorem apply_inl_firstReturnInl_symm (hf : ∀ u b, σ u = .inr b → f (.inr b) = f u) (a : α) :
    f (.inl (σ.firstReturnInl.symm a)) = f (σ.symm (.inl a)) := by
  set y := σ.firstReturnInl.symm a
  have hy : (Sum.inl a : α ⊕ β) = (σ ^ σ.returnTimeInl y) (.inl y) := by
    rw [← inl_firstReturnInl_apply, Equiv.apply_symm_apply]
  obtain ⟨k, hk⟩ : ∃ k, σ.returnTimeInl y = k + 1 :=
    ⟨σ.returnTimeInl y - 1, (Nat.succ_pred_eq_of_pos (σ.returnTimeInl_pos y)).symm⟩
  have hpred : σ.symm (.inl a) = (σ ^ k) (.inl y) := by
    rw [Equiv.symm_apply_eq, hy, hk, pow_succ', mul_apply]
  rw [hpred, σ.apply_pow_apply_inl_of_lt hf k (by omega)]

end Labels

end Equiv.Perm
