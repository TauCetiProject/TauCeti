/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import TauCeti.Dynamics.Ergodic.InducedMap.Perm

/-!
# The first-return permutation on a summand

Let `σ` be a permutation of a finite sum `α ⊕ β`. Starting from `Sum.inl a`, the iterates of `σ`
come back to the left summand, because the cycles of `σ` are finite. The **first-return map**
sends `a` to the point of `α` where they first come back
(`Equiv.Perm.firstReturnInl`). It is a permutation of `α`: the cycles of `σ` with the points of
`β` skipped. It is the first-return permutation `Function.Injective.inducedPerm` along
`Sum.inl`. This is the operation that deletes vertices from the cycles of a permutation, for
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

* `Equiv.Perm.firstReturnInl`: the first-return permutation of the left summand.

## Main results

* `Equiv.Perm.firstReturnInl_apply_eq_iff`: its values in terms of the powers of `σ`.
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

/-- The **first-return permutation** of `σ` on the left summand: it sends `a` to the first point
of `α` among `σ (inl a), σ² (inl a), …`. Its cycles are those of `σ` with the points of `β`
skipped. -/
noncomputable def firstReturnInl : Perm α :=
  Sum.inl_injective.inducedPerm fun _ ↦ σ.injective.mem_periodicPts _

/-- The first return of `a` is `b` exactly when a positive power of `σ` carries `inl a` to `inl b`
and the smaller positive powers carry it into `β`. -/
theorem firstReturnInl_apply_eq_iff {a b : α} : σ.firstReturnInl a = b ↔
    ∃ n, 0 < n ∧ (σ ^ n) (.inl a) = .inl b ∧
      ∀ i, 0 < i → i < n → ¬ ((σ ^ i) (.inl a)).isLeft := by
  have hrange (x : α ⊕ β) : x ∈ Set.range Sum.inl ↔ x.isLeft := by
    cases x <;> simp
  simp only [firstReturnInl, Injective.inducedPerm_apply_eq_iff, hrange, coe_pow]

/-- When `σ` carries `inl a` to a point of `α`, that point is the first return. -/
theorem firstReturnInl_apply_of_apply_inl {a b : α} (h : σ (.inl a) = .inl b) :
    σ.firstReturnInl a = b :=
  σ.firstReturnInl_apply_eq_iff.2 ⟨1, one_pos, by rwa [pow_one], by omega⟩

/-- When `σ` carries `inl a` to a point `inr b` of `β` and then to a point `inl c` of `α`, the
first return of `a` is `c`. -/
theorem firstReturnInl_apply_of_apply_inr {a c : α} {b : β} (h₁ : σ (.inl a) = .inr b)
    (h₂ : σ (.inr b) = .inl c) : σ.firstReturnInl a = c := by
  refine σ.firstReturnInl_apply_eq_iff.2 ⟨2, two_pos, by rw [pow_two, mul_apply, h₁, h₂],
    fun i hi hi2 ↦ ?_⟩
  obtain rfl : i = 1 := by omega
  simp [h₁]

/-- When `σ` carries `inl b` to `inl a`, the first-return predecessor of `a` is `b`. -/
theorem firstReturnInl_symm_apply_of_apply_inl {a b : α} (h : σ (.inl b) = .inl a) :
    σ.firstReturnInl.symm a = b := by
  rw [Equiv.symm_apply_eq, σ.firstReturnInl_apply_of_apply_inl h]

/-- **The first-return permutation has the cycles of `σ` on the left summand.** -/
theorem sameCycle_firstReturnInl_iff {a b : α} :
    σ.firstReturnInl.SameCycle a b ↔ σ.SameCycle (.inl a) (.inl b) :=
  Sum.inl_injective.sameCycle_inducedPerm_iff _

/-- A point and its first return lie on one cycle of `σ`. -/
theorem sameCycle_inl_firstReturnInl (a : α) :
    σ.SameCycle (.inl a) (.inl (σ.firstReturnInl a)) :=
  σ.sameCycle_firstReturnInl_iff.1 (sameCycle_apply_right.2 (.refl _ _))

/-- **A cycle of `σ` restricts to a cycle of the first-return permutation** on its points in the
left summand. -/
theorem IsCycleOn.firstReturnInl {s : Set (α ⊕ β)} (h : σ.IsCycleOn s) :
    σ.firstReturnInl.IsCycleOn (Sum.inl ⁻¹' s) := by
  have hmaps : Set.MapsTo σ.firstReturnInl (Sum.inl ⁻¹' s) (Sum.inl ⁻¹' s) := by
    intro a ha
    obtain ⟨n, -, hn, -⟩ := σ.firstReturnInl_apply_eq_iff.1 (rfl : σ.firstReturnInl a = _)
    rw [Set.mem_preimage, ← hn, coe_pow]
    exact (h.1.mapsTo.iterate _) ha
  refine ⟨((Set.toFinite _).injOn_iff_bijOn_of_mapsTo hmaps).mp
    σ.firstReturnInl.injective.injOn, fun a ha b hb => ?_⟩
  exact (σ.sameCycle_firstReturnInl_iff).mpr (h.2 ha hb)

section Labels

variable {γ : Type*} {f : α ⊕ β → γ}

omit [Finite α] [Finite β] in
/-- As long as the iterates of `inl a` stay in `β`, a function constant along each step of `σ` into
`β` keeps its value at `inl a`. -/
theorem apply_pow_apply_inl_of_lt (hf : ∀ u b, σ u = .inr b → f (.inr b) = f u) {a : α} {n : ℕ}
    (hn : ∀ i, 0 < i → i < n → ¬ ((σ ^ i) (.inl a)).isLeft) :
    ∀ i < n, f ((σ ^ i) (.inl a)) = f (.inl a) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hnot := hn _ (Nat.succ_pos i) hi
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
  obtain ⟨n, hpos, hn, hlt⟩ :=
    σ.firstReturnInl_apply_eq_iff.1 (σ.firstReturnInl.apply_symm_apply a)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hpred : σ.symm (.inl a) = (σ ^ k) (.inl (σ.firstReturnInl.symm a)) := by
    rw [Equiv.symm_apply_eq, ← hn, pow_succ', mul_apply]
  rw [hpred, σ.apply_pow_apply_inl_of_lt hf hlt k k.lt_succ_self]

end Labels

end Equiv.Perm
