/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Data.Int.Basic
import Mathlib.Order.SuccPred.Int

/-!
# Discrete intermediate values

A function `f : ι → α` from a succ-archimedean partially ordered successor order to a partially
ordered successor order that increases by at most one successor at each step attains every value
`y` with `f a ≤ y ≤ f b`, where `a ≤ b`, at an index in `[a, b]`, with downward jumps and repeated
values allowed (`LE.le.exists_mem_Icc_eq_of_le_succ`). This follows from a stronger statement: if
the function starts at or below `y` at `a` and does not equal `y` on `[a, b]`, it is strictly below
`y` at `b` (`LE.le.lt_of_le_succ_of_forall_ne`). For integer-valued functions on nonempty integer
intervals, `LE.le.exists_eq_of_le_add_one` gives the version for downward steps of at most one.

This separates finite level crossing from the limit argument in
`Filter.Tendsto.map_atTop_eq_of_le_succ`: a function from a nonempty directed succ-archimedean
successor preorder to a partially ordered successor order that tends to infinity and whose upward
steps are eventually bounded by one successor takes every sufficiently large value.
-/

public section

/-- Let `f : ι → α` be a function from a succ-archimedean partially ordered successor order to a
partially ordered successor order. If `f` starts at or below `y` at `a`, increases by at most one
successor at each step between `a` and `b` (`a ≤ b`), and does not take the value `y` on `[a, b]`,
then it is still strictly below `y` at `b`. No restriction is imposed on downward jumps. -/
theorem LE.le.lt_of_le_succ_of_forall_ne {ι α : Type*} [PartialOrder ι] [SuccOrder ι]
    [IsSuccArchimedean ι] [PartialOrder α] [SuccOrder α] {f : ι → α} {a b : ι} {y : α}
    (hab : a ≤ b) (hstep : ∀ i, a ≤ i → i < b → f (Order.succ i) ≤ Order.succ (f i))
    (ha : f a ≤ y) (hne : ∀ i ∈ Set.Icc a b, f i ≠ y) : f b < y := by
  induction hab using Succ.rec with
  | rfl => exact ha.lt_of_ne (hne a ⟨le_rfl, le_rfl⟩)
  | succ j haj ih =>
    have hj := Order.le_succ j
    have hjy : f j < y := ih (fun i hai hij ↦ hstep i hai (hij.trans_le hj))
      fun i hi ↦ hne i ⟨hi.1, hi.2.trans hj⟩
    rcases hj.eq_or_lt with heq | hlt
    · rwa [← heq]
    · exact ((hstep j haj hlt).trans (Order.succ_le_of_lt hjy)).lt_of_ne
        (hne _ ⟨haj.trans hj, le_rfl⟩)

/-- **Discrete intermediate value theorem.** Let `f : ι → α` be a function from a succ-archimedean
partially ordered successor order to a partially ordered successor order. If `f` increases by at
most one successor at each step between `a` and `b` (`a ≤ b`), then it attains every value `y` with
`f a ≤ y ≤ f b` at an index in `[a, b]`. No restriction is imposed on downward jumps. -/
theorem LE.le.exists_mem_Icc_eq_of_le_succ {ι α : Type*} [PartialOrder ι] [SuccOrder ι]
    [IsSuccArchimedean ι] [PartialOrder α] [SuccOrder α] {f : ι → α} {a b : ι} {y : α}
    (hab : a ≤ b) (hstep : ∀ i, a ≤ i → i < b → f (Order.succ i) ≤ Order.succ (f i))
    (ha : f a ≤ y) (hb : y ≤ f b) : ∃ i ∈ Set.Icc a b, f i = y := by
  by_contra! hne
  exact (hab.lt_of_le_succ_of_forall_ne hstep ha hne).not_ge hb

/-- An integer-valued function on a nonempty integer interval takes the value `k` if it
starts at or above `k`, ends at or below `k`, and drops by at most one per step. -/
theorem LE.le.exists_eq_of_le_add_one {l u k : ℤ} (hlu : l ≤ u) (f : Set.Icc l u → ℤ)
    (hl : k ≤ f ⟨l, le_rfl, hlu⟩) (hu : f ⟨u, hlu, le_rfl⟩ ≤ k)
    (hstep : ∀ i j : Set.Icc l u, (j : ℤ) = i + 1 → f i ≤ f j + 1) :
    ∃ i, f i = k := by
  have hsucc (i : Set.Icc l u) (hiu : i < ⟨u, hlu, le_rfl⟩) :
      -f (Order.succ i) ≤ Order.succ (-f i) := by
    have hmem : Order.succ (i : ℤ) ∈ Set.Icc l u :=
      ⟨i.property.1.trans (Order.le_succ _), Order.succ_le_of_lt (Subtype.coe_lt_coe.2 hiu)⟩
    have hval : (Order.succ i).val = (i : ℤ) + 1 := by
      rw [coe_succ_of_mem hmem, Order.succ_eq_add_one]
    have h := hstep i (Order.succ i) hval
    rw [Order.succ_eq_add_one]
    omega
  obtain ⟨i, -, hi⟩ := (Subtype.mk_le_mk.2 hlu).exists_mem_Icc_eq_of_le_succ (f := fun i ↦ -f i)
    (fun i _ ↦ hsucc i) (neg_le_neg hl) (neg_le_neg hu)
  exact ⟨i, neg_injective hi⟩
