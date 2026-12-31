/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Data.Int.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Order.SuccPred.Int

/-!
# Discrete intermediate values

A function `f : ι → α` from a succ-archimedean partially ordered successor order to a partially
ordered successor order that increases by at most one successor at each step attains every value
`y` in the directed interval `f a ≤ y ≤ f b` at an index in `[a, b]`, with downward jumps and
repeated values allowed (`TauCeti.exists_mem_Icc_eq_of_le_succ`). Equivalently, if it starts at or
below `y` and never equals `y`, it stays strictly below `y`
(`TauCeti.lt_of_forall_ne_of_le_succ`). For integer-valued functions on integer intervals,
`TauCeti.exists_eq_of_le_add_one` gives the version for downward steps of at most one.

This separates finite level crossing from the limit argument in
`Filter.Tendsto.map_atTop_eq_of_le_succ`: a function tending to infinity whose upward steps are
eventually bounded by one successor takes every sufficiently large value.
-/

public section

namespace TauCeti

/-- If `f : ι → α` starts at or below `y` at `a`, increases by at most one successor at each step
between `a` and `b` (`a ≤ b`), and does not take the value `y` on `[a, b]`, then it is still
strictly below `y` at `b`. No restriction is imposed on downward jumps. -/
theorem lt_of_forall_ne_of_le_succ {ι α : Type*} [PartialOrder ι] [SuccOrder ι]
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

/-- **Discrete intermediate value theorem.** If `f : ι → α` increases by at most one successor at
each step between `a` and `b` (`a ≤ b`), then it attains every value `y` with `f a ≤ y ≤ f b` at
an index in `[a, b]`. No restriction is imposed on downward jumps. -/
theorem exists_mem_Icc_eq_of_le_succ {ι α : Type*} [PartialOrder ι] [SuccOrder ι]
    [IsSuccArchimedean ι] [PartialOrder α] [SuccOrder α] {f : ι → α} {a b : ι} {y : α}
    (hab : a ≤ b) (hstep : ∀ i, a ≤ i → i < b → f (Order.succ i) ≤ Order.succ (f i))
    (ha : f a ≤ y) (hb : y ≤ f b) : ∃ i ∈ Set.Icc a b, f i = y := by
  by_contra! hne
  exact (lt_of_forall_ne_of_le_succ hab hstep ha hne).not_ge hb

/-- An integer-valued function on a nonempty integer interval takes the value `k` if it
starts at or above `k`, ends at or below `k`, and drops by at most one per step. -/
theorem exists_eq_of_le_add_one {l u k : ℤ} (hlu : l ≤ u) (f : Set.Icc l u → ℤ)
    (hl : k ≤ f ⟨l, le_rfl, hlu⟩) (hu : f ⟨u, hlu, le_rfl⟩ ≤ k)
    (hstep : ∀ i j : Set.Icc l u, (j : ℤ) = i + 1 → f i ≤ f j + 1) :
    ∃ i, f i = k := by
  let g (i : ℤ) : ℤ := -f (Set.projIcc l u hlu i)
  have hfirst : g l ≤ -k := by
    simpa only [g, Set.projIcc_left, neg_le_neg_iff] using hl
  have hlast : -k ≤ g u := by
    simpa only [g, Set.projIcc_right, neg_le_neg_iff] using hu
  have hsucc (i : ℤ) (hli : l ≤ i) (hiu : i < u) : g (Order.succ i) ≤ Order.succ (g i) := by
    rw [Order.succ_eq_add_one, Order.succ_eq_add_one]
    have h1 : (Set.projIcc l u hlu i : ℤ) = i :=
      congrArg Subtype.val (Set.projIcc_of_mem hlu ⟨hli, hiu.le⟩)
    have h2 : (Set.projIcc l u hlu (i + 1) : ℤ) = i + 1 :=
      congrArg Subtype.val (Set.projIcc_of_mem hlu ⟨by omega, by omega⟩)
    have h := hstep (Set.projIcc l u hlu i) (Set.projIcc l u hlu (i + 1)) (by omega)
    dsimp only [g]
    omega
  obtain ⟨i, -, hgi⟩ := exists_mem_Icc_eq_of_le_succ hlu hsucc hfirst hlast
  exact ⟨Set.projIcc l u hlu i, neg_injective hgi⟩

end TauCeti
