/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import TauCeti.LinearAlgebra.Matrix.PathWeight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Closed-walk weights and cycle means

A closed walk is a nonempty word read cyclically; vertices may repeat. Its weight is the sum
of its arc weights, including the arc from the last vertex back to the first. For a max-plus
matrix, `Matrix.cycleMeans` consists of the means of closed walks of finite weight.
Keeping all closed walks, rather than only simple cycles, allows a walk extracted from an
eigenvector's maximizing arcs to witness membership directly.

Adding a finite constant to every matrix entry translates every cycle mean by that constant.
This is the normalization used to study eigenvectors at eigenvalue zero.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, §3.2.4.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*}

section Weight

variable [AddCommMonoid R]

/-- A closed walk has finite weight precisely when all of its arcs have finite weight. -/
@[simp]
theorem cycleWeight_ne_bot_iff (A : Matrix n n (WithBot R)) {k : ℕ}
    (c : Fin (k + 1) → n) :
    A.cycleWeight c ≠ ⊥ ↔ ∀ t, A (c t) (c (t + 1)) ≠ ⊥ := by
  simp [cycleWeight_def, WithBot.sum_eq_bot_iff]

end Weight

section Saturated

variable [AddCancelCommMonoid R]

/-- If `A (c t) (c (t + 1)) + x (c (t + 1)) = μ + x (c t)` along a closed walk `c`
and the coordinates of `x` on that walk are finite, its weight is `(k + 1) • μ`. -/
theorem cycleWeight_eq_of_saturated (A : Matrix n n (WithBot R)) {μ : R} {x : n → WithBot R}
    {k : ℕ} (c : Fin (k + 1) → n) (hx : ∀ t, x (c t) ≠ ⊥)
    (hc : ∀ t, A (c t) (c (t + 1)) + x (c (t + 1)) = μ + x (c t)) :
    A.cycleWeight c = ↑((k + 1) • μ) := by
  have hsum := congrArg (fun f : Fin (k + 1) → WithBot R ↦ ∑ t, f t) (funext hc)
  have hrotate : ∑ t, x (c (t + 1)) = ∑ t, x (c t) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun t ↦ x (c t))
  simp only [sum_add_distrib, ← cycleWeight_def, sum_const, card_univ, Fintype.card_fin,
    hrotate, ← WithBot.coe_nsmul] at hsum
  exact WithBot.add_right_cancel (by simpa [WithBot.sum_eq_bot_iff] using hx) hsum

end Saturated

section Potential

variable [AddCommMonoid R]

/-- If `A (c t) (c (t + 1)) + x (c (t + 1)) ≤ x (c t)` along a closed walk `c` of finite weight
and `x` is finite at one vertex of `c`, then `x` is finite at every vertex of `c`. -/
theorem apply_ne_bot_of_apply_add_le_of_cycleWeight_ne_bot [LE R] (A : Matrix n n (WithBot R))
    {x : n → WithBot R} {k : ℕ} {c : Fin (k + 1) → n} (hc : A.cycleWeight c ≠ ⊥)
    (hle : ∀ t, A (c t) (c (t + 1)) + x (c (t + 1)) ≤ x (c t)) {s : Fin (k + 1)}
    (hs : x (c s) ≠ ⊥) (t : Fin (k + 1)) : x (c t) ≠ ⊥ := by
  have hback (u : Fin (k + 1)) (hu : x (c (u + s + 1)) ≠ ⊥) : x (c (u + s)) ≠ ⊥ :=
    fun h ↦ WithBot.add_ne_bot.mpr ⟨(A.cycleWeight_ne_bot_iff c).mp hc (u + s), hu⟩
      (WithBot.le_bot_iff.mp (le_of_le_of_eq (hle (u + s)) h))
  -- Go backwards around the walk rotated to start at `s`.
  have key (u : Fin (k + 1)) : x (c (u + s)) ≠ ⊥ := by
    induction u using Fin.reverseInduction with
    | last => exact hback _ (by rwa [add_right_comm, Fin.last_add_one, zero_add])
    | cast u ih => exact hback _ (by rwa [add_right_comm, Fin.coeSucc_eq_succ])
  simpa using key (t - s)

/-- If `A (c t) (c (t + 1)) + x (c (t + 1)) ≤ x (c t)` along a closed walk `c` of weight `0`, then
each of these inequalities is an equality. -/
theorem apply_add_eq_of_cycleWeight_eq_zero [PartialOrder R] [IsOrderedCancelAddMonoid R]
    (A : Matrix n n (WithBot R)) {x : n → WithBot R} {k : ℕ} {c : Fin (k + 1) → n}
    (hc : A.cycleWeight c = 0) (hle : ∀ t, A (c t) (c (t + 1)) + x (c (t + 1)) ≤ x (c t))
    (t : Fin (k + 1)) : A (c t) (c (t + 1)) + x (c (t + 1)) = x (c t) := by
  have hc' : A.cycleWeight c ≠ ⊥ := by simp [hc]
  -- Either `x` is `⊥` on all of `c`, and both sides are `⊥`, or it is finite on all of `c`.
  by_cases hbot : ∀ s, x (c s) = ⊥
  · simp [hbot]
  push Not at hbot
  obtain ⟨s₀, hs₀⟩ := hbot
  have hx := A.apply_ne_bot_of_apply_add_le_of_cycleWeight_ne_bot hc' hle hs₀
  choose a ha using fun s ↦ WithBot.ne_bot_iff_exists.mp
    ((A.cycleWeight_ne_bot_iff c).mp hc' s)
  choose y hy using fun s ↦ WithBot.ne_bot_iff_exists.mp (hx s)
  have hle' (s : Fin (k + 1)) : a s + y (s + 1) ≤ y s := by
    simpa only [← ha, ← hy, ← WithBot.coe_add, WithBot.coe_le_coe] using hle s
  have ha0 : ∑ s, a s = 0 := by
    simpa only [cycleWeight_def, ← ha, ← WithBot.coe_sum, WithBot.coe_eq_zero] using hc
  have hsum : ∑ s, (a s + y (s + 1)) = ∑ s, y s := by
    rw [sum_add_distrib, ha0, zero_add]
    exact Equiv.sum_comp (Equiv.addRight 1) y
  have heq := (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle' s).mp hsum t (mem_univ t)
  simp only [← ha, ← hy, ← WithBot.coe_add, heq]

end Potential

section Means

variable [AddCommMonoid R]

/-- The elements `μ` such that some nonempty closed walk of length `k + 1` has finite weight
`(k + 1) • μ`. Over `ℝ`, these are the means of the finite-weight closed walks. -/
def cycleMeans (A : Matrix n n (WithBot R)) : Set R :=
  {μ | ∃ k : ℕ, ∃ c : Fin (k + 1) → n, A.cycleWeight c = ↑((k + 1) • μ)}

@[simp]
theorem mem_cycleMeans_iff (A : Matrix n n (WithBot R)) (μ : R) :
    μ ∈ A.cycleMeans ↔
      ∃ k : ℕ, ∃ c : Fin (k + 1) → n, A.cycleWeight c = ↑((k + 1) • μ) :=
  (Iff.rfl)

/-- A finite loop weight is a cycle mean. -/
theorem mem_cycleMeans_of_apply_self_eq {A : Matrix n n (WithBot R)} {i : n} {μ : R}
    (hi : A i i = μ) : μ ∈ A.cycleMeans := by
  exact ⟨0, fun _ ↦ i, by simpa using hi⟩

/-- There are no cycle means on an empty index type. -/
@[simp]
theorem cycleMeans_of_isEmpty [IsEmpty n] (A : Matrix n n (WithBot R)) :
    A.cycleMeans = ∅ := by
  ext μ
  simp only [mem_cycleMeans_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun k c ↦ isEmptyElim (c 0)

end Means

section Bounds

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- If every closed walk weighs at most its length times `μ`, then `μ` bounds every cycle mean. -/
theorem mem_upperBounds_cycleMeans_of_cycleWeight_le (A : Matrix n n (WithBot R)) {μ : R}
    (h : ∀ (k : ℕ) (c : Fin (k + 1) → n), A.cycleWeight c ≤ ↑((k + 1) • μ)) :
    μ ∈ upperBounds A.cycleMeans := by
  intro ν hν
  obtain ⟨k, c, hc⟩ := (A.mem_cycleMeans_iff ν).mp hν
  have hle := h k c
  rw [hc, WithBot.coe_le_coe] at hle
  exact (nsmul_le_nsmul_iff_right (Nat.succ_ne_zero k)).mp hle

end Bounds

section Field

variable [Field R] [CharZero R]

/-- A closed walk of length `k + 1` and finite weight `v` has cycle mean `v / (k + 1)`. -/
theorem div_mem_cycleMeans_of_cycleWeight_eq (A : Matrix n n (WithBot R)) {k : ℕ}
    {c : Fin (k + 1) → n} {v : R} (hc : A.cycleWeight c = ↑v) : v / (k + 1) ∈ A.cycleMeans := by
  refine (A.mem_cycleMeans_iff _).mpr ⟨k, c, ?_⟩
  rw [hc, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero k)]

end Field

variable [AddCommGroup R]

/-- Translating finite arc weights translates all cycle means by the same amount. -/
theorem cycleMeans_map_add (A : Matrix n n (WithBot R)) (a : R) :
    (A.map (· + (a : WithBot R))).cycleMeans = (· + a) '' A.cycleMeans := by
  have htranslate {k : ℕ} (c : Fin (k + 1) → n) (ν : R) :
      (A.map (· + (a : WithBot R))).cycleWeight c = ↑((k + 1) • (ν + a)) ↔
        A.cycleWeight c = ↑((k + 1) • ν) := by
    simp only [cycleWeight_map_add, ← WithBot.coe_nsmul, nsmul_add, WithBot.coe_add,
      WithBot.add_right_inj WithBot.coe_ne_bot]
  ext μ
  constructor
  · rintro ⟨k, c, hc⟩
    refine ⟨μ - a, ⟨k, c, ?_⟩, sub_add_cancel μ a⟩
    exact (htranslate c (μ - a)).mp (by simpa using hc)
  · rintro ⟨ν, ⟨k, c, hc⟩, rfl⟩
    exact ⟨k, c, (htranslate c ν).mpr hc⟩

section OrderedGroup

variable [PartialOrder R] [IsOrderedAddMonoid R]

/-- Subtracting the maximum cycle mean `μ` from every finite entry normalizes the maximum cycle
mean to `0`. -/
theorem isGreatest_cycleMeans_map_add_neg {A : Matrix n n (WithBot R)} {μ : R}
    (hμ : IsGreatest A.cycleMeans μ) :
    IsGreatest (A.map (· + ((-μ : R) : WithBot R))).cycleMeans 0 := by
  rw [cycleMeans_map_add, ← add_neg_cancel μ]
  exact Monotone.map_isGreatest (f := (· + -μ)) (fun _ _ h ↦ add_le_add_left h _) hμ

end OrderedGroup

end Matrix
