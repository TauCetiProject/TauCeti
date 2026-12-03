/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.Order.Interval.Set.Basic

/-!
# Scalar bisection

`bisectStep` chooses a half interval using the sign at Mathlib's `midpoint`, and
`bisectSeq` iterates the step. The result `bisectSeq_invariant` gives sign preservation,
the exact width, and nesting without a continuity hypothesis.
-/

public section

namespace TauCeti
namespace NewtonTypeMethodsAndAlgorithmicDifferentiation

variable {K β : Type*}

section Iteration

variable [Ring K] [Invertible (2 : K)] [Zero β] [LT β] [DecidableLT β]

/-- Take the right half if the value at the midpoint is negative, and the left half otherwise.
When `<` is irreflexive, a midpoint where `f` is exactly zero becomes the right endpoint. -/
def bisectStep (f : K → β) (p : K × K) : K × K :=
  let m := midpoint K p.1 p.2
  if f m < 0 then (m, p.2) else (p.1, m)

/-- Apply `bisectStep f` exactly `n` times to the starting endpoints `(a, b)`. -/
def bisectSeq (f : K → β) (a b : K) (n : ℕ) : K × K :=
  (bisectStep f)^[n] (a, b)

/-- A negative value at the midpoint makes `bisectStep` keep the right half. -/
@[simp]
theorem bisectStep_of_neg (f : K → β) {p : K × K} (h : f (midpoint K p.1 p.2) < 0) :
    bisectStep f p = (midpoint K p.1 p.2, p.2) :=
  ite_eq_left h

/-- If the midpoint value is not negative, including when it is zero, `bisectStep` keeps the
left half. -/
@[simp]
theorem bisectStep_of_not_neg (f : K → β) {p : K × K} (h : ¬ f (midpoint K p.1 p.2) < 0) :
    bisectStep f p = (p.1, midpoint K p.1 p.2) :=
  ite_eq_right h

/-- At step zero, bisection returns the starting endpoints. -/
@[simp]
theorem bisectSeq_zero (f : K → β) (a b : K) : bisectSeq f a b 0 = (a, b) :=
  Function.iterate_zero_apply (bisectStep f) (a, b)

/-- The successor bisection bracket is obtained by one step from the current bracket. -/
theorem bisectSeq_succ (f : K → β) (a b : K) (n : ℕ) :
    bisectSeq f a b (n + 1) = bisectStep f (bisectSeq f a b n) :=
  Function.iterate_succ_apply' (bisectStep f) n (a, b)

end Iteration

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Zero β] [Preorder β] [@Std.Total β (· ≤ ·)] [DecidableLT β]

/-- On ordered endpoints with a negative left value and a nonnegative right value,
`bisectStep` preserves the sign bracket, moves both endpoints inward, and halves the width. -/
theorem bisectStep_invariant (f : K → β) {p : K × K} (hab : p.1 ≤ p.2)
    (ha : f p.1 < 0) (hb : 0 ≤ f p.2) :
    p.1 ≤ (bisectStep f p).1 ∧ (bisectStep f p).2 ≤ p.2 ∧
      f (bisectStep f p).1 < 0 ∧ 0 ≤ f (bisectStep f p).2 ∧
      (bisectStep f p).2 - (bisectStep f p).1 = (p.2 - p.1) / 2 := by
  by_cases hm : f (midpoint K p.1 p.2) < 0
  · rw [bisectStep_of_neg f hm]
    refine ⟨left_le_midpoint.mpr hab, le_rfl, hm, hb, ?_⟩
    simp only [right_sub_midpoint, invOf_eq_inv, smul_eq_mul, mul_comm, div_eq_mul_inv]
  · rw [bisectStep_of_not_neg f hm]
    have hm₀ : 0 ≤ f (midpoint K p.1 p.2) := by
      by_contra hn
      exact hm (lt_of_le_not_ge ((total_of (· ≤ ·) 0 _).resolve_left hn) hn)
    refine ⟨le_rfl, midpoint_le_right.mpr hab, ha, hm₀, ?_⟩
    simp only [midpoint_sub_left, invOf_eq_inv, smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- The `n`th bisection bracket has ordered endpoints within the original endpoints, preserves
the strict left and weak right sign conditions, has width `(b - a) / 2 ^ n`, and contains the
next bracket. No continuity is required (Gautschi, §4.3.1, (4.30)–(4.31)). -/
theorem bisectSeq_invariant (f : K → β) {a b : K} (hab : a ≤ b) (ha : f a < 0)
    (hb : 0 ≤ f b) (n : ℕ) :
    a ≤ (bisectSeq f a b n).1 ∧ (bisectSeq f a b n).1 < (bisectSeq f a b n).2 ∧
      (bisectSeq f a b n).2 ≤ b ∧ f (bisectSeq f a b n).1 < 0 ∧ 0 ≤ f (bisectSeq f a b n).2 ∧
      (bisectSeq f a b n).2 - (bisectSeq f a b n).1 = (b - a) / 2 ^ n ∧
      Set.Icc (bisectSeq f a b (n + 1)).1 (bisectSeq f a b (n + 1)).2 ⊆
        Set.Icc (bisectSeq f a b n).1 (bisectSeq f a b n).2 := by
  have hlt : a < b := lt_of_le_of_ne hab fun e => (not_lt_of_ge hb) (e ▸ ha)
  have hbracket (k : ℕ) :
      a ≤ (bisectSeq f a b k).1 ∧ (bisectSeq f a b k).1 < (bisectSeq f a b k).2 ∧
        (bisectSeq f a b k).2 ≤ b ∧ f (bisectSeq f a b k).1 < 0 ∧ 0 ≤ f (bisectSeq f a b k).2 ∧
        (bisectSeq f a b k).2 - (bisectSeq f a b k).1 = (b - a) / 2 ^ k := by
    induction k with
    | zero =>
      rw [bisectSeq_zero, pow_zero, div_one]
      exact ⟨le_rfl, hlt, le_rfl, ha, hb, rfl⟩
    | succ k ih =>
      obtain ⟨hal, hlr, hrb, hl, hr, hw⟩ := ih
      obtain ⟨hleft, hright, hneg, hnonneg, hwidth⟩ := bisectStep_invariant f hlr.le hl hr
      rw [bisectSeq_succ]
      have hordered : (bisectStep f (bisectSeq f a b k)).1 < (bisectStep f (bisectSeq f a b k)).2 :=
        sub_pos.mp (hwidth.symm ▸ div_pos (sub_pos.mpr hlr) zero_lt_two)
      refine ⟨hal.trans hleft, hordered, hright.trans hrb, hneg, hnonneg, ?_⟩
      rw [hwidth, hw, div_div, pow_succ]
  obtain ⟨hal, hlr, hrb, hl, hr, hw⟩ := hbracket n
  obtain ⟨hleft, hright, -, -, -⟩ := bisectStep_invariant f hlr.le hl hr
  refine ⟨hal, hlr, hrb, hl, hr, hw, ?_⟩
  rw [bisectSeq_succ]
  exact Set.Icc_subset_Icc hleft hright

end NewtonTypeMethodsAndAlgorithmicDifferentiation
end TauCeti
