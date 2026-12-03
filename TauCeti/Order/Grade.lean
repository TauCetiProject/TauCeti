/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Max

/-!
# Grades along saturated finite sets

In an `ℕ`-graded order the grade goes up by exactly one along a covering relation `⋖`. Hence along
a saturated finite set, one in which two elements with nothing of the set strictly between them are
related by `⋖`, the grade takes every intermediate value between the grades of two comparable
elements of the set.

## Main results

* `Finset.exists_mem_grade_eq_of_covBy`: along a saturated finite set in an `ℕ`-graded order, the
  grade takes every value between the grades of two comparable elements.
-/

public section

namespace Finset

/-- Let `c` be a finite set in an `ℕ`-graded order that is saturated: two of its elements with no
element of `c` strictly between them are related by `⋖`. Then the grade takes every value between
the grades of two comparable elements of `c`, since it goes up by exactly one at each step. -/
theorem exists_mem_grade_eq_of_covBy {α : Type*} [PartialOrder α] [GradeOrder ℕ α]
    {c : Finset α} (hc : ∀ x ∈ c, ∀ y ∈ c, x < y → (∀ z ∈ c, x < z → ¬z < y) → x ⋖ y)
    {x y : α} {k : ℕ} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y) (hxk : grade ℕ x ≤ k)
    (hky : k ≤ grade ℕ y) : ∃ z ∈ c, grade ℕ z = k := by
  classical
  -- `a` is the highest element of `c` below `y` with grade at most `k`.
  obtain ⟨a, ha, hamax⟩ := exists_max_image {z ∈ c | z ≤ y ∧ grade ℕ z ≤ k} (grade ℕ)
    ⟨x, mem_filter.2 ⟨hx, hxy, hxk⟩⟩
  obtain ⟨hac, hay, hak⟩ := mem_filter.1 ha
  refine ⟨a, hac, hak.antisymm (not_lt.1 fun hak' ↦ ?_)⟩
  have hay' : a < y := hay.lt_of_ne fun h ↦ hak'.not_ge (h ▸ hky)
  -- `b` is the next element of `c` after `a`, so `a ⋖ b` and `b` has grade at most `k`.
  obtain ⟨b, hb, hbmin⟩ := exists_min_image {z ∈ c | a < z ∧ z ≤ y} (grade ℕ)
    ⟨y, mem_filter.2 ⟨hy, hay', le_rfl⟩⟩
  obtain ⟨hbc, hab, hby⟩ := mem_filter.1 hb
  have hcov : a ⋖ b := hc a hac b hbc hab fun z hz haz hzb ↦
    (grade_strictMono hzb).not_ge (hbmin z (mem_filter.2 ⟨hz, haz, hzb.le.trans hby⟩))
  have hgrade : grade ℕ a + 1 = grade ℕ b := Nat.covBy_iff_add_one_eq.1 (hcov.grade ℕ)
  have := hamax b (mem_filter.2 ⟨hbc, hby, by omega⟩)
  omega

end Finset
