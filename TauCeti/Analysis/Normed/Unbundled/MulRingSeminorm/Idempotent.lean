/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Hom.RingNorm
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Idempotents

/-!
# Multiplicative seminorms on idempotents

A real-valued multiplicative ring seminorm takes the value `0` or `1` on an idempotent
(`IsIdempotentElem.map` and `IsIdempotentElem.eq_zero_or_one`). This file records how these values
behave for complementary idempotents and for complete orthogonal families.

## Main results

* `IsIdempotentElem.apply_one_sub`: a multiplicative ring seminorm exchanges the values `0` and `1`
  on complementary idempotents.
* `CompleteOrthogonalIdempotents.existsUnique_apply_eq_one`: a multiplicative ring seminorm takes
  the value `1` on exactly one member of a finite complete orthogonal family of idempotents.
-/

public section

variable {F R : Type*} [FunLike F R ℝ]

/-- A multiplicative ring seminorm exchanges the values `0` and `1` on complementary
idempotents. -/
theorem IsIdempotentElem.apply_one_sub [NonAssocRing R] [MulRingSeminormClass F R ℝ] {e : R}
    (he : IsIdempotentElem e) (x : F) : x (1 - e) = 1 - x e := by
  rcases (he.map x).eq_zero_or_one with h | h
  · have hle : (1 : ℝ) ≤ x (1 - e) := by
      simpa [h] using map_add_le_add x e (1 - e)
    rcases (he.one_sub.map x).eq_zero_or_one with h' | h'
    · linarith
    · simp [h, h']
  · have hmul : x e * x (1 - e) = 0 := by rw [← map_mul, he.mul_one_sub_self, map_zero]
    simpa [h] using hmul

/-- A multiplicative ring seminorm takes the value `1` on exactly one member of a finite complete
orthogonal family of idempotents. -/
theorem CompleteOrthogonalIdempotents.existsUnique_apply_eq_one [Ring R]
    [MulRingSeminormClass F R ℝ] {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (x : F) : ∃! i, x (e i) = 1 := by
  have h : ∃ i, x (e i) = 1 := by
    by_contra! h
    have h0 (i : ι) : x (e i) = 0 := ((he.idem i).map x).eq_zero_or_one.resolve_right (h i)
    have hle := Finset.le_sum_of_subadditive x (map_zero x).le (map_add_le_add x) Finset.univ e
    rw [he.complete, map_one, Finset.sum_eq_zero fun i _ ↦ h0 i] at hle
    exact not_lt_of_ge hle one_pos
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  have hmul := map_mul x (e j) (e i)
  rw [he.ortho hne, map_zero, hi, hj, one_mul] at hmul
  exact zero_ne_one hmul
