/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Newton–Schulz iteration

The scalar cubic `cubicMap` models the matrix Newton–Schulz orthogonalization step on
singular values. The identities `one_sub_cubicMap` and `one_sub_cubicMap_one_sub`
exhibit the quadratic error factor near the fixed point `1`. The one-step interval
invariance `cubicMap_mapsTo_Icc` and defect bound `one_sub_cubicMap_mem_Icc` yield
`cubicMap_iterate_mem_Icc` and `one_sub_cubicMap_iterate_succ_mem_Icc`.
The exact defect recursion is `one_sub_cubicMap_iterate_succ`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, arXiv:2409.20325,
  Appendix A, Eq. (36).
-/

public section

namespace TauCeti.SpectralSteepestDescent

/-- The scalar Newton–Schulz step `t ↦ t * (3 - t ^ 2) / 2`. -/
def cubicMap {K : Type*} [Field K] (t : K) : K :=
  t * (3 - t ^ 2) / 2

/-- The defining equation of `cubicMap`. -/
theorem cubicMap_def {K : Type*} [Field K] (t : K) : cubicMap t = t * (3 - t ^ 2) / 2 := by
  rfl

/-- The cubic Newton–Schulz step fixes zero. -/
@[simp] theorem cubicMap_zero {K : Type*} [Field K] : cubicMap (0 : K) = 0 := by
  rw [cubicMap_def]
  ring

/-- The cubic Newton–Schulz step fixes one when `2` is nonzero. -/
@[simp] theorem cubicMap_one {K : Type*} [Field K] [NeZero (2 : K)] : cubicMap (1 : K) = 1 := by
  rw [cubicMap_def]
  norm_num [NeZero.ne (2 : K)]

/-- The cubic Newton–Schulz step is odd. -/
@[simp] theorem cubicMap_neg {K : Type*} [Field K] (t : K) : cubicMap (-t) = -cubicMap t := by
  rw [cubicMap_def, cubicMap_def]
  ring

/-- The defect of `cubicMap t` from `1` has a factor `(1 - t)^2`. -/
theorem one_sub_cubicMap {K : Type*} [Field K] [NeZero (2 : K)] (t : K) :
    1 - cubicMap t = (1 - t) ^ 2 * (2 + t) / 2 := by
  rw [cubicMap_def]
  field

/-- If the current scalar is `1 - e`, its error after one application of `cubicMap` is
`e ^ 2 * (3 - e) / 2`. -/
theorem one_sub_cubicMap_one_sub {K : Type*} [Field K] [NeZero (2 : K)] (e : K) :
    1 - cubicMap (1 - e) = e ^ 2 * (3 - e) / 2 := by
  rw [one_sub_cubicMap]
  ring

open scoped Function

/-- The scalar Newton–Schulz step `cubicMap` maps `[0, 1]` into itself. -/
theorem cubicMap_mapsTo_Icc {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    Set.MapsTo cubicMap (Set.Icc (0 : K) 1) (Set.Icc 0 1) := by
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  have ht₂ : t ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht₀ ht.2 2
  have hc : 0 ≤ 3 - t ^ 2 := sub_nonneg.mpr (ht₂.trans (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [cubicMap_def]
    positivity
  · apply sub_nonneg.mp
    rw [one_sub_cubicMap]
    positivity

/-- Every iterate of `cubicMap` starting in `[0, 1]` stays in that interval. -/
theorem cubicMap_iterate_mem_Icc {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {s : K} (hs : s ∈ Set.Icc (0 : K) 1) (k : ℕ) :
    (cubicMap^[k]) s ∈ Set.Icc (0 : K) 1 :=
  cubicMap_mapsTo_Icc.iterate k hs

/-- If the current error is `e`, the error after one more iterate of `cubicMap` is
`e ^ 2 * (3 - e) / 2`. -/
theorem one_sub_cubicMap_iterate_succ {K : Type*} [Field K] [NeZero (2 : K)] (s : K) (k : ℕ) :
    1 - (cubicMap^[k + 1]) s = (1 - (cubicMap^[k]) s) ^ 2 * (3 - (1 - (cubicMap^[k]) s)) / 2 := by
  simp only [Function.iterate_succ_apply', ← one_sub_cubicMap_one_sub, sub_sub_cancel]

/-- On `[0, 1]`, the defect after one application of `cubicMap` is nonnegative
and at most `3 / 2` times the square of the current defect. -/
theorem one_sub_cubicMap_mem_Icc {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {t : K} (ht : t ∈ Set.Icc (0 : K) 1) :
    1 - cubicMap t ∈ Set.Icc 0 (3 / 2 * (1 - t) ^ 2) := by
  refine ⟨sub_nonneg.mpr (cubicMap_mapsTo_Icc ht).2, ?_⟩
  rw [one_sub_cubicMap]
  calc
    _ ≤ (1 - t) ^ 2 * (2 + 1) / 2 := by gcongr; exact ht.2
    _ = _ := by ring

/-- Starting in `[0, 1]`, the next defect is nonnegative and at most
`3 / 2` times the square of the current defect. -/
theorem one_sub_cubicMap_iterate_succ_mem_Icc {K : Type*}
    [Field K] [LinearOrder K] [IsOrderedRing K]
    {s : K} (hs : s ∈ Set.Icc (0 : K) 1) (k : ℕ) :
    1 - (cubicMap^[k + 1]) s ∈ Set.Icc 0 (3 / 2 * (1 - (cubicMap^[k]) s) ^ 2) := by
  rw [Function.iterate_succ_apply']
  exact one_sub_cubicMap_mem_Icc (cubicMap_iterate_mem_Icc hs k)

end TauCeti.SpectralSteepestDescent
