/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Ring

/-!
# Scalar Newton–Schulz iteration

The scalar cubic `cubicMap` models the matrix Newton–Schulz orthogonalization step on
singular values. The identities `one_sub_cubicMap` and `one_sub_cubicMap_one_sub`
exhibit the quadratic error factor near the fixed point `1`.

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

end TauCeti.SpectralSteepestDescent
