/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Scalar Newton–Schulz iteration

The cubic step `cubicMap` has a factored defect at `1` given by `one_sub_cubicMap`.
In the error coordinate `e = 1 - t`, `cubicMap_error` gives the exact next error.
-/

public section

namespace TauCeti.SpectralSteepestDescent

/-- The scalar Newton–Schulz step `t ↦ t * (3 - t ^ 2) / 2`. -/
def cubicMap {K : Type*} [Field K] (t : K) : K :=
  t * (3 - t ^ 2) / 2

/-- Evaluating `cubicMap` at `t` gives the Newton–Schulz cubic polynomial. -/
@[simp] theorem cubicMap_apply {K : Type*} [Field K] (t : K) :
    cubicMap t = t * (3 - t ^ 2) / 2 := by
  rw [cubicMap]

/-- The defect of `cubicMap t` from `1` has a factor `(1 - t)^2`. -/
theorem one_sub_cubicMap {K : Type*} [Field K] [NeZero (2 : K)] (t : K) :
    1 - cubicMap t = (1 - t) ^ 2 * (2 + t) / 2 := by
  rw [cubicMap_apply, sub_div' (NeZero.ne (2 : K)), one_mul]
  congr 1
  ring

/-- If the current scalar is `1 - e`, its error after one application of `cubicMap` is
`e ^ 2 * (3 - e) / 2`. -/
theorem cubicMap_error {K : Type*} [Field K] [NeZero (2 : K)] (e : K) :
    1 - cubicMap (1 - e) = e ^ 2 * (3 - e) / 2 := by
  have h : 2 + (1 - e) = 3 - e := by ring
  rw [one_sub_cubicMap, sub_sub_cancel, h]

end TauCeti.SpectralSteepestDescent
