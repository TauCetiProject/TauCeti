/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Descents of a Coxeter system transported along an isomorphism

Let `cs` be a Coxeter system for `W` and `e : W ≃* H`. The length functions of `cs` and of
`cs.map e` agree through `e`, so `e` also matches their left and right descents.

## Main results

* `CoxeterSystem.isLeftDescent_map`, `CoxeterSystem.isRightDescent_map`.
-/

public section

namespace CoxeterSystem

variable {B W H : Type*} [Group W] [Group H] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (e : W ≃* H) (w : W) (i : B)

/-- The simple reflection `sᵢ` is a left descent of `e w` for the transported system exactly when
it is one of `w`. -/
@[simp]
theorem isLeftDescent_map : (cs.map e).IsLeftDescent (e w) i ↔ cs.IsLeftDescent w i := by
  rw [IsLeftDescent, IsLeftDescent, map_simple, ← map_mul, length_map, length_map]

/-- The simple reflection `sᵢ` is a right descent of `e w` for the transported system exactly when
it is one of `w`. -/
@[simp]
theorem isRightDescent_map : (cs.map e).IsRightDescent (e w) i ↔ cs.IsRightDescent w i := by
  rw [IsRightDescent, IsRightDescent, map_simple, ← map_mul, length_map, length_map]

end CoxeterSystem
