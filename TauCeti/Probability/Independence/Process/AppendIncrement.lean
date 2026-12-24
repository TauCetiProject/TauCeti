/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Algebra.Monoid

/-!
# Appending an increment to a finite vector of values

The finite-dimensional laws of a process with independent increments are built by adding the times
one by one in increasing order. In each step the vector of the values at the times in `I`, and the
increment from the last time in `I` to the new time `a`, determine the vector of the values at the
times in `insert a I`. This file defines the map `Finset.appendIncrement` doing this, and shows
that it is continuous and measurable.

## Main results

* `Finset.appendIncrement_apply_of_mem`, `Finset.appendIncrement_apply_of_notMem`: the values of the
  extended vector at an index in `I`, and at an index outside `I`.
* `Finset.appendIncrement_sub`: for a function `z` with `z ⊥ = 0`, appending the increment
  `z a - z (I.sup id)` to the values of `z` on `I` gives the values of `z` on `insert a I`.
* `Finset.continuous_appendIncrement`, `Finset.measurable_appendIncrement`: regularity of the map.
-/

public section

namespace Finset

variable {T E : Type*} [LinearOrder T] [OrderBot T]

/-- Extend a vector `x` indexed by the finite set `I` to `insert a I`, given the increment `d` from
the last time `u = I.sup id` of `I` to `a`: the value at `a` is `x u + d`, or `0 + d` if `u ∉ I`,
which happens only for `I = ∅`. If `a ∈ I` already, the value `x a` is kept. -/
def appendIncrement [Zero E] [Add E] (I : Finset T) (a : T) (z : (I → E) × E) :
    ↥(insert a I) → E := fun i ↦
  if hi : i.val ∈ I then z.1 ⟨i, hi⟩ else
    (if hu : I.sup id ∈ I then z.1 ⟨I.sup id, hu⟩ else 0) + z.2

/-- Appending an increment keeps the values on `I`. -/
@[simp]
theorem appendIncrement_apply_of_mem [Zero E] [Add E] (I : Finset T) (a : T) (z : (I → E) × E)
    {i : ↥(insert a I)} (hi : i.val ∈ I) : I.appendIncrement a z i = z.1 ⟨i, hi⟩ :=
  dite_eq_left hi

/-- At an index outside `I`, which is then the new time `a`, appending the increment `z.2` gives the
value of `z.1` at the last time `I.sup id` of `I`, or `0` if `I.sup id ∉ I`, plus `z.2`. -/
theorem appendIncrement_apply_of_notMem [Zero E] [Add E] (I : Finset T) (a : T) (z : (I → E) × E)
    {i : ↥(insert a I)} (hi : i.val ∉ I) :
    I.appendIncrement a z i = (if hu : I.sup id ∈ I then z.1 ⟨I.sup id, hu⟩ else 0) + z.2 :=
  dite_eq_right hi

/-- Appending to the values on `I` of a function `z` with `z ⊥ = 0` its increment from the last time
of `I` (or from `⊥` if `I` is empty) to `a` gives the values of `z` on `insert a I`. -/
theorem appendIncrement_sub [AddCommGroup E] (I : Finset T) (a : T) {z : T → E} (hz : z ⊥ = 0) :
    I.appendIncrement a (fun i ↦ z i, z a - z (I.sup id)) =
      fun i : ↥(insert a I) ↦ z i := by
  have hzu : (if I.sup id ∈ I then z (I.sup id) else 0) = z (I.sup id) := by
    obtain rfl | hI := I.eq_empty_or_nonempty
    · simp [hz]
    · obtain ⟨i, hi, hui⟩ := I.exists_mem_eq_sup hI id
      exact ite_eq_left (hui ▸ hi)
  funext i
  by_cases hi : i.val ∈ I
  · simp [hi]
  · rw [appendIncrement_apply_of_notMem I a _ hi]
    simp [hzu, (mem_insert.mp i.property).resolve_right hi]

/-- Appending an increment is continuous in the vector and the increment. -/
@[fun_prop]
theorem continuous_appendIncrement [Zero E] [Add E] [TopologicalSpace E] [ContinuousAdd E]
    (I : Finset T) (a : T) : Continuous (I.appendIncrement (E := E) a) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [appendIncrement]
  split_ifs <;> fun_prop

/-- Appending an increment is measurable in the vector and the increment. -/
@[fun_prop]
theorem measurable_appendIncrement [Zero E] [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (I : Finset T) (a : T) : Measurable (I.appendIncrement (E := E) a) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [appendIncrement]
  split_ifs <;> fun_prop

end Finset
