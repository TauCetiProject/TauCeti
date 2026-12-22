/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Subtype

/-!
# Retraction onto a subtype with a default value

For a predicate `p : β → Prop` and a default element `d : {x // p x}`, the retraction
`Subtype.retract d : β → {x // p x}` returns the subtype point over `y` when `y` satisfies `p`,
and returns `d` otherwise.

## Main definitions

* `Subtype.retract`: the retraction `β → {x // p x}` with a prescribed default value.

## Main results

* `Subtype.retract_of_mem`: the retraction recovers a point satisfying `p`.
* `Subtype.retract_of_not_mem`: the retraction returns the default value off `p`.
-/

public section

namespace Subtype

/-- The retraction onto `{x // p x}` with default value `d`: a point `y` satisfying `p` is sent
to itself, and a point not satisfying `p` is sent to `d`. -/
noncomputable def retract {β : Type*} {p : β → Prop} (d : {x : β // p x}) :
    β → {x : β // p x} :=
  fun y ↦ by classical exact if h : p y then ⟨y, h⟩ else d

/-- On a point satisfying `p`, the subtype retraction with default value `d` is that point. -/
@[simp]
theorem retract_of_mem {β : Type*} {p : β → Prop} (d : {x : β // p x}) {y : β} (h : p y) :
    retract d y = ⟨y, h⟩ := by
  simp only [retract, dite_eq_left h]

/-- On a point not satisfying `p`, the subtype retraction with default value `d` is `d`. -/
@[simp]
theorem retract_of_not_mem {β : Type*} {p : β → Prop} (d : {x : β // p x}) {y : β}
    (h : ¬ p y) : retract d y = d := by
  simp only [retract, dite_eq_right h]

end Subtype
