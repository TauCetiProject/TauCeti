/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field

/-!
# Lists of natural numbers evaluated by the kernel

In a computation checked by `decide`, the kernel does not reduce the entries of `l.map g` before
they are used, and reduces an entry again for each use. `List.mapForce g l` is the same list
(`List.mapForce_eq_map`), written with `Nat.force`, so that the kernel reduces each entry to a
numeral when it builds the list.
-/

public section

namespace List

variable {α : Type*}

/-- **The list of the values of `g` on the list `l`**, in the form the kernel evaluates: each value
passes through `Nat.force`, so that the kernel keeps lists of numerals. This is `l.map g`
(`List.mapForce_eq_map`); use it in terms the kernel evaluates, and `List.map` everywhere else. -/
@[expose]
def mapForce (g : α → ℕ) (l : List α) : List ℕ :=
  List.rec [] (fun y _ ih ↦ Nat.force (g y) fun z ↦ z :: ih) l

/-- `List.mapForce` is `List.map`. -/
@[simp]
theorem mapForce_eq_map (g : α → ℕ) (l : List α) : mapForce g l = l.map g := by
  induction l with
  | nil => rw [mapForce, map_nil]
  | cons y l ih =>
    -- one step of the recursion that defines `mapForce`
    have h : mapForce g (y :: l) = Nat.force (g y) fun z ↦ z :: mapForce g l := by
      simp only [mapForce]
    rw [h, Nat.force_eq, ih, map_cons]

end List
