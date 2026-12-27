/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Surjective reindexing with componentwise translations

A surjection `e : κ → ι` and translations `n ↦ n + q j` of an additive group give a surjection
`(j, n) ↦ (e j, n + q j)`. Thus a property holds at every translated index exactly when it holds
at every original index (`Function.Surjective.forall_apply_add_iff`).
-/

public section

namespace Function.Surjective

/-- A property holds at `(e j, n + q j)` for all `j, n` exactly when it holds everywhere,
since a surjective component map and componentwise translations give a surjective index map. -/
theorem forall_apply_add_iff {κ ι G : Type*} [AddGroup G] {e : κ → ι} (he : Surjective e)
    (q : κ → G) (Q : ι → G → Prop) :
    (∀ j n, Q (e j) (n + q j)) ↔ ∀ i m, Q i m :=
  (forall_congr' fun j ↦ (Equiv.addRight (q j)).forall_congr_right).trans
    (he.forall (p := fun i ↦ ∀ m, Q i m)).symm

end Function.Surjective
