/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic enumeration of periodic orbits

Enumerating one minimal period of an orbit intertwines the self-map with cyclic successor
on the finite index type. This supplies the cyclic boundary enumeration for small web faces.
-/

public section

namespace Function

/-- Enumerating one minimal period intertwines a self-map with cyclic successor. -/
theorem iterate_finRotate {α : Type*} (f : α → α) (x : α) {n : ℕ}
    (hp : minimalPeriod f x = n) (i : Fin n) :
    f (f^[i.val] x) = f^[(finRotate n i).val] x := by
  subst n
  have := i.neZero
  rw [← iterate_succ_apply' f, finRotate_apply, Fin.val_add, Fin.val_one',
    Nat.add_mod_mod, iterate_mod_minimalPeriod_eq]

end Function
