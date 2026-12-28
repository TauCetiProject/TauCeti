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

Enumerating one period of an orbit intertwines the self-map with cyclic successor on the finite
index type. The period need not be minimal. This supplies the cyclic boundary enumeration for small
web faces.
-/

public section

namespace Function

/-- Enumerating one period, not necessarily the minimal one, intertwines a self-map with cyclic
successor. -/
theorem IsPeriodicPt.iterate_finRotate {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (hx : IsPeriodicPt f n x) (i : Fin n) :
    f (f^[i.val] x) = f^[(finRotate n i).val] x := by
  have := i.neZero
  simp [finRotate_apply, Fin.val_add, hx.iterate_mod_apply, ← iterate_succ_apply']

/-- Enumerating one minimal period intertwines a self-map with cyclic successor. -/
theorem iterate_finRotate {α : Type*} (f : α → α) (x : α) {n : ℕ}
    (hp : minimalPeriod f x = n) (i : Fin n) :
    f (f^[i.val] x) = f^[(finRotate n i).val] x :=
  (isPeriodicPt_iff_minimalPeriod_dvd.2 hp.dvd).iterate_finRotate i

end Function
