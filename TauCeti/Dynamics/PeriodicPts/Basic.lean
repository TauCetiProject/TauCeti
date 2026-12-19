/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Fixed points and orbits of larger least period

All points of a periodic orbit have the same least period
(`Function.minimalPeriod_apply_iterate`), and the fixed points of `f` are the points of least
period `1` (`Function.minimalPeriod_eq_one_iff_isFixedPt`). So a fixed point of `f` never lies on
the orbit of a point of least period greater than `1`.

## Main results

* `Function.iterate_apply_ne_of_isFixedPt`: no point of the orbit of a point of least period
  `> 1` is fixed.
-/

public section

namespace Function

variable {α : Type*} {f : α → α} {x p : α}

/-- Two periodic points of different minimal periods have disjoint forward orbits,
without any injectivity hypothesis on the self-map. -/
theorem iterate_apply_ne_of_minimalPeriod_ne (hx : x ∈ periodicPts f) (hp : p ∈ periodicPts f)
    (hne : minimalPeriod f x ≠ minimalPeriod f p) (i j : ℕ) : f^[i] x ≠ f^[j] p := by
  intro he
  apply hne
  rw [← minimalPeriod_apply_iterate hx i, ← minimalPeriod_apply_iterate hp j, he]

/-- **A fixed point does not lie on an orbit of least period greater than `1`.** If `x` has least
period `> 1` under `f` and `p` is a fixed point of `f`, then no iterate `f^[i] x` is `p`. -/
theorem iterate_apply_ne_of_isFixedPt (hx : 1 < minimalPeriod f x) (hp : IsFixedPt f p) (i : ℕ) :
    f^[i] x ≠ p := by
  have h := minimalPeriod_eq_one_iff_isFixedPt.2 hp
  exact iterate_apply_ne_of_minimalPeriod_ne (minimalPeriod_pos_iff_mem_periodicPts.mp (by omega))
    (minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)) (by omega) i 0

end Function
