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
the orbit of a point of least period greater than `1`. Likewise, the orbit of a periodic point `y`
meets another orbit only if that orbit passes through `y`.

## Main results

* `Function.iterate_apply_ne_of_isFixedPt`: no point of the orbit of a point of least period
  `> 1` is fixed.
* `Function.iterate_apply_ne_iterate_apply_of_isPeriodicPt`: the orbit of a periodic point `y`
  is disjoint from every orbit that does not pass through `y`.
-/

public section

namespace Function

variable {α : Type*} {f : α → α} {x p : α}

/-- **A fixed point does not lie on an orbit of least period greater than `1`.** If `x` has least
period `> 1` under `f` and `p` is a fixed point of `f`, then no iterate `f^[i] x` is `p`. -/
theorem iterate_apply_ne_of_isFixedPt (hx : 1 < minimalPeriod f x) (hp : IsFixedPt f p) (i : ℕ) :
    f^[i] x ≠ p := by
  rintro rfl
  have h := minimalPeriod_eq_one_iff_isFixedPt.2 hp
  rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 (by omega))] at h
  omega

/-- **The orbit of a periodic point meets only the orbits passing through it.** If `y` is
periodic with period `n` and no iterate `f^[i] x` is `y`, then no iterate `f^[i] x` is one of the
points `f^[j] y`, `j ≤ n`, of the orbit of `y`: otherwise `f^[n - j + i] x = f^[n] y = y`. -/
theorem iterate_apply_ne_iterate_apply_of_isPeriodicPt {y : α} {n : ℕ} (hy : IsPeriodicPt f n y)
    (hxy : ∀ i, f^[i] x ≠ y) {i j : ℕ} (hj : j ≤ n) : f^[i] x ≠ f^[j] y := fun h ↦ by
  refine hxy (n - j + i) ?_
  rw [iterate_add_apply, h, ← iterate_add_apply, Nat.sub_add_cancel hj, hy.eq]

end Function
