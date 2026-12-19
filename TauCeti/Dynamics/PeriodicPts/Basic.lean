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
* `Function.setOf_iterate_eq_singleton`: a fixed point `p` is the only point fixed by `f^[k]`
  among points that are `p` or have least period `m > k`.
* `Function.setOf_iterate_eq_singleton_of_orbit`: the same when the points fixed by `f^[m]` are
  `p` and one orbit of least period `m`.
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

/-- **The only point fixed by a smaller iterate.** Let `p ∈ U` be a fixed point of `f` and let
every point of `U` fixed by `f^[m]` be `p` or have least period `m`. If `0 < k < m` and every
point of `U` fixed by `f^[k]` is fixed by `f^[m]`, then `p` is the only point of `U` fixed by
`f^[k]`: a point of least period `m` is not fixed by `f^[k]`, since `m` does not divide `k`. -/
theorem setOf_iterate_eq_singleton {U : Set α} {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    (hp : IsFixedPt f p) (hpU : p ∈ U)
    (hU : ∀ z ∈ U, f^[m] z = z → z = p ∨ minimalPeriod f z = m)
    (h : ∀ z ∈ U, f^[k] z = z → f^[m] z = z) :
    {z | z ∈ U ∧ f^[k] z = z} = {p} := by
  refine Set.Subset.antisymm (fun z ⟨hz, hzk⟩ ↦ ?_)
    (Set.singleton_subset_iff.2 ⟨hpU, iterate_fixed hp k⟩)
  refine (hU z hz (h z hz hzk)).resolve_right fun hzm ↦ ?_
  have hdvd := IsPeriodicPt.minimalPeriod_dvd (f := f) (n := k) hzk
  rw [hzm] at hdvd
  exact absurd (Nat.le_of_dvd hk hdvd) (by omega)

/-- **The only point fixed by a smaller iterate, next to one orbit.** If the points of `U` fixed by
`f^[m]` are a fixed point `p` and the orbit of a point `q` of least period `m`, and every point of
`U` fixed by `f^[k]` is fixed by `f^[m]`, for some `0 < k < m`, then `p` is the only point of `U`
fixed by `f^[k]` (`Function.setOf_iterate_eq_singleton`): the points of the orbit have least
period `m`. -/
theorem setOf_iterate_eq_singleton_of_orbit {U : Set α} {m k : ℕ} {q : α} (hk : 0 < k)
    (hkm : k < m) (hp : IsFixedPt f p) (hq : minimalPeriod f q = m)
    (hU : {z | z ∈ U ∧ f^[m] z = z} = insert p (Set.range fun i : Fin m ↦ f^[i] q))
    (h : ∀ z ∈ U, f^[k] z = z → f^[m] z = z) :
    {z | z ∈ U ∧ f^[k] z = z} = {p} := by
  refine setOf_iterate_eq_singleton hk hkm hp ((Set.ext_iff.1 hU p).2 (Set.mem_insert _ _)).1
    (fun z hz hzm ↦ ?_) h
  obtain rfl | ⟨i, rfl⟩ : z = p ∨ z ∈ Set.range fun i : Fin m ↦ f^[i] q :=
    (Set.ext_iff.1 hU z).1 ⟨hz, hzm⟩
  · exact .inl rfl
  · exact .inr ((minimalPeriod_apply_iterate
      (minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)) i).trans hq)

end Function
