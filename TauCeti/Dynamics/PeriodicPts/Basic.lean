/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Fixed points and iterates below the minimal period

All points of a periodic orbit have the same least period
(`Function.minimalPeriod_apply_iterate`), and the fixed points of `f` are the points of least
period `1` (`Function.minimalPeriod_eq_one_iff_isFixedPt`). So a fixed point of `f` never lies on
the orbit of a point of least period greater than `1`. Likewise, the orbit of a periodic point `y`
meets another orbit only if that orbit passes through `y`.

## Main results

* `Function.periodicPts_id`: every point is a periodic point of the identity.
* `Function.nodup_map_iterate_range_minimalPeriod`: the iterates before the first return are
  distinct. For a nonperiodic point the minimal period is zero and the list is empty.
* `Function.minimalPeriod_eq_add_one`: the minimal period is the first positive time at which the
  orbit returns.
* `Function.iterate_apply_ne_of_isFixedPt`: no point of the orbit of a point of least period
  `> 1` is fixed.
* `Function.setOf_iterate_eq_singleton`: let `0 < k < m`, and let `p ∈ U` be a fixed point. If every
  point of `U` fixed by `f^[m]` is `p` or has least period `m`, and every point of `U` fixed by
  `f^[k]` is fixed by `f^[m]`, then `p` is the only point of `U` fixed by `f^[k]`.
* `Function.setOf_iterate_eq_singleton_of_orbit`: the same when the points of `U` fixed by `f^[m]`
  are `p` and one orbit of least period `m`.
* `Function.iterate_apply_ne_iterate_apply_of_mem_periodicPts`: the orbit of a periodic point `y`
  is disjoint from every orbit that does not pass through `y`.
* `Function.Semiconj.minimalPeriod_dvd`, `Function.Semiconj.minimalPeriod_eq_of_injective`: if `f`
  intertwines `fa` with `fb`, the least period of `f x` divides that of `x`, and equals it when `f`
  is injective.
* `Function.Semiconj.minimalPeriod_iterate_mul_minimalPeriod`: if `k` is the least period of `f x`,
  the least period of `x` is `k` times its least period under `fa^[k]`.
-/

public section

namespace Function

/-- The list of iterates of `a` under `f` with indices below the minimal period of `a`
has no repetitions. -/
theorem nodup_map_iterate_range_minimalPeriod {α : Type*} (f : α → α) (a : α) :
    ((List.range (minimalPeriod f a)).map fun i => f^[i] a).Nodup := by
  simpa only [periodicOrbit_def, Cycle.nodup_coe_iff] using nodup_periodicOrbit (f := f) (x := a)

variable {α : Type*} {f : α → α} {x p : α}

/-- Every point is a periodic point of the identity. -/
@[simp]
theorem periodicPts_id : periodicPts (id : α → α) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mk_mem_periodicPts one_pos (is_periodic_id 1 x)

/-- A periodic point of `f` is a periodic point of every iterate of `f`. -/
theorem mem_periodicPts_iterate (hx : x ∈ periodicPts f) (n : ℕ) : x ∈ periodicPts f^[n] := by
  obtain ⟨P, hP, hx⟩ := hx
  exact ⟨P, hP, hx.iterate n⟩

/-- The minimal period is the first positive time at which the orbit returns: if `f^[n + 1] x = x`
and `f^[i + 1] x ≠ x` for all `i < n`, then `x` has minimal period `n + 1`. -/
theorem minimalPeriod_eq_add_one {n : ℕ} (h : ∀ i < n, f^[i + 1] x ≠ x) (hn : f^[n + 1] x = x) :
    minimalPeriod f x = n + 1 := by
  refine (IsPeriodicPt.minimalPeriod_le n.succ_pos hn).antisymm ?_
  by_contra! hlt
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts n.succ_pos hn)).ne'
  exact h i (by omega) (hi ▸ iterate_minimalPeriod)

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
  exact (hU z hz (h z hz hzk)).resolve_right fun hzm ↦
    not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk.ne' (by omega) hzk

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

/-- **The orbit of a periodic point meets only the orbits passing through it.** If `y` is
periodic and no iterate `f^[i] x` is `y`, then no iterate `f^[i] x` is a point `f^[j] y` of the
orbit of `y`: otherwise, with `n` the least period of `y` and `j` reduced modulo `n`,
`f^[n - j + i] x = f^[n] y = y`. -/
theorem iterate_apply_ne_iterate_apply_of_mem_periodicPts {y : α} (hy : y ∈ periodicPts f)
    (hxy : ∀ i, f^[i] x ≠ y) (i j : ℕ) : f^[i] x ≠ f^[j] y := fun h ↦ by
  set n := minimalPeriod f y
  have hj : j % n ≤ n := (Nat.mod_lt j (minimalPeriod_pos_of_mem_periodicPts hy)).le
  rw [← iterate_mod_minimalPeriod_eq (x := y)] at h
  refine hxy (n - j % n + i) ?_
  rw [iterate_add_apply, h, ← iterate_add_apply, Nat.sub_add_cancel hj, iterate_minimalPeriod]

namespace Semiconj

variable {β : Type*} {f : α → β} {fa : α → α} {fb : β → β}

/-- If `f` intertwines `fa` with `fb`, the minimal period of `f x` under `fb` divides the
minimal period of `x` under `fa`. When `x` is not periodic the right side is `0`. -/
theorem minimalPeriod_dvd (h : Semiconj f fa fb) (x : α) :
    minimalPeriod fb (f x) ∣ minimalPeriod fa x :=
  ((isPeriodicPt_minimalPeriod fa x).map h).minimalPeriod_dvd

/-- An injective map intertwining `fa` with `fb` preserves minimal periods. -/
theorem minimalPeriod_eq_of_injective (h : Semiconj f fa fb) (hf : Injective f) (x : α) :
    minimalPeriod fb (f x) = minimalPeriod fa x :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
    rw [IsPeriodicPt, IsFixedPt, ← h.iterate_right n x, hf.eq_iff, IsPeriodicPt, IsFixedPt]

/-- If `f` intertwines `fa` with `fb` and `k` is the minimal period of `f x` under `fb`, the
minimal period of `x` under `fa` is `k` times its minimal period under `fa^[k]`. When `f x` is not
periodic both sides are `0`. -/
theorem minimalPeriod_iterate_mul_minimalPeriod (h : Semiconj f fa fb) (x : α) :
    minimalPeriod fa^[minimalPeriod fb (f x)] x * minimalPeriod fb (f x) = minimalPeriod fa x := by
  have hdvd := h.minimalPeriod_dvd x
  rcases eq_or_ne (minimalPeriod fb (f x)) 0 with hk | hk
  · rw [hk] at hdvd
    rw [hk, Nat.mul_zero, Nat.eq_zero_of_zero_dvd hdvd]
  · rw [minimalPeriod_iterate_eq_div_gcd hk, Nat.gcd_eq_right hdvd, Nat.div_mul_cancel hdvd]

end Semiconj

end Function
