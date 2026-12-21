/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap

/-!
# The induced map on a set of periodic points

Let `T : X → X` and let `A` be a set of periodic points of `T`. Every point of `A` returns to `A`,
and the first-return map `TauCeti.inducedMap T A` is a bijection of `A`
(`TauCeti.bijOn_inducedMap`) whose points are again periodic
(`TauCeti.mem_periodicPts_inducedMap`): the forward orbit of a periodic point is finite, and the
induced map is injective on its intersection with `A`.

For a permutation `σ` all of whose cycles are finite, this makes the first return of `σ` to `A` a
permutation of `A` with finite cycles. This is how a set of darts, closed under the edge
involution, of a combinatorial map whose vertices have finite degree carries a submap.
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X} {x : X}

/-- A periodic point of `T` in `A` returns to `A`. -/
theorem positiveReturnTime_ne_top_of_mem_periodicPts (hx : x ∈ periodicPts T) (hxA : x ∈ A) :
    positiveReturnTime T A x ≠ ⊤ :=
  positiveReturnTime_ne_top_iff.2 ⟨minimalPeriod T x, minimalPeriod_pos_of_mem_periodicPts hx,
    by rwa [(isPeriodicPt_minimalPeriod T x).eq]⟩

/-- On a set of periodic points, the induced map is injective. -/
theorem injOn_inducedMap (hA : A ⊆ periodicPts T) : InjOn (inducedMap T A) A := by
  -- If `T^[m] x = T^[n] y` with `1 ≤ m ≤ n`, then `x = T^[n - m] y` since `T` is injective on
  -- periodic points, and `y` does not visit `A` strictly between the times `0` and `n`.
  have key : ∀ ⦃x y⦄, x ∈ A → y ∈ A → ∀ m n, 0 < m → m ≤ n → T^[m] x = T^[n] y →
      (∀ i, 0 < i → i < n → T^[i] y ∉ A) → x = y := by
    intro x y hx hy m n hm hmn hxy hmin
    have hper := bijOn_periodicPts (f := T)
    have hxeq : x = T^[n - m] y :=
      hper.injOn.iterate hper.mapsTo m (hA hx) (hper.mapsTo.iterate (n - m) (hA hy)) <| by
        rw [← iterate_add_apply, Nat.add_sub_cancel' hmn, hxy]
    rcases Nat.eq_zero_or_pos (n - m) with h | h
    · simpa [h] using hxeq
    · exact absurd (hxeq ▸ hx) (hmin _ h (by omega))
  intro x hx y hy hxy
  obtain ⟨m, hm, hxm, -, hxmin⟩ :=
    exists_inducedMap_eq_iterate (positiveReturnTime_ne_top_of_mem_periodicPts (hA hx) hx)
  obtain ⟨n, hn, hyn, -, hymin⟩ :=
    exists_inducedMap_eq_iterate (positiveReturnTime_ne_top_of_mem_periodicPts (hA hy) hy)
  rw [hxm, hyn] at hxy
  rcases le_total m n with h | h
  · exact key hx hy m n hm h hxy hymin
  · exact (key hy hx n m hn h hxy.symm hxmin).symm

/-- On a set of periodic points, every point of `A` is the first return of a point of `A`: the
last visit to `A` of the orbit of `y` before it closes up. -/
theorem surjOn_inducedMap (hA : A ⊆ periodicPts T) : SurjOn (inducedMap T A) A A := by
  classical
  intro y hy
  have hp : 0 < minimalPeriod T y := minimalPeriod_pos_of_mem_periodicPts (hA hy)
  -- The last time `k < minimalPeriod T y` at which the orbit of `y` is in `A`.
  obtain ⟨k, hk, hkp, hlast⟩ : ∃ k, T^[k] y ∈ A ∧ k < minimalPeriod T y ∧
      ∀ j, k < j → j < minimalPeriod T y → T^[j] y ∉ A :=
    ⟨Nat.findGreatest (fun i ↦ T^[i] y ∈ A) (minimalPeriod T y - 1),
      Nat.findGreatest_spec (P := fun i ↦ T^[i] y ∈ A) (Nat.zero_le _) hy,
      (Nat.findGreatest_le _).trans_lt (by omega),
      fun j hkj hjp ↦ Nat.findGreatest_is_greatest hkj (by omega)⟩
  have hret : T^[minimalPeriod T y - k] (T^[k] y) = y := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hkp.le]
    exact (isPeriodicPt_minimalPeriod T y).eq
  have htime : positiveReturnTime T A (T^[k] y) = (minimalPeriod T y - k : ℕ) := by
    refine (positiveReturnTime_eq_coe_iff (by omega)).2 ⟨by rwa [hret], fun i hi hik ↦ ?_⟩
    rw [← iterate_add_apply]
    exact hlast _ (by omega) (by omega)
  exact ⟨T^[k] y, hk, by rw [inducedMap_eq_iterate_of_positiveReturnTime_eq htime, hret]⟩

/-- **The first return to a set of periodic points is a bijection of the set.** -/
theorem bijOn_inducedMap (hA : A ⊆ periodicPts T) : BijOn (inducedMap T A) A A :=
  ⟨mapsTo_inducedMap T A, injOn_inducedMap hA, surjOn_inducedMap hA⟩

/-- **The first return to a set of periodic points has finite cycles.** Every point of `A` is a
periodic point of the induced map. -/
theorem mem_periodicPts_inducedMap (hA : A ⊆ periodicPts T) (hx : x ∈ A) :
    x ∈ periodicPts (inducedMap T A) := by
  have hp : 0 < minimalPeriod T x := minimalPeriod_pos_of_mem_periodicPts (hA hx)
  -- The induced map preserves the finite set of points of `A` on the forward orbit of `x`.
  set O : Set X := A ∩ range fun n : Fin (minimalPeriod T x) ↦ T^[n] x
  have hO : O.Finite := (finite_range _).inter_of_right A
  have hmaps : MapsTo (inducedMap T A) O O := by
    rintro _ ⟨hzA, n, rfl⟩
    refine ⟨mapsTo_inducedMap T A hzA, ?_⟩
    obtain ⟨m, -, hm, -⟩ := exists_inducedMap_eq_iterate
      (positiveReturnTime_ne_top_of_mem_periodicPts (hA hzA) hzA)
    rw [hm, ← iterate_add_apply]
    exact ⟨⟨(m + n) % minimalPeriod T x, Nat.mod_lt _ hp⟩, iterate_mod_minimalPeriod_eq⟩
  have : Finite O := hO.to_subtype
  have hinj : Injective (hmaps.restrict (inducedMap T A) O O) :=
    (MapsTo.restrict_inj hmaps).2 ((injOn_inducedMap hA).mono inter_subset_left)
  have hxO : x ∈ O := ⟨hx, ⟨0, hp⟩, rfl⟩
  exact (Semiconj.mapsTo_periodicPts (g := Subtype.val) (fun z ↦ hmaps.val_restrict_apply z))
    (hinj.mem_periodicPts ⟨x, hxO⟩)

end TauCeti
