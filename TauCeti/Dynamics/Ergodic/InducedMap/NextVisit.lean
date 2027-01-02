/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
import TauCeti.Logic.Function.Iterate

/-!
# The next visit of an orbit to a set

For a map `T : X → X` and a set `A`, the next visit `TauCeti.nextVisit T A x : Option X` is the
first of the points `T x, T² x, …` in `A`, and `none` when there is no such point. It is the
first-return map `TauCeti.inducedMap T A x` with the points that never come to `A` recorded as
`none` instead of being fixed, so that the absence of a visit is not confused with a return to `x`.

## Main definitions

* `TauCeti.nextVisit T A x`: the first of the points `T x, T² x, …` in `A`, if there is one.

## Main statements

* `TauCeti.nextVisit_eq_some_iff`, `TauCeti.nextVisit_eq_none_iff`: its values in terms of the
  iterates of `T`.
* `TauCeti.nextVisit_eq_some_inducedMap_of_mem_periodicPts`: a periodic point in `A` has a next
  visit to `A`, which is its first return.
* `TauCeti.nextVisit_iterate`: the next visits to `A` from `x` and from `T^[n] x` agree if `A` is
  not visited at the times `1, …, n`.
* `TauCeti.nextVisit_eq_of_subset`: if `A ⊆ B` and the next visit to `B`, when there is one, lies
  in `A`, then the next visits to `A` and to `B` agree.
* `Equiv.Perm.nextVisit_symm_eq_some_iff`: for a permutation and two points of `A`, the next visits
  backwards are the inverse of the next visits forwards.
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} {T : X → X} {A B : Set X} {x y : X}

/-- The first of the points `T x, T² x, …` in `A`, or `none` if none of them is in `A`. Time `0` is
excluded, even when `x ∈ A`, but a return to `x ∈ A` at a positive time counts as a visit. -/
noncomputable def nextVisit (T : X → X) (A : Set X) (x : X) : Option X :=
  ENat.recTopCoe none (fun n ↦ some (T^[n] x)) (positiveReturnTime T A x)

/-- The next visit in terms of the return time: `none` when this time is infinite, and `T^[n] x`
when it is `n`. -/
theorem nextVisit_def (T : X → X) (A : Set X) (x : X) :
    nextVisit T A x =
      ENat.recTopCoe none (fun n ↦ some (T^[n] x)) (positiveReturnTime T A x) := (rfl)

/-- There is no next visit exactly when the orbit never comes to `A` after time `0`. -/
theorem nextVisit_eq_none_iff : nextVisit T A x = none ↔ ∀ n, 0 < n → T^[n] x ∉ A := by
  rw [← positiveReturnTime_eq_top_iff]
  cases h : positiveReturnTime T A x <;> simp [nextVisit, h]

/-- When the return time is finite, the next visit is the first return. -/
theorem nextVisit_eq_some_inducedMap (h : positiveReturnTime T A x ≠ ⊤) :
    nextVisit T A x = some (inducedMap T A x) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  simp [nextVisit, ← hn, inducedMap_eq_iterate_of_positiveReturnTime_eq hn.symm]

/-- A periodic point in `A` has a next visit to `A`, which is its first return. -/
theorem nextVisit_eq_some_inducedMap_of_mem_periodicPts (hx : x ∈ periodicPts T) (hxA : x ∈ A) :
    nextVisit T A x = some (inducedMap T A x) :=
  nextVisit_eq_some_inducedMap (positiveReturnTime_ne_top_of_mem_periodicPts hx hxA)

/-- The next visit is `y` exactly when `y` is the point of the orbit at the return time, and this
time is finite. -/
theorem nextVisit_eq_some_iff_positiveReturnTime :
    nextVisit T A x = some y ↔ ∃ n : ℕ, positiveReturnTime T A x = n ∧ T^[n] x = y := by
  cases h : positiveReturnTime T A x <;> simp [nextVisit, h]

/-- If the next visit is `y`, then `y` is the first return. -/
theorem inducedMap_eq_of_nextVisit_eq_some (h : nextVisit T A x = some y) :
    inducedMap T A x = y := by
  obtain ⟨n, hn, rfl⟩ := nextVisit_eq_some_iff_positiveReturnTime.1 h
  exact inducedMap_eq_iterate_of_positiveReturnTime_eq hn

/-- The next visit is `y` exactly when `y ∈ A` is visited at some time `n > 0` and `A` is not
visited at the times `1, …, n - 1`. -/
theorem nextVisit_eq_some_iff :
    nextVisit T A x = some y ↔
      ∃ n, 0 < n ∧ T^[n] x = y ∧ y ∈ A ∧ ∀ i, 0 < i → i < n → T^[i] x ∉ A := by
  rw [nextVisit_eq_some_iff_positiveReturnTime]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hpos := pos_of_positiveReturnTime_eq_coe hn
    obtain ⟨hmem, hlt⟩ := (positiveReturnTime_eq_coe_iff hpos).1 hn
    exact ⟨n, hpos, rfl, hmem, hlt⟩
  · rintro ⟨n, hn, rfl, hmem, hlt⟩
    exact ⟨n, (positiveReturnTime_eq_coe_iff hn).2 ⟨hmem, hlt⟩, rfl⟩

/-- The next visit to `A` is a point of `A`. -/
theorem mem_of_nextVisit_eq_some (h : nextVisit T A x = some y) : y ∈ A := by
  obtain ⟨-, -, -, hy, -⟩ := nextVisit_eq_some_iff.1 h
  exact hy

/-- If `T x ∈ A`, then the next visit to `A` is `T x`. -/
theorem nextVisit_of_apply_mem (h : T x ∈ A) : nextVisit T A x = some (T x) :=
  nextVisit_eq_some_iff.2 ⟨1, one_pos, by rw [iterate_one], h, by omega⟩

/-- The next visit to the whole space is the next point of the orbit. -/
@[simp]
theorem nextVisit_univ (T : X → X) (x : X) : nextVisit T univ x = some (T x) :=
  nextVisit_of_apply_mem (mem_univ _)

/-- The empty set is never visited. -/
@[simp]
theorem nextVisit_empty (T : X → X) (x : X) : nextVisit T ∅ x = none :=
  nextVisit_eq_none_iff.2 fun _ _ ↦ notMem_empty _

/-- If `A` is not visited at the times `1, …, n`, then the next visits to `A` from `x` and from
`T^[n] x` agree. The point `x` itself can be in `A`. -/
theorem nextVisit_iterate {n : ℕ} (h : ∀ i, 0 < i → i ≤ n → T^[i] x ∉ A) :
    nextVisit T A (T^[n] x) = nextVisit T A x := by
  ext y
  simp only [nextVisit_eq_some_iff, ← iterate_add_apply]
  constructor
  · rintro ⟨m, hm, rfl, hmem, hlt⟩
    refine ⟨m + n, by omega, rfl, hmem, fun i hi him ↦ ?_⟩
    rcases le_or_gt i n with hin | hin
    · exact h i hi hin
    · simpa [Nat.sub_add_cancel hin.le] using hlt (i - n) (by omega) (by omega)
  · rintro ⟨m, hm, rfl, hmem, hlt⟩
    have hnm : n < m := not_le.1 fun hmn ↦ h m hm hmn hmem
    exact ⟨m - n, by omega, by rw [Nat.sub_add_cancel hnm.le], hmem,
      fun i hi him ↦ hlt _ (by omega) (by omega)⟩

/-- If `A ⊆ B` and the next visit to `B`, when there is one, lies in `A`, then the next visits to
`A` and to `B` agree. -/
theorem nextVisit_eq_of_subset (hAB : A ⊆ B) (h : ∀ y, nextVisit T B x = some y → y ∈ A) :
    nextVisit T A x = nextVisit T B x := by
  cases hB : nextVisit T B x with
  | none => exact nextVisit_eq_none_iff.2 fun n hn hA ↦ nextVisit_eq_none_iff.1 hB n hn (hAB hA)
  | some y =>
    obtain ⟨n, hn, hy, -, hlt⟩ := nextVisit_eq_some_iff.1 hB
    exact nextVisit_eq_some_iff.2 ⟨n, hn, hy, h y hB, fun i hi hin hA ↦ hlt i hi hin (hAB hA)⟩

/-- **Next visits backwards.** Let `x` and `y` be points of `A`. Then `y` is the next visit to `A`
after `x` under the inverse of a permutation `σ` iff `x` is the next visit to `A` after `y` under
`σ`. -/
theorem _root_.Equiv.Perm.nextVisit_symm_eq_some_iff (σ : Equiv.Perm X) (hx : x ∈ A) (hy : y ∈ A) :
    nextVisit σ.symm A x = some y ↔ nextVisit σ A y = some x := by
  have key (τ : Equiv.Perm X) {x y : X} (hx : x ∈ A) (h : nextVisit τ.symm A x = some y) :
      nextVisit τ A y = some x := by
    obtain ⟨n, hn, rfl, -, hno⟩ := nextVisit_eq_some_iff.1 h
    refine nextVisit_eq_some_iff.2
      ⟨n, hn, τ.iterate_apply_iterate_symm_apply n x, hx, fun i hi hin ↦ ?_⟩
    rw [LeftInverse.iterate_iterate_of_le τ.rightInverse_symm hin.le]
    exact hno _ (by omega) (by omega)
  exact ⟨key σ hx, fun h ↦ key σ.symm hy (by rwa [Equiv.symm_symm])⟩

end TauCeti
