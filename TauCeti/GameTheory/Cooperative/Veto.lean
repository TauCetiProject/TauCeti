/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Core
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Pi

/-!
# Veto players and the core

For a coalition worth function taking values zero and one, with grand coalition worth one,
the core consists exactly of the probability vectors supported on veto players: players in
every winning coalition. Consequently the core is nonempty exactly when a veto player exists,
and it is the convex hull of their unit payoff vectors. Neither monotonicity nor normalization
at the empty coalition is needed. In particular these results apply to simple games.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*}

/-- The veto players of a worth function are the players belonging to every coalition of
worth one. -/
def vetoPlayers (v : Finset ι → ℝ) : Set ι :=
  {i | ∀ S, v S = 1 → i ∈ S}

/-- A player has veto power exactly when every winning coalition contains it. -/
@[simp]
theorem mem_vetoPlayers {v : Finset ι → ℝ} {i : ι} :
    i ∈ vetoPlayers v ↔ ∀ S, v S = 1 → i ∈ S := Iff.rfl

variable [Fintype ι]

/-- For a zero-one worth function with grand worth one, core payoffs are precisely the
nonnegative unit-total payoffs vanishing outside the veto players. -/
theorem core_eq_of_forall_eq_zero_or_eq_one {v : Finset ι → ℝ}
    (hv : ∀ S, v S = 0 ∨ v S = 1) (hu : v univ = 1) :
    core v = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      ∀ i, i ∉ vetoPlayers v → x i = 0} := by
  classical
  have hv0 : ∀ S, 0 ≤ v S := fun S ↦ by rcases hv S with h | h <;> simp [h]
  ext x
  constructor
  · intro hx
    have hx0 : ∀ i, 0 ≤ x i := fun i ↦ (hv0 {i}).trans (singleton_le_of_mem_core hx i)
    refine ⟨hx0, (sum_eq_of_mem_core hx).trans hu, ?_⟩
    intro i hi
    simp only [mem_vetoPlayers, not_forall] at hi
    obtain ⟨S, hwin, hout⟩ := hi
    have hsum := sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert i S)) (fun j _ _ ↦ hx0 j)
    rw [sum_insert hout, sum_eq_of_mem_core hx, hu] at hsum
    have hcoal := le_sum_of_mem_core hx S
    rw [hwin] at hcoal
    exact le_antisymm (by linarith) (hx0 i)
  · rintro ⟨hx0, hxsum, hxv⟩
    refine mem_core.mpr ⟨hxsum.trans hu.symm, fun S ↦ ?_⟩
    rcases hv S with hS | hS
    · rw [hS]
      exact sum_nonneg fun i _ ↦ hx0 i
    · have heq : ∑ i ∈ S, x i = ∑ i, x i := by
        apply sum_subset (subset_univ S)
        intro i _ hi
        exact hxv i (fun hveto ↦ hi (mem_vetoPlayers.mp hveto S hS))
      rw [hS, heq, hxsum]

/-- A unit payoff belongs to the core exactly when its recipient is a veto player. -/
theorem single_mem_core_iff [DecidableEq ι] {v : Finset ι → ℝ}
    (hv : ∀ S, v S = 0 ∨ v S = 1) (hu : v univ = 1) (i : ι) :
    Pi.single i (1 : ℝ) ∈ core v ↔ i ∈ vetoPlayers v := by
  rw [core_eq_of_forall_eq_zero_or_eq_one hv hu]
  constructor
  · intro h
    by_contra hi
    have := h.2.2 i hi
    simp at this
  · intro hi
    refine ⟨fun j ↦ ?_, by simp, fun j hj ↦ ?_⟩
    · by_cases h : j = i <;> simp [h]
    · have h : j ≠ i := fun h ↦ hj (h.symm ▸ hi)
      simp [Ne.symm h]

/-- A zero-one worth function with grand worth one has a nonempty core exactly when there
is a veto player. This includes the case of an empty player type. -/
theorem core_nonempty_iff_vetoPlayers_nonempty {v : Finset ι → ℝ}
    (hv : ∀ S, v S = 0 ∨ v S = 1) (hu : v univ = 1) :
    (core v).Nonempty ↔ (vetoPlayers v).Nonempty := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    rw [core_eq_of_forall_eq_zero_or_eq_one hv hu] at hx
    obtain ⟨_, hxsum, hxv⟩ := hx
    by_contra h
    have hz : ∀ i, x i = 0 := fun i ↦ hxv i (fun hi ↦ h ⟨i, hi⟩)
    simp [hz] at hxsum
  · rintro ⟨i, hi⟩
    exact ⟨Pi.single i 1, (single_mem_core_iff hv hu i).2 hi⟩

/-- The core of a zero-one worth function with grand worth one is the convex hull of the
unit payoff vectors of its veto players. If there are none, both sides are empty. -/
theorem core_eq_convexHull_vetoPlayers [DecidableEq ι] {v : Finset ι → ℝ}
    (hv : ∀ S, v S = 0 ∨ v S = 1) (hu : v univ = 1) :
    core v = convexHull ℝ ((fun i ↦ Pi.single i (1 : ℝ)) '' vetoPlayers v) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    rw [core_eq_of_forall_eq_zero_or_eq_one hv hu] at hx
    obtain ⟨hx0, hxsum, hxv⟩ := hx
    have hs : ∑ i : vetoPlayers v, x i = 1 := by
      exact (sum_congr_set (vetoPlayers v) x _ (fun _ _ ↦ rfl) hxv).symm.trans hxsum
    refine mem_convexHull_of_exists_fintype (fun i : vetoPlayers v ↦ x i)
      (fun i : vetoPlayers v ↦ Pi.single (i : ι) (1 : ℝ)) (fun i ↦ hx0 i) hs
      (fun i ↦ ⟨i, i.property, rfl⟩) ?_
    calc
      ∑ i : vetoPlayers v, x i • Pi.single (i : ι) (1 : ℝ) =
          ∑ i, x i • Pi.single i (1 : ℝ) := by
        exact (sum_congr_set (vetoPlayers v) _ _ (fun _ _ ↦ rfl)
          (fun i hi ↦ by simp [hxv i hi])).symm
      _ = x := (pi_eq_sum_univ' x).symm
  · apply convexHull_min _ (convex_core v)
    rintro _ ⟨i, hi, rfl⟩
    exact (single_mem_core_iff hv hu i).2 hi

/-! The majority game has no veto players, whereas a nonmonotone zero-one worth function
can have a singleton core. These also check that the theorem needs no monotonicity. -/

example : core (fun S : Finset (Fin 3) ↦ if 2 ≤ S.card then (1 : ℝ) else 0) = ∅ := by
  have hv : ∀ S : Finset (Fin 3),
      (if 2 ≤ S.card then (1 : ℝ) else 0) = 0 ∨
        (if 2 ≤ S.card then (1 : ℝ) else 0) = 1 := by
    intro S
    split_ifs <;> simp
  rw [← Set.not_nonempty_iff_eq_empty,
    core_nonempty_iff_vetoPlayers_nonempty hv (by simp)]
  rintro ⟨i, hi⟩
  have := mem_vetoPlayers.mp hi (univ.erase i) (by simp)
  simp at this

example : core (fun S : Finset (Fin 3) ↦
    if S = {0} ∨ S = univ then (1 : ℝ) else 0) = {Pi.single 0 1} := by
  let v : Finset (Fin 3) → ℝ := fun S ↦ if S = {0} ∨ S = univ then 1 else 0
  have hv : ∀ S, v S = 0 ∨ v S = 1 := by
    intro S
    simp only [v]
    split_ifs <;> simp
  have hvet : vetoPlayers v = {0} := by
    ext i
    constructor
    · intro hi
      simpa using mem_vetoPlayers.mp hi {0} (by simp [v])
    · rintro rfl
      apply mem_vetoPlayers.mpr
      intro S hS
      have : S = {0} ∨ S = univ := by
        by_contra h
        simp [v, h] at hS
      rcases this with rfl | rfl <;> simp
  simpa only [hvet, Set.image_singleton, convexHull_singleton] using
    core_eq_convexHull_vetoPlayers hv (by simp [v])

end TauCeti
