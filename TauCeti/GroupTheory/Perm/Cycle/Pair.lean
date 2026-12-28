/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Cycles and two points

A permutation which is a single cycle on a set `{a, b}` of two distinct points exchanges them. If a
permutation does not exchange `a` and `b`, then the only cycles contained in `{a, b}` are fixed
points. Multiplying by the transposition of two points of one finite cycle splits this cycle in two,
and the lengths of the two parts add up to its length.

## Main statements

* `Equiv.Perm.IsCycleOn.apply_eq_of_pair`: a permutation which is a single cycle on `{a, b}`, with
  `a ≠ b`, sends `a` to `b`.
* `Equiv.Perm.sameCycle_iff_mem_pair_of_exchange`: two exchanged points form a whole cycle.
* `Equiv.Perm.exists_mem_compl_pair_sameCycle`: if a permutation does not exchange `a` and `b`, then
  each of its cycles has another point, except the fixed points among `a` and `b`.
* `Equiv.Perm.minimalPeriod_swap_mul_add_minimalPeriod_swap_mul`: if `a ≠ b` lie in one finite cycle
  of `σ`, then its length is the sum of the lengths of the cycles of `a` and of `b` under
  `Equiv.swap a b * σ`.

The points of these two cycles are described by
`Equiv.Perm.SameCycle.sameCycle_iff_sameCycle_swap_mul_or` in
`TauCeti/GroupTheory/Perm/SwapFactors.lean`. That file also treats two points in different cycles,
and the effect on the number of cycles in both cases.
-/

public section

open Function

namespace Equiv.Perm.IsCycleOn

variable {α : Type*} {f : Equiv.Perm α} {a b : α}

/-- A permutation which is a single cycle on a set `{a, b}` of two distinct points sends `a` to
`b`. Since `{a, b} = {b, a}`, it also sends `b` to `a`. -/
theorem apply_eq_of_pair (hf : f.IsCycleOn {a, b}) (hab : a ≠ b) : f a = b := by
  have hmem : a ∈ ({a, b} : Set α) := Set.mem_insert a {b}
  rcases hf.1.mapsTo hmem with h | h
  · exact absurd h (hf.apply_ne (Set.nontrivial_pair hab) hmem)
  · exact h

end Equiv.Perm.IsCycleOn

namespace Equiv.Perm

variable {α : Type*} {σ : Perm α} {a b x : α}

/-- Two points exchanged by a permutation form a whole cycle. -/
theorem sameCycle_iff_mem_pair_of_exchange (ha : σ a = b) (hb : σ b = a) :
    σ.SameCycle x a ↔ x ∈ ({a, b} : Set α) := by
  constructor
  · intro h
    have hinv (z : α) : (σ z ∈ ({a, b} : Set α)) = (z ∈ ({a, b} : Set α)) := by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, σ.injective.eq_iff' hb,
        σ.injective.eq_iff' ha, or_comm, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [h.apply_eq_of_apply_eq hinv]
    exact Set.mem_insert _ _
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · rw [← ha]
      exact (SameCycle.refl _ _).apply_left

/-- If `σ` does not exchange `a` and `b`, then the cycle of a point `x` has a point other than `a`
and `b`, unless `x` is one of these two points and is fixed by `σ`. -/
theorem exists_mem_compl_pair_sameCycle (hab : ¬ (σ a = b ∧ σ b = a))
    (hx : x ∈ ({a, b} : Set α) → σ x ≠ x) : ∃ z ∈ ({a, b} : Set α)ᶜ, σ.SameCycle z x := by
  have hstep (y : α) : σ.SameCycle (σ y) y := sameCycle_apply_left.2 (SameCycle.refl _ _)
  -- The point after `a`, or the one after that, is neither `a` nor `b`.
  have key {a b : α} (ha : σ a ≠ a) (hab : ¬ (σ a = b ∧ σ b = a)) :
      ∃ z ∈ ({a, b} : Set α)ᶜ, σ.SameCycle z a := by
    by_cases h : σ a = b
    · have hb : σ b ≠ b := fun hb ↦ ha (h.trans (σ.injective (h.trans hb.symm)).symm)
      exact ⟨σ b, by simpa [hb] using fun h' ↦ hab ⟨h, h'⟩, (hstep b).trans (h ▸ hstep a)⟩
    · exact ⟨σ a, by simp [ha, h], hstep a⟩
  by_cases hmem : x ∈ ({a, b} : Set α)
  · obtain rfl | rfl := hmem
    · exact key (hx (Set.mem_insert _ _)) hab
    · rw [Set.pair_comm]
      exact key (hx (Set.mem_insert_of_mem _ rfl)) fun h ↦ hab h.symm
  · exact ⟨x, hmem, SameCycle.refl _ _⟩

variable [DecidableEq α]

/-- If `a ≠ b` lie in one finite cycle of `σ`, then the lengths of the cycles of `a` and of `b`
under `Equiv.swap a b * σ` add up to the length of this cycle. -/
theorem minimalPeriod_swap_mul_add_minimalPeriod_swap_mul (hab : a ≠ b) (h : σ.SameCycle a b)
    (ha : a ∈ periodicPts σ) :
    minimalPeriod (swap a b * σ) a + minimalPeriod (swap a b * σ) b = minimalPeriod σ a := by
  have hunion : {x | (swap a b * σ).SameCycle a x} ∪ {x | (swap a b * σ).SameCycle b x} =
      {x | σ.SameCycle a x} := by
    ext x
    simpa only [Set.mem_union, Set.mem_ofPred_eq, sameCycle_comm (y := x)] using
      h.sameCycle_iff_sameCycle_swap_mul_or.symm
  have hdisj : _root_.Disjoint {x | (swap a b * σ).SameCycle a x}
      {x | (swap a b * σ).SameCycle b x} :=
    Set.disjoint_left.2 fun _ hx hy ↦
      TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle hab h (hx.trans hy.symm)
  have hfin := finite_setOf_sameCycle_of_mem_periodicPts ha
  rw [← hunion] at hfin
  simp only [← ncard_setOf_sameCycle]
  rw [← hunion, Set.ncard_union_eq hdisj (hfin.subset Set.subset_union_left)
    (hfin.subset Set.subset_union_right)]

end Equiv.Perm
