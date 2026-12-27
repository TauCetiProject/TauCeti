/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Closure
public import TauCeti.Geometry.Group.Ends.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite

/-!
# Ends of `ℤ` and of `ℤ²`

The group `ℤ` with the generator `1` has two ends, since removing the interval `[-n, n]` leaves the
two half-lines. The group `ℤ²` with its standard basis has one end, as the product of two infinite
groups.

## Main results

* `TauCeti.numberOfEnds_ofSet_int_singleton_one`: `ℤ` has two ends.
* `TauCeti.numberOfEnds_ofSet_int_prod_int`: `ℤ²` has one end.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §9.1.
-/

public section

open AddGroup.Generators Set SimpleGraph

namespace TauCeti

/-- Outside `[-n, n]`, the additive Cayley graph of `ℤ` for the generator `1` has exactly two
infinite components. -/
private theorem encard_infiniteComponentCompls_Icc (n : ℕ) :
    ((addCayley ({1} : Set ℤ)).infiniteComponentCompls (Icc (-n : ℤ) n)).encard = 2 := by
  let Γ := addCayley ({1} : Set ℤ)
  have hadj (x : ℤ) : Γ.Adj x (x + 1) := by simp [Γ, addCayley_adj]
  have hr : (n + 1 : ℤ) ∉ Icc (-n : ℤ) n := by simp
  have hl : (-n - 1 : ℤ) ∉ Icc (-n : ℤ) n := by simp
  have hright {x : ℤ} (hx : n + 1 ≤ x) : x ∈ Γ.componentComplMk hr := by
    induction x, hx using Int.leInduction with
    | base => exact Γ.componentComplMk_mem hr
    | succ x hx ih => exact ComponentCompl.mem_of_adj _ _ ih (by grind) (hadj x)
  have hleft {x : ℤ} (hx : x ≤ -n - 1) : x ∈ Γ.componentComplMk hl := by
    induction x, hx using Int.leInductionDown with
    | base => exact Γ.componentComplMk_mem hl
    | pred x hx ih =>
      exact ComponentCompl.mem_of_adj _ _ ih (by grind) (by simpa using (hadj (x - 1)).symm)
  -- No edge outside the interval joins a positive integer to a negative one.
  let sign : Γ.ComponentCompl (Icc (-n : ℤ) n) → Prop :=
    ComponentCompl.lift (fun x _ ↦ 0 < x) fun x y hx hy h ↦ by
      simp only [Γ, addCayley_adj, mem_singleton_iff] at h
      grind
  have hne : Γ.componentComplMk hr ≠ Γ.componentComplMk hl := fun h ↦ by
    have := congrArg sign h
    simp only [sign, ComponentCompl.lift_mk] at this
    grind
  rw [encard_eq_two]
  refine ⟨_, _, hne, Subset.antisymm (fun C _ ↦ ?_) (pair_subset ?_ ?_)⟩
  · obtain ⟨x, hx, rfl⟩ := C.exists_eq_mk
    rcases le_or_gt (n + 1 : ℤ) x with h | h
    · exact .inl (ComponentCompl.mem_supp_iff.1 (hright h)).choose_spec
    · exact .inr (ComponentCompl.mem_supp_iff.1 (hleft (by grind))).choose_spec
  · exact mem_infiniteComponentCompls_iff.2 <| (Ici_infinite (n + 1 : ℤ)).mono fun x hx ↦ hright hx
  · exact mem_infiniteComponentCompls_iff.2 <| (Iic_infinite (-n - 1 : ℤ)).mono fun x hx ↦ hleft hx

/-- **The additive group `ℤ` with the generator `1` has two ends.** -/
@[simp]
theorem numberOfEnds_ofSet_int_singleton_one :
    (ofSet Int.addSubgroupClosure_one).numberOfEnds = 2 := by
  have (n : ℕ) : Finite ((addCayley ({1} : Set ℤ)).ComponentCompl (Icc (-n : ℤ) n)) :=
    finite_componentCompl_of_finite
      ((connected_addCayley_iff _).2 Int.addSubgroupClosure_one).preconnected
      (finite_neighborSet_addCayley (finite_singleton 1)) (finite_Icc _ _)
  rw [numberOfEnds_ofSet, card_end_eq_iSup_of_cofinal (fun n : ℕ ↦ finite_Icc (-n : ℤ) n)
    fun K ↦ ⟨K.sup Int.natAbs, fun x hx ↦ ?_⟩]
  · simp only [encard_infiniteComponentCompls_Icc, iSup_const]
  · have := Finset.le_sup (f := Int.natAbs) hx
    grind

/-- **The additive group `ℤ²` with its standard basis has one end.** -/
@[simp]
theorem numberOfEnds_ofSet_int_prod_int :
    (ofSet Int.addSubgroupClosure_one_zero_zero_one).numberOfEnds = 1 := by
  rw [numberOfEnds_ofSet, insert_eq, ← singleton_prod_singleton, ← singleton_prod_singleton]
  exact card_end_addCayley_prod_eq_one Int.addSubgroupClosure_one Int.addSubgroupClosure_one

end TauCeti
