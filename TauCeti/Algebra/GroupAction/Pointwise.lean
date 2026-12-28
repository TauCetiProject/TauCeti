/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Subgroup

/-!
# Sums of the subgroups `e a • M`

For a monoid `R` acting on an additive commutative group `M` and a family `e : ι → R`, this file
studies the elements of the sum of the subgroups `e a • M`. If `u * e a = e a`, then `u` acts as the
identity on `e a • M`; an element of the sum involves only finitely many indices `a`.

## Main results

* `AddSubgroup.exists_finset_forall_smul_eq_self_of_mem_iSup_smul`: an element of `⨆ a, e a • M` is
  fixed by every common left unit of a suitable finite subfamily of the `e a`.
-/

public section

open scoped Pointwise

/-- For an element `m` of the sum of the subgroups `e a • M`, finitely many indices `a` suffice:
every `u` with `u * e a = e a` for these `a` fixes `m`. -/
theorem AddSubgroup.exists_finset_forall_smul_eq_self_of_mem_iSup_smul {R M ι : Type*} [Monoid R]
    [AddCommGroup M] [DistribMulAction R M] (e : ι → R) {m : M}
    (hm : m ∈ ⨆ a, e a • (⊤ : AddSubgroup M)) :
    ∃ s : Finset ι, ∀ u : R, (∀ a ∈ s, u * e a = e a) → u • m = m := by
  classical
  refine AddSubgroup.iSup_induction _
    (C := fun z => ∃ s : Finset ι, ∀ u : R, (∀ a ∈ s, u * e a = e a) → u • z = z)
    hm (fun a z hz => ?_) ⟨∅, fun u _ => smul_zero u⟩ ?_
  · obtain ⟨y, -, rfl⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists _ _ _).1 hz
    exact ⟨{a}, fun u hu => by rw [smul_smul, hu a (Finset.mem_singleton_self a)]⟩
  · rintro y z ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun u hu => ?_⟩
    rw [smul_add, hs u fun a ha => hu a (Finset.mem_union_left t ha),
      ht u fun a ha => hu a (Finset.mem_union_right s ha)]
