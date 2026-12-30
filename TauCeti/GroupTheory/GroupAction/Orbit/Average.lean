/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Averaging over a finite orbit

Let a group `G` act on an abelian group `V`, let `H` be a subgroup of `V`, and let `v` be an
element of `V` with finite orbit. If `g • v - v` lies in `H` for all `g`, then a positive multiple
of `v` is fixed by `G` modulo `H` in the strong sense: it differs by an element of `H` from an
element of `V` that is fixed by `G`, the sum of the orbit of `v`.

## Main results

* `TauCeti.exists_nsmul_sub_mem_of_finite_orbit`: the statement above.
-/

public section

namespace TauCeti

open MulAction

/-- **Averaging over a finite orbit.** If `v` has finite orbit under `G` and every difference
`g • v - v` lies in the subgroup `H`, then some positive multiple of `v` differs from an element
fixed by `G` by an element of `H`. -/
theorem exists_nsmul_sub_mem_of_finite_orbit {G V : Type*} [Group G] [AddCommGroup V]
    [DistribMulAction G V] {H : AddSubgroup V} {v : V} (hfin : (orbit G v).Finite)
    (h : ∀ g : G, g • v - v ∈ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ m ∈ FixedPoints.addSubgroup G V, n • v - m ∈ H := by
  have := hfin.fintype
  have : Nonempty (orbit G v) := ⟨⟨v, mem_orbit_self v⟩⟩
  refine ⟨Fintype.card (orbit G v), Fintype.card_ne_zero, ∑ w : orbit G v, (w : V), ?_, ?_⟩
  · rw [FixedPoints.mem_addSubgroup]
    intro g
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ orbit.coe_smul.symm
  · rw [← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine sum_mem fun w _ ↦ ?_
    obtain ⟨g, hg⟩ := w.property
    rw [← hg, ← neg_sub]
    exact neg_mem (h g)

end TauCeti
