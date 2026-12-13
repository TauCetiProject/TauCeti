/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Logic.Equiv.Set

/-!
# A cycle inside an invariant set of a self-map

Let `f : α → α` be a self-map of a finite type and let `s` be a nonempty set with `f '' s ⊆ s`
on which `f` has no fixed point. Then some cyclic permutation `c` has its support in `s` and
agrees with `f` on its support: the forward orbit of a point of `s` enters a periodic orbit of
`f` inside `s`, and this periodic orbit is a cycle of `f`.

## Main statements

* `Set.MapsTo.exists_isCycle`: a nonempty `f`-invariant set without fixed points of `f` contains
  the support of a cyclic permutation that agrees with `f` on its support.
-/

public section

open Equiv Equiv.Perm Function

namespace Set.MapsTo

variable {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} {s : Set α}

/-- If a self-map `f` of a finite type maps a nonempty set `s` into itself and has no fixed point
in `s`, then there is a cyclic permutation `c` whose support lies in `s` and which agrees with `f`
on its support. -/
theorem exists_isCycle (hs : MapsTo f s s) (hf : ∀ x ∈ s, f x ≠ x) (hne : s.Nonempty) :
    ∃ c : Perm α, c.IsCycle ∧ ∀ x ∈ c.supportFinset, x ∈ s ∧ c x = f x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  -- a point of `s` on a periodic orbit of `f`
  set y := f^[Nat.card α] x₀
  have hyp : y ∈ periodicPts f := iterate_mem_periodicPts_of_card_le le_rfl x₀
  have hys : y ∈ s := hs.iterate _ hx₀
  -- `σ` acts as `f` on the periodic points of `f` and fixes every other point
  let σ : Perm α := ofSubtype ((bijOn_periodicPts f).equiv f)
  have hσ {x : α} (hx : x ∈ periodicPts f) : σ x = f x := by
    rw [ofSubtype_apply_of_mem _ hx, BijOn.equiv_apply]
  -- the periodic points of `f` in `s` form a `σ`-invariant set
  have hInv : MapsTo σ (periodicPts f ∩ s) (periodicPts f ∩ s) :=
    ((bijOn_periodicPts f).mapsTo.inter_inter hs).congr (fun _ hx ↦ (hσ hx.1).symm)
  have hmem {x : α} (hx : x ∈ (σ.cycleOf y).supportFinset) : x ∈ periodicPts f ∩ s := by
    obtain ⟨k, rfl⟩ := ((mem_supportFinset_cycleOf_iff.mp hx).1).exists_nat_pow_eq
    exact hInv.perm_pow k ⟨hyp, hys⟩
  refine ⟨σ.cycleOf y, isCycle_cycleOf σ (by rw [hσ hyp]; exact hf y hys), fun x hx ↦
    ⟨(hmem hx).2, ?_⟩⟩
  rw [((mem_supportFinset_cycleOf_iff.mp hx).1).cycleOf_apply, hσ (hmem hx).1]

end Set.MapsTo
