/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap.NextVisit
import TauCeti.Dynamics.Ergodic.InducedMap.PeriodicPts
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.Logic.Equiv.Set

/-!
# The first-return permutation along an injective map

Let `σ` be a permutation of `X` and `ι : E → X` an injective map whose values are periodic points
of `σ`. Following the cycle of `σ` from `ι x` until it first comes back to the range of `ι` gives a
permutation of `E`, the first-return permutation `Function.Injective.inducedPerm`. Its cycles are
those of `σ`, with the points outside the range of `ι` skipped.

This puts a cyclic order on a set `E` of objects placed at distinct points of the cycles of a
permutation. The successor closure of a labelled map orders the ends of its arcs in this way. The
first return of a permutation of a finite sum `α ⊕ β` to `α`, in
`TauCeti.GroupTheory.Perm.FirstReturn`, is the case of `Sum.inl`.

## Main definitions

* `Function.Injective.inducedPerm`: the first return of `σ` to the range of `ι`, on `E`.

## Main statements

* `Function.Injective.inducedPerm_apply_eq_iff`: its values in terms of the iterates of `σ`.
* `Function.Injective.sameCycle_inducedPerm_iff`: `x` and `y` are in one cycle exactly when `ι x`
  and `ι y` are in one cycle of `σ`.
-/

public section

open Equiv Set TauCeti

namespace Function.Injective

variable {X E : Type*} {σ : Perm X} {ι : E → X} (hι : Injective ι)
  (hσ : ∀ x, ι x ∈ periodicPts σ)

/-- The first-return permutation of `σ` along an injective map `ι` into its periodic points: the
image of `ι` is run through in the order of the cycles of `σ`. -/
noncomputable def inducedPerm : Perm E :=
  (Equiv.ofInjective ι hι).symm.permCongr <| BijOn.equiv (inducedMap σ (range ι)) <|
    bijOn_inducedMap_of_subset_periodicPts (range_subset_iff.2 hσ)

/-- The first-return permutation is the first-return map of `σ` to the range of `ι`. -/
theorem apply_inducedPerm (x : E) : ι (hι.inducedPerm hσ x) = inducedMap σ (range ι) (ι x) := by
  simp [inducedPerm, Equiv.permCongr_apply, Equiv.apply_ofInjective_symm]

/-- The image of `x` under the first-return permutation is the next visit to the range of `ι`. -/
theorem nextVisit_range_eq (x : E) :
    nextVisit σ (range ι) (ι x) = some (ι (hι.inducedPerm hσ x)) := by
  obtain ⟨n, hn, hx⟩ := Function.mem_periodicPts.1 (hσ x)
  rw [hι.apply_inducedPerm hσ]
  exact nextVisit_eq_some_inducedMap (positiveReturnTime_ne_top_iff.2 ⟨n, hn, x, hx.eq.symm⟩)

/-- The first-return permutation sends `x` to `y` exactly when `σ` leads from `ι x` to `ι y` in a
positive number of steps, without meeting the range of `ι` in between. -/
theorem inducedPerm_apply_eq_iff {x y : E} : hι.inducedPerm hσ x = y ↔
    ∃ n, 0 < n ∧ σ^[n] (ι x) = ι y ∧ ∀ i, 0 < i → i < n → σ^[i] (ι x) ∉ range ι := by
  rw [← hι.eq_iff, ← Option.some_inj, ← hι.nextVisit_range_eq hσ, nextVisit_eq_some_iff]
  simp

/-- **The first-return permutation has the cycles of `σ`**: `x` and `y` lie in one cycle exactly
when `ι x` and `ι y` lie in one cycle of `σ`. -/
theorem sameCycle_inducedPerm_iff {x y : E} :
    (hι.inducedPerm hσ).SameCycle x y ↔ σ.SameCycle (ι x) (ι y) := by
  have hiter (k : ℕ) (z : E) :
      ι ((hι.inducedPerm hσ)^[k] z) = (inducedMap σ (range ι))^[k] (ι z) :=
    (Semiconj.iterate_right (hι.apply_inducedPerm hσ) k z)
  have hstep (z : E) : σ.SameCycle (ι z) (ι (hι.inducedPerm hσ z)) := by
    rw [hι.apply_inducedPerm hσ, inducedMap_def, ← Perm.coe_pow]
    exact Perm.sameCycle_pow_right.2 (.refl _ _)
  constructor
  · intro h
    have hq : Quotient.mk (Perm.SameCycle.setoid σ) (ι x) = Quotient.mk _ (ι y) :=
      h.apply_eq_of_apply_eq (f := fun z ↦ Quotient.mk (Perm.SameCycle.setoid σ) (ι z))
        fun z ↦ Quotient.sound (hstep z).symm
    exact Quotient.exact hq
  · intro h
    obtain ⟨n, -, hn⟩ := h.exists_pos_pow_eq_of_mem_periodicPts (hσ x)
    rw [Perm.coe_pow] at hn
    obtain ⟨k, hk⟩ := exists_iterate_inducedMap_eq (T := σ) (A := range ι) (n := n) (x := ι x)
      (hn ▸ mem_range_self y)
    rw [← hiter, hn] at hk
    exact ⟨k, by simpa [Perm.coe_pow] using hι hk⟩

end Function.Injective
