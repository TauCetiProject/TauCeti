/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# First returns of a permutation

Let `σ` be a permutation of `X` and let `A : Set X`. A permutation `g` of a type `Y` *presents the
first return of `σ` to `A`* through an injection `e : Y → X` with range `A` when `e` intertwines
`g` with the first-return map `TauCeti.inducedMap σ A`. Its cycles are the cycles of `σ` with the
points outside `A` skipped:

* `Function.Semiconj.sameCycle_iff_of_inducedMap`: two points of `Y` lie in one cycle of `g` iff
  their images lie in one cycle of `σ`;
* `Function.Semiconj.minimalPeriod_eq_ncard_of_inducedMap`: the length of a cycle of `g` is the
  number of points of `A` in the corresponding cycle of `σ`;
* `Function.Semiconj.orbitCount_eq_of_inducedMap`: if every cycle of `σ` meets `A`, then `g` and
  `σ` have the same number of cycles. For the complement `A` of two points `a` and `b`, this
  condition holds when `σ` fixes neither point and does not exchange them
  (`Equiv.Perm.exists_mem_compl_pair_sameCycle`).

This describes the cells of a combinatorial map after some of its darts have been deleted. For a
permutation of a sum type and `e = Sum.inl`, the first statement is
`Equiv.Perm.sameCycle_firstReturnInl_iff`.
-/

public section

open Equiv Equiv.Perm Set TauCeti

namespace Function.Semiconj

variable {X Y : Type*} {σ : Perm X} {A : Set X} {g : Perm Y} {e : Y → X}

/-- **The cycles of the first return are the cycles of `σ`.** Let `g` present the first return of
`σ` to `A` through `e`. Then `y` lies in the cycle of `x` under `g` iff `e y` lies in the cycle of
`e x` under `σ`. -/
theorem sameCycle_iff_of_inducedMap (hg : Semiconj e g (inducedMap σ A)) (he : Injective e)
    (hA : range e = A) {x y : Y} : g.SameCycle x y ↔ σ.SameCycle (e x) (e y) := by
  have key {x y : Y} {n : ℕ} (hn : σ^[n] (e x) = e y) : g.SameCycle x y := by
    obtain ⟨k, hk⟩ := exists_iterate_inducedMap_eq (T := σ) (A := A) (n := n) (x := e x)
      (hn ▸ hA ▸ mem_range_self y)
    exact ⟨k, he (by rw [zpow_natCast, coe_pow, hg.iterate_right k x, hk, hn])⟩
  refine ⟨fun h ↦ h.map_of_forall_sameCycle_apply fun z ↦ ?_, ?_⟩
  · rw [hg, inducedMap_def, ← coe_pow]
    exact sameCycle_pow_right.2 (SameCycle.refl _ _)
  · rintro ⟨i, hi⟩
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · exact key (by rw [← hi, zpow_natCast, coe_pow])
    · rw [zpow_neg, zpow_natCast, inv_eq_iff_eq, coe_pow] at hi
      exact (key hi.symm).symm

/-- The length of the cycle of `x` under a permutation presenting the first return of `σ` to `A` is
the number of points of `A` in the cycle of `e x` under `σ`. An infinite cycle has length `0`, and
an infinite set has `0` points. -/
theorem minimalPeriod_eq_ncard_of_inducedMap (hg : Semiconj e g (inducedMap σ A))
    (he : Injective e) (hA : range e = A) (x : Y) :
    minimalPeriod g x = ({z | σ.SameCycle (e x) z} ∩ A).ncard := by
  rw [← ncard_setOf_sameCycle, ← ncard_image_of_injective _ he, ← hA,
    ← image_preimage_eq_inter_range]
  congr 2
  ext y
  exact hg.sameCycle_iff_of_inducedMap he hA

/-- If all cycles of `σ` meet `A`, then a permutation presenting the first return of `σ` to `A` has
as many cycles as `σ`. When there are infinitely many cycles, both numbers are `0`. -/
theorem orbitCount_eq_of_inducedMap (hg : Semiconj e g (inducedMap σ A)) (he : Injective e)
    (hA : range e = A) (hmeet : ∀ x, ∃ a ∈ A, σ.SameCycle a x) :
    orbitCount g = orbitCount σ := by
  have hiff (x y : Y) : g.SameCycle x y ↔ σ.SameCycle (e x) (e y) :=
    hg.sameCycle_iff_of_inducedMap he hA
  rw [orbitCount_def, orbitCount_def]
  refine Nat.card_congr <| Equiv.ofBijective
    (Quotient.map (sa := SameCycle.setoid g) (sb := SameCycle.setoid σ) e
      fun x y h ↦ (hiff x y).1 h) ⟨?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((hiff x y).2 (Quotient.exact h))
  · rintro ⟨x⟩
    obtain ⟨_, ha, hax⟩ := hmeet x
    rw [← hA] at ha
    obtain ⟨y, rfl⟩ := ha
    exact ⟨Quotient.mk _ y, Quotient.sound hax⟩

end Function.Semiconj
