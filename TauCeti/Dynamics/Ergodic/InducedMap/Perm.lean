/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Cycle.Pair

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
* `Function.Semiconj.orbitCount_eq_ncard_of_inducedMap`: the number of cycles of `g` is the number
  of cycles of `σ` that meet `A`;
* `Function.Semiconj.orbitCount_eq_of_inducedMap`: if every cycle of `σ` meets `A`, then `g` and
  `σ` have the same number of cycles. For the complement `A` of two points `a` and `b`, this
  condition holds when `σ` fixes neither point and does not exchange them
  (`Equiv.Perm.exists_mem_compl_pair_sameCycle`);
* `Function.Semiconj.orbitCount_add_of_inducedMap_compl_pair`: if `σ` has finitely many cycles and
  `A` is the complement of two points that `σ` does not exchange, then `σ` has one more cycle than
  `g` for each of the two points that it fixes.
* `Function.Semiconj.orbitCount_add_one_of_inducedMap_compl_pair_of_exchange`: deleting
  two exchanged points removes one cycle.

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

/-- The number of cycles of a permutation presenting the first return of `σ` to `A` is the number of
cycles of `σ` that meet `A`. When there are infinitely many such cycles, both numbers are `0`. -/
theorem orbitCount_eq_ncard_of_inducedMap (hg : Semiconj e g (inducedMap σ A)) (he : Injective e)
    (hA : range e = A) :
    orbitCount g = (Quotient.mk (SameCycle.setoid σ) '' A).ncard := by
  have hiff (x y : Y) : g.SameCycle x y ↔ σ.SameCycle (e x) (e y) :=
    hg.sameCycle_iff_of_inducedMap he hA
  rw [orbitCount_def, ← Nat.card_coe_set_eq, ← hA, ← range_comp]
  refine Nat.card_congr <| (Quotient.congrRight fun x y ↦ ?_).trans
    (Setoid.quotientKerEquivRange (Quotient.mk (SameCycle.setoid σ) ∘ e))
  rw [Setoid.ker_def, comp_apply, comp_apply, Quotient.eq]
  exact hiff x y

/-- If all cycles of `σ` meet `A`, then a permutation presenting the first return of `σ` to `A` has
as many cycles as `σ`. When there are infinitely many cycles, both numbers are `0`. -/
theorem orbitCount_eq_of_inducedMap (hg : Semiconj e g (inducedMap σ A)) (he : Injective e)
    (hA : range e = A) (hmeet : ∀ x, ∃ a ∈ A, σ.SameCycle a x) :
    orbitCount g = orbitCount σ := by
  have huniv : Quotient.mk (SameCycle.setoid σ) '' A = univ := by
    refine eq_univ_of_forall (Quotient.ind fun x ↦ ?_)
    obtain ⟨a, ha, hax⟩ := hmeet x
    exact ⟨a, ha, Quotient.sound hax⟩
  rw [hg.orbitCount_eq_ncard_of_inducedMap he hA, huniv, ncard_univ, orbitCount_def]

/-- **Deleting two points from the cycles of a permutation.** Let `σ` be a permutation with finitely
many cycles that does not exchange `a` and `b`, and let `g` present the first return of `σ` to the
other points. Then `σ` has one more cycle than `g` for each of the points `a` and `b` that it
fixes. -/
theorem orbitCount_add_of_inducedMap_compl_pair [Finite (Quotient (SameCycle.setoid σ))]
    [DecidableEq X] {a b : X}
    (hg : Semiconj e g (inducedMap σ {a, b}ᶜ)) (he : Injective e) (hA : range e = {a, b}ᶜ)
    (hσ : ¬ (σ a = b ∧ σ b = a)) :
    orbitCount g + ((if σ a = a then 1 else 0) + if σ b = b then 1 else 0) = orbitCount σ := by
  let F : Set X := {x | x ∈ ({a, b} : Set X) ∧ σ x = x}
  have hF : F.ncard = (if σ a = a then 1 else 0) + if σ b = b then 1 else 0 := by
    obtain rfl | hab := eq_or_ne a b
    · have ha : σ a ≠ a := by simpa using hσ
      simp +contextual [F, ha, eq_empty_iff_forall_notMem]
    have hF' : F = ↑(({a, b} : Finset X).filter fun x ↦ σ x = x) := by
      ext x
      simp [F]
    rw [hF', ncard_coe_finset, Finset.card_filter, Finset.sum_pair hab]
  -- The cycles that do not meet the complement of `{a, b}` are those of the points of `F`.
  have himage : (Quotient.mk (SameCycle.setoid σ) '' {a, b}ᶜ)ᶜ =
      Quotient.mk (SameCycle.setoid σ) '' F := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨x⟩ hx
      refine ⟨x, ?_, rfl⟩
      by_contra hF
      obtain ⟨z, hz, hzx⟩ :=
        exists_mem_compl_pair_sameCycle hσ fun hmem hfix ↦ hF ⟨hmem, hfix⟩
      exact hx ⟨z, hz, Quotient.sound hzx⟩
    · rintro _ ⟨x, ⟨hx, hfix⟩, rfl⟩ ⟨z, hz, hzx⟩
      exact hz ((Quotient.exact hzx).eq_of_right hfix ▸ hx)
  have hinj : InjOn (Quotient.mk (SameCycle.setoid σ)) F := fun x hx y _ h ↦
    (Quotient.exact h).eq_of_left hx.2
  rw [hg.orbitCount_eq_ncard_of_inducedMap he hA, ← hF, ← hinj.ncard_image, ← himage,
    ncard_add_ncard_compl, orbitCount_def]

/-- Deleting two points exchanged by a permutation with finitely many cycles removes
exactly one cycle. -/
theorem orbitCount_add_one_of_inducedMap_compl_pair_of_exchange
    [Finite (Quotient (SameCycle.setoid σ))] {a b : X}
    (hg : Semiconj e g (inducedMap σ {a, b}ᶜ)) (he : Injective e) (hA : range e = {a, b}ᶜ)
    (ha : σ a = b) (hb : σ b = a) : orbitCount g + 1 = orbitCount σ := by
  have himage : (Quotient.mk (SameCycle.setoid σ) '' {a, b}ᶜ)ᶜ =
      {Quotient.mk (SameCycle.setoid σ) a} := by
    ext ⟨x⟩
    constructor
    · intro hx
      apply Quotient.sound
      exact (sameCycle_iff_mem_pair_of_exchange ha hb).mpr
        (Classical.byContradiction fun h ↦ hx ⟨x, h, rfl⟩)
    · rintro hx ⟨y, hy, heq⟩
      exact hy ((sameCycle_iff_mem_pair_of_exchange ha hb).mp
        (Quotient.exact (heq.trans (mem_singleton_iff.mp hx))))
  rw [hg.orbitCount_eq_ncard_of_inducedMap he hA, ← ncard_singleton
    (Quotient.mk (SameCycle.setoid σ) a), ← himage, ncard_add_ncard_compl, orbitCount_def]

end Function.Semiconj
