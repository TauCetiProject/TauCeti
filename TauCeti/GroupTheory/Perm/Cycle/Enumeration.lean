/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Algebra.BigOperators.Finset.Range
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Enumerating a finite set along the cycles of a permutation

Let `σ` be a permutation of a finite type `α`, and let `rep : J → α` pick exactly one point on every
cycle of `σ`, that is `∀ x, ∃! j, σ.SameCycle (rep j) x`. The representatives `Quotient.out` of the
cycle quotient are one such choice (`Equiv.Perm.existsUnique_sameCycle_out`). Each point of `α` is
`σ ^ i` of exactly one representative `rep j`, with `i` less than the length
`Function.minimalPeriod σ (rep j)` of its cycle. This file packages that enumeration as an
equivalence

`Equiv.Perm.sigmaCycleEquiv σ rep hrep : (Σ j, Fin (minimalPeriod σ (rep j) - 1 + 1)) ≃ α`,
`⟨j, i⟩ ↦ (σ ^ i) (rep j)`,

under which `σ` becomes the cyclic shift `finRotate` on every fibre
(`Equiv.Perm.sigmaCycleEquiv_finRotate`). The length is written `(… - 1) + 1` because cycles of a
finite type are nonempty, and an enumeration of this form is what a decomposition of a basis into
weighted cycles takes as input: for a linear map permuting a basis up to scalars, it identifies
the fixed vectors cycle by cycle.

Mathlib's `MulAction.selfEquivSigmaOrbits` combined with `MulAction.orbitZPowersEquiv` gives the
same decomposition with fibres `ZMod (minimalPeriod σ x)` over the orbits of `Subgroup.zpowers σ`.
The form here is indexed by an arbitrary choice of cycle representatives and has `Fin` fibres, on
which `σ` is `finRotate`.

## Main definitions

* `Equiv.Perm.SameCycleQuotient`, `Equiv.Perm.CycleCarrier`: the cycles of `σ` and their points,
  with `Equiv.Perm.equivSigmaCycleCarrier : α ≃ Σ q, σ.CycleCarrier q`.
* `Equiv.Perm.cycleIterateEquiv`: the points of a periodic cycle indexed by the iterates below its
  minimal period, on which `σ` is `finRotate` (`Equiv.Perm.cycleIterateEquiv_finRotate`,
  `Equiv.Perm.cycleIterateEquiv_symm_apply_right`).
* `Equiv.Perm.sigmaCycleEquiv`: the enumeration of `α` along the cycles of `σ`.
* `Equiv.Perm.orbitElemEquiv`: the enumeration along the `⟨σ⟩`-orbits with the representatives
  `Quotient.out`, with fibres `Fin (minimalPeriod (σ • ·) ω.out)`
  (`Equiv.Perm.orbitElemEquiv_apply`, `Equiv.Perm.orbitElemEquiv_succ`).

## Main results

* `Equiv.Perm.IsCycle.exists_equiv_zmod`: for a cycle `σ` moving every point of `α`, some
  bijection `e : ZMod (Fintype.card α) ≃ α` numbers the points along the cycle,
  `σ (e k) = e (k + 1)` (adapted from B. Braams, `lean-POLY`,
  <https://github.com/bjbraams/lean-POLY>, file `POLY/Composition/BurnsideSchur.lean`).
* `Equiv.Perm.existsUnique_sameCycle_out`: the representatives `Quotient.out` of the cycle quotient
  pick exactly one point on every cycle.
* `Equiv.Perm.finite_of_existsUnique_sameCycle`: a choice of one point on every cycle of a
  permutation of a finite type is indexed by a finite type.
* `Equiv.Perm.minimalPeriod_pos` and the instance `Equiv.Perm.neZero_minimalPeriod`: the cycles of a
  permutation of a finite type have positive length.
* `Equiv.Perm.sigmaCycleEquiv_finRotate`: `σ` acts as the cyclic shift on every cycle.
* `Equiv.Perm.sigmaCycleEquiv_symm_fst`: a point lies in the enumerated cycle it belongs to.
* `Equiv.Perm.prod_range_minimalPeriod`: a product over the iterates of a point below the length
  of its cycle is the product over the points of that cycle.
* `Equiv.Perm.prod_range_pow_eq_pow_prod_cycle`: a product over complete periods is a power
  of the distinct-cycle product, with exponent the number of periods.
* `Equiv.Perm.prod_fin_eq_prod_range_minimalPeriod`,
  `Equiv.Perm.prod_sigmaCycleEquiv_eq_prod_range`: a product along an enumerated cycle is the
  product over the iterates of its representative below the length of the cycle.
* `Equiv.Perm.partialProd_init_sigmaCycleEquiv`: the prefix products along an enumerated cycle are
  the products over the first `i` iterates of its representative.
* `Equiv.Perm.prod_quotient_sameCycle_prod_range`: a product over a finite type is the product
  over the cycles of `σ` of the products along the cycles;
  `Equiv.Perm.sum_quotient_sameCycle_sum_range` is the additive version.
-/

public section

open Function

namespace Equiv.Perm

variable {α : Type*} (σ : Perm α)

/-- A point lies in the cycle `O` exactly when it lies in the cycle of the representative
`O.out`. -/
theorem sameCycle_out_iff {x : α} {O : Quotient (SameCycle.setoid σ)} :
    σ.SameCycle O.out x ↔ (⟦x⟧ : Quotient (SameCycle.setoid σ)) = O := by
  conv_rhs => rw [← Quotient.out_eq O]
  exact ⟨fun h ↦ Quotient.sound h.symm, fun h ↦ (Quotient.exact h).symm⟩

/-- The iterates of the representative of a cycle stay in that cycle. -/
@[simp]
theorem mk_pow_apply_out (O : Quotient (SameCycle.setoid σ)) (n : ℕ) :
    (⟦(σ ^ n) O.out⟧ : Quotient (SameCycle.setoid σ)) = O :=
  (σ.sameCycle_out_iff).mp ⟨(n : ℤ), by simp⟩

/-- The representatives `Quotient.out` pick exactly one point on every cycle. -/
theorem existsUnique_sameCycle_out (x : α) :
    ∃! O : Quotient (SameCycle.setoid σ), σ.SameCycle O.out x :=
  ⟨⟦x⟧, σ.sameCycle_out_iff.mpr rfl, fun _ h ↦ (σ.sameCycle_out_iff.mp h).symm⟩

/-- The quotient by the relation of belonging to the same cycle. -/
abbrev SameCycleQuotient := Quotient (SameCycle.setoid σ)

/-- The points in the cycle indexed by the quotient class `q`. -/
abbrev CycleCarrier (q : σ.SameCycleQuotient) := {x : α // σ.SameCycle q.out x}

/-- A permutation's underlying type is the disjoint union of its cycles. -/
noncomputable def equivSigmaCycleCarrier : α ≃ (q : σ.SameCycleQuotient) × σ.CycleCarrier q :=
  (Equiv.sigmaFiberEquiv (Quotient.mk (SameCycle.setoid σ))).symm.trans
    (Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight
      fun _ ↦ σ.sameCycle_out_iff.symm)

/-- The cycle of a point is its class modulo the same-cycle relation. -/
@[simp] theorem equivSigmaCycleCarrier_apply_fst (x : α) :
    (σ.equivSigmaCycleCarrier x).1 = ⟦x⟧ := (rfl)

/-- The carrier point of a point's cycle coordinates is the point itself. -/
@[simp] theorem equivSigmaCycleCarrier_apply_snd_coe (x : α) :
    ((σ.equivSigmaCycleCarrier x).2 : α) = x := (rfl)

/-- Forgetting a cycle class and its carrier proof recovers the underlying point. -/
@[simp] theorem equivSigmaCycleCarrier_symm_apply
    (x : (q : σ.SameCycleQuotient) × σ.CycleCarrier q) :
    σ.equivSigmaCycleCarrier.symm x = x.2.val := (rfl)

/-- The points in a periodic cycle are indexed by iterates below its minimal period. -/
noncomputable def cycleIterateEquiv (a : α) (ha : 0 < minimalPeriod σ a) :
    Fin (minimalPeriod σ a) ≃ {x : α // σ.SameCycle a x} :=
  Equiv.ofBijective (fun i ↦ ⟨σ^[i] a, ⟨(i : ℤ), by simp [coe_pow]⟩⟩) (by
    constructor
    · intro i j h
      exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
        (congrArg Subtype.val h))
    · intro x
      obtain ⟨j, hj⟩ := x.property
      let d := minimalPeriod σ a
      have hd : (0 : ℤ) < d := by exact_mod_cast ha
      have hnonneg : 0 ≤ j % (d : ℤ) := Int.emod_nonneg _ hd.ne'
      refine ⟨⟨(j % (d : ℤ)).toNat, ?_⟩, Subtype.ext ?_⟩
      · exact_mod_cast (Int.toNat_of_nonneg hnonneg).trans_lt (Int.emod_lt_of_pos _ hd)
      · simp only [← coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
        exact (MulAction.zpow_smul_mod_minimalPeriod σ a j).trans hj)

/-- The coordinates in the cycle enumeration are given by iterates. -/
@[simp]
theorem cycleIterateEquiv_apply_val (a : α) (ha : 0 < minimalPeriod σ a)
    (i : Fin (minimalPeriod σ a)) : (σ.cycleIterateEquiv a ha i).val = σ^[i] a := (rfl)

/-- `σ` advances the iterate index of a periodic cycle by one, cyclically. -/
theorem cycleIterateEquiv_finRotate (a : α) (ha : 0 < minimalPeriod σ a)
    (i : Fin (minimalPeriod σ a)) :
    (σ.cycleIterateEquiv a ha (finRotate _ i)).val = σ (σ.cycleIterateEquiv a ha i).val := by
  have h : ((finRotate _ i : Fin _) : ℕ) = (i + 1) % minimalPeriod σ a := by
    simp [finRotate_apply, Fin.val_add]
  rw [cycleIterateEquiv_apply_val, cycleIterateEquiv_apply_val, h, iterate_mod_minimalPeriod_eq,
    iterate_succ_apply']

/-- The iterate index of `σ x` on a periodic cycle is the cyclic successor of that of `x`. -/
theorem cycleIterateEquiv_symm_apply_right (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) :
    (σ.cycleIterateEquiv a ha).symm ⟨σ x, x.property.apply_right⟩ =
      finRotate _ ((σ.cycleIterateEquiv a ha).symm x) := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (by rw [cycleIterateEquiv_finRotate, Equiv.apply_symm_apply])

/-- Iterating `σ` from `a` as many times as the iterate index of a point of its cycle reaches that
point. -/
theorem pow_cycleIterateEquiv_symm_apply (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) : (σ ^ ((σ.cycleIterateEquiv a ha).symm x : ℕ)) a = x := by
  rw [coe_pow, ← σ.cycleIterateEquiv_apply_val a ha, Equiv.apply_symm_apply]

/-- The iterate index of a point of a periodic cycle is at most any number of steps leading to it
from `a`. -/
theorem cycleIterateEquiv_symm_le_of_pow_apply_eq (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) {k : ℕ} (hk : (σ ^ k) a = x) :
    ((σ.cycleIterateEquiv a ha).symm x : ℕ) ≤ k := by
  have h : σ^[k % minimalPeriod σ a] a = σ^[((σ.cycleIterateEquiv a ha).symm x : ℕ)] a := by
    rw [iterate_mod_minimalPeriod_eq, ← coe_pow, hk, ← coe_pow, pow_cycleIterateEquiv_symm_apply]
  rw [← (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ ha) (Fin.isLt _)).1 h]
  exact Nat.mod_le _ _

/-- The base point `a` is the only point of its periodic cycle with iterate index zero. -/
theorem cycleIterateEquiv_symm_eq_zero_iff (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) :
    ((σ.cycleIterateEquiv a ha).symm x : ℕ) = 0 ↔ (x : α) = a := by
  refine ⟨fun h => ?_, fun h => Nat.le_zero.1 (σ.cycleIterateEquiv_symm_le_of_pow_apply_eq a ha x
    (by rw [pow_zero, one_apply, h]))⟩
  simpa [h] using (σ.pow_cycleIterateEquiv_symm_apply a ha x).symm

/-- Applying `σ` advances the iterate index on a periodic cycle by one modulo its length. -/
theorem cycleIterateEquiv_symm_apply_right_val_mod (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) :
    ((σ.cycleIterateEquiv a ha).symm ⟨σ x, x.property.apply_right⟩ : ℕ) =
      ((σ.cycleIterateEquiv a ha).symm x + 1) % minimalPeriod σ a := by
  rw [cycleIterateEquiv_symm_apply_right]
  simp [finRotate_apply, Fin.val_add]

/-- Applying `σ` increases the iterate index on a periodic cycle by one, unless it returns to the
base point `a`. -/
theorem cycleIterateEquiv_symm_apply_right_val (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) (hx : σ x ≠ a) :
    ((σ.cycleIterateEquiv a ha).symm ⟨σ x, x.property.apply_right⟩ : ℕ) =
      (σ.cycleIterateEquiv a ha).symm x + 1 := by
  have h := σ.cycleIterateEquiv_symm_apply_right_val_mod a ha x
  refine h.trans (Nat.mod_eq_of_lt (lt_of_le_of_ne (Fin.isLt _) fun he => hx ?_))
  rwa [he, Nat.mod_self, cycleIterateEquiv_symm_eq_zero_iff] at h

/-- The predecessor `σ⁻¹ a` of the base point has the largest iterate index on its periodic
cycle. -/
theorem cycleIterateEquiv_symm_le_symm_apply_symm (a : α) (ha : 0 < minimalPeriod σ a)
    (x : {x : α // σ.SameCycle a x}) :
    ((σ.cycleIterateEquiv a ha).symm x : ℕ) ≤
      (σ.cycleIterateEquiv a ha).symm ⟨σ.symm a, (SameCycle.refl σ a).symm_apply_right⟩ := by
  have h := σ.cycleIterateEquiv_symm_apply_right_val_mod a ha
    ⟨σ.symm a, (SameCycle.refl σ a).symm_apply_right⟩
  rw [(σ.cycleIterateEquiv_symm_eq_zero_iff a ha _).2 (Equiv.apply_symm_apply σ a)] at h
  refine Nat.le_of_lt_succ (((σ.cycleIterateEquiv a ha).symm x).isLt.trans_le ?_)
  exact Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero h.symm)

/-- The points of a finite set can be numbered by `ℤ/n`, `n` the number of points, along a cycle `σ`
that moves every point: for some bijection `e : ZMod n ≃ α`, `σ (e k) = e (k + 1)`. -/
theorem IsCycle.exists_equiv_zmod [Fintype α] [DecidableEq α] {σ : Perm α} (hcyc : σ.IsCycle)
    (hsupp : σ.supportFinset.card = Fintype.card α) :
    ∃ e : ZMod (Fintype.card α) ≃ α, ∀ k, σ (e k) = e (k + 1) := by
  have hmove (y : α) : σ y ≠ y := mem_supportFinset_iff.1 <| by
    rw [Finset.eq_univ_of_card _ hsupp]
    exact Finset.mem_univ y
  obtain ⟨x₀, -, -⟩ := id hcyc
  have : Nonempty α := ⟨x₀⟩
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  have horbit := TauCeti.orbitCount_eq_one_of_forall_sameCycle
    (σ := σ) fun x y ↦ hcyc.sameCycle (hmove x) (hmove y)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_permCongr_eq_finRotate horbit
  refine ⟨(ZMod.finEquiv _).symm.toEquiv.trans e.symm, fun k ↦ ?_⟩
  apply e.injective
  simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    Equiv.apply_symm_apply, map_add, map_one]
  rw [← Equiv.permCongr_apply, he, finRotate_apply]

variable {J : Type*} (rep : J → α) (hrep : ∀ x, ∃! j, σ.SameCycle (rep j) x)

include hrep in
/-- Distinct cycles have distinct representatives. -/
theorem injective_of_existsUnique_sameCycle : Injective rep := fun j k h ↦
  (hrep (rep k)).unique (h ▸ SameCycle.refl σ (rep j)) (SameCycle.refl σ (rep k))

include hrep in
/-- The representatives of distinct cycles are not on the same cycle. -/
theorem pairwise_not_sameCycle_of_existsUnique_sameCycle :
    Pairwise fun j k ↦ ¬ σ.SameCycle (rep j) (rep k) := fun _ k hjk h ↦
  hjk ((hrep (rep k)).unique h (SameCycle.refl σ (rep k)))

variable [Finite α]

include hrep in
/-- A choice of one point on every cycle of a permutation of a finite type is indexed by a finite
type. -/
theorem finite_of_existsUnique_sameCycle : Finite J :=
  Finite.of_injective rep (σ.injective_of_existsUnique_sameCycle rep hrep)

/-- Every point of a finite type has positive period under a permutation. -/
theorem minimalPeriod_pos (x : α) : 0 < minimalPeriod σ x :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

/-- The cycle lengths of a permutation of a finite type are nonzero. This is the form of
`MulAction.minimalPeriod_pos` in which the permutation is applied as a function. -/
instance neZero_minimalPeriod (x : α) : NeZero (minimalPeriod σ x) :=
  .of_pos (σ.minimalPeriod_pos x)

/-- Every point of a finite type has positive period under a permutation, so its period is the
successor of its predecessor. -/
theorem minimalPeriod_sub_one_add_one (x : α) :
    minimalPeriod σ x - 1 + 1 = minimalPeriod σ x :=
  Nat.sub_add_cancel (σ.minimalPeriod_pos x)

include hrep in
private theorem bijective_sigmaCycle :
    Bijective fun x : Σ j : J, Fin (minimalPeriod σ (rep j) - 1 + 1) ↦
      (σ ^ (x.2 : ℕ)) (rep x.1) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · rintro ⟨j, i⟩ ⟨k, l⟩ h
    dsimp only at h
    obtain rfl : j = k := (hrep ((σ ^ (l : ℕ)) (rep k))).unique
      (h ▸ ⟨(i : ℤ), by simp⟩) ⟨(l : ℤ), by simp⟩
    have hi := lt_of_lt_of_eq i.isLt (σ.minimalPeriod_sub_one_add_one (rep j))
    have hl := lt_of_lt_of_eq l.isLt (σ.minimalPeriod_sub_one_add_one (rep j))
    rw [coe_pow, coe_pow, iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl] at h
    rw [Fin.ext h]
  · obtain ⟨j, hj, -⟩ := hrep y
    obtain ⟨k, hk⟩ := hj.exists_nat_pow_eq
    have hpos := σ.minimalPeriod_pos (rep j)
    refine ⟨⟨j, ⟨k % minimalPeriod σ (rep j), ?_⟩⟩, ?_⟩
    · rw [minimalPeriod_sub_one_add_one]
      exact Nat.mod_lt k hpos
    · dsimp only
      rw [coe_pow, iterate_mod_minimalPeriod_eq, ← coe_pow, hk]

/-- **The enumeration of a finite type along the cycles of a permutation.** The pair `⟨j, i⟩` of a
cycle representative `rep j` of `σ` and an index `i` below the length
`Function.minimalPeriod σ (rep j)` of its cycle goes to the iterate `(σ ^ i) (rep j)`. The length is
written `(minimalPeriod σ (rep j) - 1) + 1`, which is the length since cycles are nonempty. -/
noncomputable def sigmaCycleEquiv :
    (Σ j : J, Fin (minimalPeriod σ (rep j) - 1 + 1)) ≃ α :=
  Equiv.ofBijective _ (σ.bijective_sigmaCycle rep hrep)

@[simp]
theorem sigmaCycleEquiv_apply (j : J) (i : Fin (minimalPeriod σ (rep j) - 1 + 1)) :
    σ.sigmaCycleEquiv rep hrep ⟨j, i⟩ = (σ ^ (i : ℕ)) (rep j) := by
  simp [sigmaCycleEquiv]

/-- `σ` acts as the cyclic shift `finRotate` on every enumerated cycle. -/
theorem sigmaCycleEquiv_finRotate (j : J) (i : Fin (minimalPeriod σ (rep j) - 1 + 1)) :
    σ.sigmaCycleEquiv rep hrep ⟨j, finRotate _ i⟩ = σ (σ.sigmaCycleEquiv rep hrep ⟨j, i⟩) := by
  rw [sigmaCycleEquiv_apply, sigmaCycleEquiv_apply, coe_pow, coe_pow,
    ← iterate_succ_apply' (⇑σ) (i : ℕ) (rep j), coe_finRotate]
  split_ifs with h
  · simp only [h, Fin.val_last, Nat.succ_eq_add_one, minimalPeriod_sub_one_add_one,
      iterate_zero_apply, iterate_minimalPeriod]
  · rfl

/-- The points enumerated along the cycle of `rep j` are points of that cycle. -/
theorem sameCycle_sigmaCycleEquiv (j : J) (i : Fin (minimalPeriod σ (rep j) - 1 + 1)) :
    σ.SameCycle (rep j) (σ.sigmaCycleEquiv rep hrep ⟨j, i⟩) :=
  ⟨(i : ℤ), by simp⟩

/-- The enumerated cycle containing a point is the cycle of that point. -/
theorem sigmaCycleEquiv_symm_fst {x : α} {j : J} (h : σ.SameCycle (rep j) x) :
    ((σ.sigmaCycleEquiv rep hrep).symm x).1 = j := by
  obtain ⟨⟨k, i⟩, rfl⟩ := (σ.sigmaCycleEquiv rep hrep).surjective x
  rw [Equiv.symm_apply_apply]
  exact (hrep _).unique (σ.sameCycle_sigmaCycleEquiv rep hrep k i) h

omit [Finite α] in
/-- A product over the iterates of a point below the length of its cycle is the product over the
points of that cycle. -/
@[to_additive /-- A sum over the iterates of a point below the length of its cycle is the sum over
the points of that cycle. -/]
theorem prod_range_minimalPeriod [Fintype α] [DecidableRel σ.SameCycle] {M : Type*}
    [CommMonoid M] (f : α → M) (x : α) :
    ∏ k ∈ Finset.range (minimalPeriod σ x), f ((σ ^ k) x) = ∏ y with σ.SameCycle x y, f y := by
  refine Finset.prod_bij (fun k _ ↦ (σ ^ k) x)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(k : ℤ), by simp⟩⟩)
    (fun k hk l hl h ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · rw [coe_pow, coe_pow] at h
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp hk)
      (Finset.mem_range.mp hl)).mp h
  · obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hy).2.exists_nat_pow_eq
    have hpos := σ.minimalPeriod_pos x
    refine ⟨k % minimalPeriod σ x, Finset.mem_range.mpr (Nat.mod_lt k hpos), ?_⟩
    rw [coe_pow, coe_pow, iterate_mod_minimalPeriod_eq]

omit [Finite α] in
/-- A product over complete periods repeats the distinct-cycle product with multiplicity
`k / minimalPeriod σ x`. Only the point `x` needs to be periodic with period `k`. -/
@[to_additive sum_range_pow_eq_nsmul_sum_cycle
  /-- A sum over complete periods repeats the distinct-cycle sum with multiplicity
  `k / minimalPeriod σ x`. Only the point `x` needs to be periodic with period `k`. -/]
theorem prod_range_pow_eq_pow_prod_cycle [Fintype α] [DecidableRel σ.SameCycle]
    {M : Type*} [CommMonoid M] (f : α → M) {k : ℕ} (x : α) (hk : IsPeriodicPt σ k x) :
    ∏ r ∈ Finset.range k, f ((σ ^ r) x) =
      (∏ y with σ.SameCycle x y, f y) ^ (k / minimalPeriod σ x) := by
  have hperiod : IsFixedPt (σ ^ minimalPeriod σ x) x := by
    simpa only [coe_pow] using (isPeriodicPt_minimalPeriod σ x).isFixedPt
  have hstep (j l : ℕ) :
      (σ ^ (minimalPeriod σ x * j + l)) x = (σ ^ l) x := by
    calc
      (σ ^ (minimalPeriod σ x * j + l)) x =
          (σ ^ l) (((σ ^ minimalPeriod σ x) ^ j) x) := by
        rw [Nat.add_comm, pow_add, pow_mul, Perm.mul_apply]
      _ = (σ ^ l) x := congrArg (σ ^ l) (hperiod.perm_pow j)
  conv_lhs => rw [← Nat.mul_div_cancel' hk.minimalPeriod_dvd]
  rw [Finset.prod_range_mul_eq_prod_prod]
  simp only [hstep, Finset.prod_const, Finset.card_range, prod_range_minimalPeriod]

/-- A product over the positions `Fin (minimalPeriod σ x - 1 + 1)` of the cycle of `x` is the
product over the natural numbers below the length of that cycle. -/
@[to_additive /-- A sum over the positions `Fin (minimalPeriod σ x - 1 + 1)` of the cycle of `x`
is the sum over the natural numbers below the length of that cycle. -/]
theorem prod_fin_eq_prod_range_minimalPeriod {M : Type*} [CommMonoid M] (x : α) (f : ℕ → M) :
    ∏ i : Fin (minimalPeriod σ x - 1 + 1), f i = ∏ k ∈ Finset.range (minimalPeriod σ x), f k := by
  rw [Fin.prod_univ_eq_prod_range, minimalPeriod_sub_one_add_one]

/-- A product along an enumerated cycle is the product over the iterates of its representative
below the length of the cycle. -/
@[to_additive /-- A sum along an enumerated cycle is the sum over the iterates of its
representative below the length of the cycle. -/]
theorem prod_sigmaCycleEquiv_eq_prod_range {M : Type*} [CommMonoid M] (f : α → M) (j : J) :
    ∏ i, f (σ.sigmaCycleEquiv rep hrep ⟨j, i⟩) =
      ∏ k ∈ Finset.range (minimalPeriod σ (rep j)), f ((σ ^ k) (rep j)) := by
  simpa only [sigmaCycleEquiv_apply] using
    σ.prod_fin_eq_prod_range_minimalPeriod (rep j) fun k ↦ f ((σ ^ k) (rep j))

/-- The prefix products along an enumerated cycle are the products over the first `i` iterates of
its representative. -/
theorem partialProd_init_sigmaCycleEquiv {M : Type*} [CommMonoid M] (f : α → M) (j : J)
    (i : Fin (minimalPeriod σ (rep j) - 1 + 1)) :
    Fin.partialProd (Fin.init fun l ↦ f (σ.sigmaCycleEquiv rep hrep ⟨j, l⟩)) i =
      ∏ k ∈ Finset.range i, f ((σ ^ k) (rep j)) := by
  induction i using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [Fin.partialProd_succ, ih, Fin.val_succ, Finset.prod_range_succ]
    simp [Fin.init]

omit [Finite α] in
/-- **Products over the cycles of a permutation.** For a permutation `σ` of a finite type, a
product over the type is the product over the cycles `q` of `σ` of the products of the values at
`(σ ^ i) q.out` for `i` below the length of the cycle of the representative `q.out`. -/
@[to_additive /-- **Sums over the cycles of a permutation.** For a permutation `σ` of a finite
type, a sum over the type is the sum over the cycles `q` of `σ` of the sums of the values at
`(σ ^ i) q.out` for `i` below the length of the cycle of the representative `q.out`. -/]
theorem prod_quotient_sameCycle_prod_range [Fintype α] [Fintype (Quotient (SameCycle.setoid σ))]
    {M : Type*} [CommMonoid M] (f : α → M) :
    ∏ q : Quotient (SameCycle.setoid σ), ∏ i ∈ Finset.range (minimalPeriod σ q.out),
      f ((σ ^ i) q.out) = ∏ x, f x := by
  rw [← (σ.sigmaCycleEquiv Quotient.out σ.existsUnique_sameCycle_out).prod_comp,
    Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun q _ ↦
    (σ.prod_sigmaCycleEquiv_eq_prod_range Quotient.out σ.existsUnique_sameCycle_out f q).symm

section OrbitElem

variable {ι : Type*} [Finite ι] (σ : Perm ι)

/-- The enumeration `⟨ω, t⟩ ↦ (σ ^ t) ω.out` of `ι` along the `⟨σ⟩`-orbits, obtained from
`Equiv.Perm.sigmaCycleEquiv` with the representatives `Quotient.out`. -/
noncomputable def orbitElemEquiv :
    (Σ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι,
      Fin (Function.minimalPeriod (σ • ·) ω.out)) ≃ ι :=
  (Equiv.sigmaCongrRight fun ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι ↦
      finCongr (σ.minimalPeriod_sub_one_add_one ω.out).symm).trans
    (σ.sigmaCycleEquiv Quotient.out σ.existsUnique_sameCycle_orbitRel_out)

/-- The enumeration along the `⟨σ⟩`-orbits sends `⟨ω, t⟩` to `(σ ^ t) ω.out`. -/
theorem orbitElemEquiv_apply (ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι)
    (t : Fin (Function.minimalPeriod (σ • ·) ω.out)) :
    σ.orbitElemEquiv ⟨ω, t⟩ = (σ ^ (t : ℕ)) ω.out :=
  σ.sigmaCycleEquiv_apply Quotient.out σ.existsUnique_sameCycle_orbitRel_out ω _

/-- `σ` acts as the cyclic shift `finRotate` on every fibre of the enumeration along the
`⟨σ⟩`-orbits. -/
theorem orbitElemEquiv_succ (ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι)
    (t : Fin (Function.minimalPeriod (σ • ·) ω.out)) :
    σ (σ.orbitElemEquiv ⟨ω, t⟩) =
      σ.orbitElemEquiv ⟨ω, finRotate (Function.minimalPeriod (σ • ·) ω.out) t⟩ :=
  (σ.sigmaCycleEquiv_finRotate _ _ ω _).symm.trans
    (congrArg (fun i ↦ σ.sigmaCycleEquiv _ σ.existsUnique_sameCycle_orbitRel_out ⟨ω, i⟩)
      (Fin.finCongr_finRotate t (σ.minimalPeriod_sub_one_add_one ω.out).symm).symm)

end OrbitElem

end Equiv.Perm
