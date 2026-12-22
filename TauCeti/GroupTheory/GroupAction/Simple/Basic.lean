/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.GroupAction.Primitive.Basic
public import TauCeti.GroupTheory.GroupAction.Transitive
public import TauCeti.GroupTheory.Subgroup.Simple

/-!
# Simplicity from primitive actions

Suppose a nontrivial group acts faithfully and quasi-primitively on a set whose cardinality is
divisible by a prime power `p ^ k`, with `p ^ (k + 1)` not dividing the group order. If elements
of `p`-power order normally generate the group, then the group is simple. The criteria for a single
normal generator, the case `k = 1`, where the prime `p` divides the degree and `p²` does not divide
the group order, and a faithful transitive action of prime degree are special cases.

A nontrivial normal subgroup must act transitively, so its order is divisible by `p ^ k`. The
group-theoretic criterion
`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard_of_forall_pow_eq_one`
then applies: the index of such a subgroup is coprime to `p`, forcing the chosen elements into it,
and normal generation forces the subgroup to be the whole group.

## Main results

* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_pow_dvd_card_of_forall_pow_eq_one`: the
  criterion for a prime power dividing the degree and a normally generating set.
* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_pow_dvd_card`: the case of a single
  normal generator.
* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card_of_forall_pow_eq_one`: the case
  `k = 1`.
* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card`: the case `k = 1` with a single
  normal generator.
* `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_card`: the case of prime degree.
-/

public section

namespace TauCeti

open _root_.MulAction TauCeti.MulAction

/-- In a faithful quasi-primitive action, a prime power `p ^ k` dividing the degree, with
`p ^ (k + 1)` not dividing the group order, forces simplicity when a set of elements of `p`-power
order normally generates. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_prime_pow_dvd_card_of_forall_pow_eq_one
    {G X : Type*} [Group G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsQuasiPreprimitive G X]
    {p k n : ℕ} (hp : p.Prime) {s : Set G} (hgen : Subgroup.normalClosure s = ⊤)
    (hdegree : p ^ k ∣ Nat.card X) (hcard : ¬ p ^ (k + 1) ∣ Nat.card G)
    (hs : ∀ x ∈ s, x ^ p ^ n = 1) : IsSimpleGroup G := by
  -- A nontrivial normal subgroup acts transitively, so its order is divisible by `p ^ k`.
  refine
    isSimpleGroup_of_normalClosure_eq_top_of_forall_prime_pow_dvd_natCard_of_forall_pow_eq_one hp
      hcard hgen (fun N _ hN ↦ ?_) hs
  have : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN
  have : Nontrivial X := nontrivial_of_fixedPoints_ne_univ (fixedPoints_ne_univ_of_ne_bot hN)
  exact hdegree.trans (natCard_dvd_natCard_of_isPretransitive N)

/-- In a faithful quasi-primitive action, a prime power `p ^ k` dividing the degree, with
`p ^ (k + 1)` not dividing the group order, forces simplicity when an element of `p`-power order
normally generates. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_prime_pow_dvd_card
    {G X : Type*} [Group G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsQuasiPreprimitive G X]
    {p k n : ℕ} (hp : p.Prime) (hdegree : p ^ k ∣ Nat.card X)
    (hcard : ¬ p ^ (k + 1) ∣ Nat.card G) (a : G) (ha : a ^ p ^ n = 1)
    (hgen : Subgroup.normalClosure ({a} : Set G) = ⊤) : IsSimpleGroup G :=
  isSimpleGroup_of_normalClosure_eq_top_of_prime_pow_dvd_card_of_forall_pow_eq_one (X := X) hp
    hgen hdegree hcard (Set.forall_mem_singleton.mpr ha)

/-- In a faithful quasi-primitive action, a prime divisor `p` of the degree that occurs only once
in the group order forces simplicity when a set of elements whose `p`-th power is `1` normally
generates. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card_of_forall_pow_eq_one
    {G X : Type*} [Group G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsQuasiPreprimitive G X]
    {p : ℕ} (hp : p.Prime) {s : Set G} (hgen : Subgroup.normalClosure s = ⊤)
    (hdegree : p ∣ Nat.card X) (hcard : ¬ p ^ 2 ∣ Nat.card G)
    (hs : ∀ x ∈ s, x ^ p = 1) : IsSimpleGroup G :=
  isSimpleGroup_of_normalClosure_eq_top_of_prime_pow_dvd_card_of_forall_pow_eq_one (X := X)
    (k := 1) (n := 1) hp hgen ((pow_one p).symm ▸ hdegree) hcard
    (fun x hx ↦ (pow_one p).symm ▸ hs x hx)

/-- In a faithful quasi-primitive action, a prime divisor of the degree that occurs only once in
the group order forces simplicity when an element of that prime order normally generates. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card
    {G X : Type*} [Group G] [Nontrivial G]
    [MulAction G X] [FaithfulSMul G X] [IsQuasiPreprimitive G X]
    {p : ℕ} (hp : p.Prime) (hdegree : p ∣ Nat.card X) (hcard : ¬ p ^ 2 ∣ Nat.card G)
    (a : G) (ha : a ^ p = 1)
    (hgen : Subgroup.normalClosure ({a} : Set G) = ⊤) : IsSimpleGroup G :=
  isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card_of_forall_pow_eq_one hp hgen hdegree
    hcard (Set.forall_mem_singleton.mpr ha)

/-- If `G` acts faithfully and transitively on a set of prime size `p` with `p ^ 2` not dividing
`|G|`, and an element `a` with `a ^ p = 1` normally generates `G`, then `G` is simple. -/
theorem isSimpleGroup_of_normalClosure_eq_top_of_prime_card
    {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X]
    (hp : (Nat.card X).Prime) (hcard : ¬ Nat.card X ^ 2 ∣ Nat.card G)
    (a : G) (ha : a ^ Nat.card X = 1)
    (hgen : Subgroup.normalClosure ({a} : Set G) = ⊤) : IsSimpleGroup G := by
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card hp
  -- The group maps onto the prime-degree set, which has more than one point.
  have : Finite X := Nat.finite_of_card_ne_zero hp.ne_zero
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  have : Nontrivial G := (surjective_smul G (Classical.arbitrary X)).nontrivial
  exact isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card hp (dvd_refl _) hcard a ha hgen

end TauCeti
