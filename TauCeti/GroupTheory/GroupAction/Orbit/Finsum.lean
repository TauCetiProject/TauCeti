/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.Data.Finset.Image
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Finite sums over orbits

Translation by an element `g` of a group `G` acting on `α` permutes each `G`-orbit, so a finite
sum over an orbit is unchanged when its summand is precomposed with `x ↦ g • x`.

For a finite group, the map `g ↦ g • x` covers the orbit of `x` with fibres of size `|Stab(x)|`.
Hence `∑_{g ∈ G} f (g • x)` is `|Stab(x)|` times the sum of `f` over the orbit of `x`. For any group,
representatives of the left cosets of `Stab(x)` cover each point of the orbit exactly once, so a sum
over the orbit can be taken over them.

The orbits of distinct points of the orbit quotient are disjoint, so a finite sum over a union of
finitely many distinct finite orbits is the sum of the sums over the orbits. For an action on a
finite type, the orbit sizes sum to the size of the type, so orbits whose sizes reach it are all
of them.

## Main results

* `TauCeti.MulAction.finsum_mem_orbit_smul`: `∑ᶠ x ∈ orbit G a, f (g • x) = ∑ᶠ x ∈ orbit G a, f x`.
* `TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul`: `∑_g f (g • x)` is `|Stab(x)|` times
  the sum of `f` over the orbit of `x`.
* `MulAction.bijective_smul_of_bijective_mk`: if the `t i` represent the left cosets of `Stab(x)`,
  then `i ↦ t i • x` is a bijection onto the orbit of `x`.
* `MulAction.orbitRel.Quotient.pairwiseDisjoint_orbit`: distinct points of the orbit quotient have
  disjoint orbits.
* `MulAction.finsum_mem_biUnion_orbit`: the sum over a union of distinct finite orbits is the sum
  of the sums over the orbits.
* `MulAction.sum_natCard_orbit`: in an action on a finite type the orbit sizes sum to the size of
  the type, so orbits whose sizes reach it are all of them
  (`MulAction.eq_univ_of_sum_natCard_orbit_eq`).
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

/-- **Translation permutes an orbit.** For `g ∈ G`, precomposing the summand with `x ↦ g • x`
does not change its finite sum over the `G`-orbit of `a`. -/
theorem finsum_mem_orbit_smul {G α M : Type*} [Group G] [MulAction G α] [AddCommMonoid M]
    (g : G) (a : α) (f : α → M) :
    ∑ᶠ x ∈ orbit G a, f (g • x) = ∑ᶠ x ∈ orbit G a, f x := by
  have h := (MulAction.injective g).injOn.bijOn_image (s := orbit G a)
  rw [Set.image_smul, smul_orbit] at h
  exact finsum_mem_eq_of_bijOn _ h fun _ _ ↦ rfl

/-- The sum of `f (g • x)` over a finite group is the order of the stabiliser of `x` times the
sum of `f` over the orbit of `x`. -/
theorem sum_smul_eq_natCard_stabilizer_nsmul {G α M : Type*} [Group G] [Fintype G]
    [MulAction G α] [AddCommMonoid M] (f : α → M) (x : α) :
    ∑ g : G, f (g • x) = Nat.card (stabilizer G x) • ∑ᶠ y ∈ orbit G x, f y := by
  classical
  have horbit : orbit G x = ↑(Finset.univ.image fun g : G ↦ g • x) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  rw [horbit, finsum_mem_coe_finset, Finset.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
  -- The elements carrying `x` to `a • x` are counted by the orbit-subset count for `{a • x}`.
  have h := TauCeti.natCard_smul_mem_eq_natCard_mul_natCard_stabilizer (G := G) x
    (S := {a • x}) (Set.singleton_subset_iff.mpr (mem_orbit x a))
  rw [Nat.card_eq_fintype_card (α := {g : G // g • x ∈ _}), Fintype.card_subtype] at h
  simp only [Set.mem_singleton_iff, Nat.card_unique, one_mul] at h
  rw [h]

end TauCeti.MulAction

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Coset representatives of the stabilizer parametrize the orbit.** If the `t i` represent the
left cosets of the stabilizer of `x`, then `i ↦ t i • x` is a bijection onto the orbit of `x`. The
orbit is described by a predicate `P`, so that the lemma applies to a set of points that is known to
be an orbit. -/
theorem bijective_smul_of_bijective_mk {x : X} {P : X → Prop} (hP : ∀ y, P y ↔ y ∈ orbit G x)
    {ι : Type*} {t : ι → G} (ht : Function.Bijective fun i ↦ (t i : G ⧸ stabilizer G x)) :
    Function.Bijective fun i ↦ (⟨t i • x, (hP _).2 (mem_orbit x (t i))⟩ : {y // P y}) := by
  have h (g g' : G) : (g : G ⧸ stabilizer G x) = g' ↔ g • x = g' • x :=
    QuotientGroup.eq.trans (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer x g g').symm
  refine ⟨fun i j hij ↦ ht.1 ((h _ _).2 (congrArg Subtype.val hij)), fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := mem_orbit_iff.1 ((hP y).1 hy)
  exact (ht.2 g).imp fun i hi ↦ Subtype.ext ((h _ _).1 hi)

/-- **Distinct orbits are disjoint**: the orbits of distinct points of the orbit quotient are
pairwise disjoint. -/
theorem orbitRel.Quotient.pairwiseDisjoint_orbit (s : Set (orbitRel.Quotient G X)) :
    s.PairwiseDisjoint orbitRel.Quotient.orbit :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((orbitRel.Quotient.mem_orbit.mp h₁).symm.trans (orbitRel.Quotient.mem_orbit.mp h₂))

/-- **Sums over unions of orbits**: a finite sum over the union of finitely many distinct finite
orbits is the sum of the sums over the orbits. -/
theorem finsum_mem_biUnion_orbit {M : Type*} [AddCommMonoid M]
    (S : Finset (orbitRel.Quotient G X)) (f : X → M) (hS : ∀ ω ∈ S, ω.orbit.Finite) :
    ∑ᶠ x ∈ ⋃ ω ∈ S, ω.orbit, f x = ∑ ω ∈ S, ∑ᶠ x ∈ ω.orbit, f x := by
  rw [← Finset.set_biUnion_coe, finsum_mem_biUnion
    (orbitRel.Quotient.pairwiseDisjoint_orbit (S : Set (orbitRel.Quotient G X))) S.finite_toSet hS,
    finsum_mem_coe_finset]

/-- **The orbit sizes sum to the size of the type**: the orbits of an action on a finite type
partition it. -/
theorem sum_natCard_orbit [Finite X] [Fintype (orbitRel.Quotient G X)] :
    ∑ ω : orbitRel.Quotient G X, Nat.card ω.orbit = Nat.card X := by
  rw [Nat.card_congr (selfEquivSigmaOrbits' G X), Nat.card_sigma]

/-- **Orbits whose sizes fill the type are all of them**: in an action on a finite type, a set of
orbits whose sizes sum to the size of the type contains every orbit, since orbits are nonempty. -/
theorem eq_univ_of_sum_natCard_orbit_eq [Finite X] [Fintype (orbitRel.Quotient G X)]
    {S : Finset (orbitRel.Quotient G X)} (h : ∑ ω ∈ S, Nat.card ω.orbit = Nat.card X) :
    S = Finset.univ := by
  refine Finset.eq_univ_of_forall fun ω ↦ by_contra fun hω ↦ ?_
  exact (Finset.sum_lt_sum_of_subset (Finset.subset_univ S) (Finset.mem_univ ω) hω
    (Nat.pos_of_ne_zero ω.card_orbit_ne_zero) fun _ _ _ ↦ Nat.zero_le _).ne
    (h.trans sum_natCard_orbit.symm)

/-- Representatives of distinct orbits cover all orbits exactly when their orbit sizes
sum to the cardinality of the ambient type. -/
theorem bijective_mk_iff_sum_natCard_orbit_eq [Finite X] {ι : Type*} [Fintype ι] (f : ι → X)
    (hf : Function.Injective (fun i ↦ (⟦f i⟧ : orbitRel.Quotient G X))) :
    Function.Bijective (fun i ↦ (⟦f i⟧ : orbitRel.Quotient G X)) ↔
      ∑ i, Nat.card (orbit G (f i)) = Nat.card X := by
  classical
  let : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  let q : ι → orbitRel.Quotient G X := fun i ↦ ⟦f i⟧
  have hsum : ∑ ω ∈ Finset.univ.image q, Nat.card ω.orbit =
      ∑ i, Nat.card (orbit G (f i)) := by
    rw [Finset.sum_image hf.injOn]
    simp only [orbitRel.Quotient.orbit_mk]
  rw [← hsum]
  constructor
  · intro h
    rw [Finset.image_univ_of_surjective (show Function.Surjective q from h.2)]
    exact sum_natCard_orbit
  · intro h
    exact ⟨hf, Finset.image_univ_eq_univ_iff.mp (eq_univ_of_sum_natCard_orbit_eq h)⟩

end MulAction
