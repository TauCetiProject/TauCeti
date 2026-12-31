/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.LinearAlgebra.AffineSpace.Transverse

/-!
# Incidences and degrees of freedom

An incidence between a finite set `P` of points and a finite family `Γ` is a pair of a point of
`P` and a member of `Γ` that contains it. This file defines the number `Finset.incidences P Γ` of
incidences and the condition `Finset.HasDegreesOfFreedom Γ k s` of Pach and Sharir: two distinct
members of `Γ` share at most `s` points, and at most `s` members of `Γ` contain `k` given distinct
points. Each half of the condition gives a bound for the number of incidences, by double counting.
These two elementary bounds are the starting point of the incidence theorems for lines and curves:
they are applied where the points or the members are few. Lines are the first example of a family
with two degrees of freedom.

## Main definitions

* `Finset.incidences`: the number of incidences between a finite set of points and a finite
  family.
* `Finset.HasDegreesOfFreedom`: a finite family has `k` degrees of freedom with multiplicity `s`.
* `Finset.richPoints`: the points lying on at least `k` members of a finite family.

## Main results

* `Finset.incidences_le_card_add_mul_sq`: if two distinct members of `Γ` share at most `s`
  points of `P`, then `incidences P Γ ≤ #P + s * #Γ ^ 2`.
* `Finset.incidences_le_mul_card_add_mul_pow`: if `k ≥ 1` and at most `s` members of `Γ` contain
  `k` given distinct points of `P`, then `incidences P Γ ≤ (k - 1) * #Γ + s * #P ^ k`.
* `Finset.incidences_le_mul_card_add_mul_pow_mul_card`: under the same condition, for every `k`
  and `#P ≤ M`, `incidences P Γ ≤ (k - 1) * #Γ + s * M ^ (k - 1) * #P`.
* `Finset.incidences_le_mul_card_add_mul_pow_mul_card_of_cells`: under the same condition, if the
  points are divided into cells with at most `M` points of `P` in each, and each member meets `P` in
  at most `B` cells, then `incidences P Γ ≤ (k - 1) * (B * #Γ) + s * M ^ (k - 1) * #P`.
* `Finset.HasDegreesOfFreedom.incidences_le_card_add_mul_sq`,
  `Finset.HasDegreesOfFreedom.incidences_le_mul_card_add_mul_pow`,
  `Finset.HasDegreesOfFreedom.incidences_le_mul_card_add_mul_pow_mul_card` and
  `Finset.HasDegreesOfFreedom.incidences_le_mul_card_add_mul_pow_mul_card_of_cells`: the same bounds
  for a family with `k` degrees of freedom and multiplicity `s`.
* `Finset.hasDegreesOfFreedom_iff_of_lt`: for `1 ≤ s < k`, a family has `k` degrees of freedom
  with multiplicity `s` if and only if two distinct members share at most `s` points.
* `Finset.hasDegreesOfFreedom_two_one_iff`: a family has two degrees of freedom with multiplicity
  one if and only if two distinct members share at most one point.
* `Finset.hasDegreesOfFreedom_two_one_of_finrank_direction_eq_one`: a finite family of lines of
  an affine space over a division ring has two degrees of freedom with multiplicity one.
* `Finset.finite_richPoints`: if two distinct members of a family share only finitely many points,
  then only finitely many points lie on two or more members.
* `Finset.mul_card_le_incidences_of_subset_richPoints`: if every point of `P` lies on at least `r`
  members of `Γ`, then `r * #P ≤ incidences P Γ`.
* `Finset.sub_one_mul_card_le_of_subset_richPoints` and
  `Finset.HasDegreesOfFreedom.sub_one_mul_card_le_of_subset_richPoints`: if, moreover, two distinct
  members of `Γ` share at most `s` points of `P`, then `(r - 1) * #P ≤ s * #Γ ^ 2`.

## Implementation notes

The members of a family are the elements of any type `β` with a membership relation
`Membership α β`: sets, affine subspaces, spheres. The number of incidences is the number of
edges between `P` and `Γ` of the membership relation, in the sense of `Rel.interedges`
(`Finset.incidences_eq_card_interedges`).

The two conditions of `Finset.HasDegreesOfFreedom` are stated with `Set.encard`, so that they
contain the finiteness of the sets they bound, and they count the points of the whole type `α`,
not those of a given finite set. Each elementary bound assumes only the condition it uses, and
only for the points of `P`.

## The sources

The condition is that of Pach and Sharir, as Kaplan, Matoušek and Sharir state it in their
Theorem 1.2, with one constant `s` in the place of their two. The two elementary bounds are
their Lemma 4.2, stated there for curves in the plane and without explicit constants. They follow
from the two counting conditions alone, so they are stated here, with explicit constants, for the
members of any type with a membership relation.

Both bounds are deduced here from one double counting for a relation,
`Finset.sum_card_filter_le_mul_card_add_mul_choose`: an element related to `d` elements is related
to all elements of `d.choose (k + 1)` sets of `k + 1` elements, and `d ≤ k + d.choose (k + 1)`.
The second bound applies it to the membership relation, and the first bound applies it, with
`k = 1`, to the same relation with points and members exchanged. This gives the binomial
coefficients `(#P).choose k` and `(#Γ).choose 2`, which are then bounded by the powers `#P ^ k`
and `#Γ ^ 2` of the source.

## References

* H. Kaplan, J. Matoušek and M. Sharir, *Simple proofs of classical theorems in discrete geometry
  via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517; in the numbering of arXiv:1102.5391v1, Theorem 1.2 for the condition, which the
  authors attribute to Pach and Sharir, and Lemma 4.2 for the two elementary bounds.
-/

public section

namespace Finset

section Incidences

variable {α β : Type*} [Membership α β]

open scoped Classical in
/-- The number of incidences between a finite set `P` of points and a finite family `Γ`: the
number of pairs `(p, γ)` with `p ∈ P`, `γ ∈ Γ` and `p ∈ γ`. The members of the family are of any
type with a membership relation: sets, affine subspaces, spheres. -/
noncomputable def incidences (P : Finset α) (Γ : Finset β) : ℕ :=
  #(Rel.interedges (fun (p : α) (γ : β) => p ∈ γ) P Γ)

/-- The number of incidences is the number of pairs in `P ×ˢ Γ` whose point lies on its member,
for any decidability of the membership relation. -/
theorem incidences_def (P : Finset α) (Γ : Finset β)
    [DecidablePred fun x : α × β => x.1 ∈ x.2] :
    incidences P Γ = #{x ∈ P ×ˢ Γ | x.1 ∈ x.2} := by
  rw [incidences, Rel.interedges, filter_congr_decidable]

/-- The number of incidences is the number of edges between `P` and `Γ` of the membership
relation, for any decidability of that relation. -/
theorem incidences_eq_card_interedges (P : Finset α) (Γ : Finset β)
    [∀ p : α, DecidablePred fun γ : β => p ∈ γ] :
    incidences P Γ = #(Rel.interedges (fun (p : α) (γ : β) => p ∈ γ) P Γ) := by
  rw [incidences_def, Rel.interedges]

/-- The number of incidences is the sum over the points of the number of members through a
point. -/
theorem incidences_eq_sum_points (P : Finset α) (Γ : Finset β)
    [∀ p : α, DecidablePred fun γ : β => p ∈ γ] :
    incidences P Γ = ∑ p ∈ P, #{γ ∈ Γ | p ∈ γ} := by
  rw [incidences_eq_card_interedges, Rel.card_interedges_eq_sum]

/-- The number of incidences is the sum over the members of the number of points on a member. -/
theorem incidences_eq_sum_members (P : Finset α) (Γ : Finset β)
    [∀ γ : β, DecidablePred fun p : α => p ∈ γ] :
    incidences P Γ = ∑ γ ∈ Γ, #{p ∈ P | p ∈ γ} := by
  rw [incidences_def, card_filter, sum_product_right]
  exact sum_congr rfl fun γ _ => (card_filter _ _).symm

/-- The empty set of points has no incidences. -/
@[simp]
theorem incidences_empty_left (Γ : Finset β) : incidences (∅ : Finset α) Γ = 0 := by
  classical rw [incidences_eq_sum_points, sum_empty]

/-- The empty family has no incidences. -/
@[simp]
theorem incidences_empty_right (P : Finset α) : incidences P (∅ : Finset β) = 0 := by
  classical rw [incidences_eq_sum_members, sum_empty]

/-- The trivial bound: there are at most `#P * #Γ` incidences. -/
theorem incidences_le_card_mul_card (P : Finset α) (Γ : Finset β) :
    incidences P Γ ≤ #P * #Γ := by
  classical
  rw [incidences_eq_card_interedges]
  exact Rel.card_interedges_le_mul _ P Γ

/-- The number of incidences grows with the set of points and with the family. -/
@[gcongr]
theorem incidences_mono {P P' : Finset α} {Γ Γ' : Finset β} (hP : P ⊆ P') (hΓ : Γ ⊆ Γ') :
    incidences P Γ ≤ incidences P' Γ' := by
  classical
  rw [incidences_eq_card_interedges, incidences_eq_card_interedges]
  exact card_le_card (Rel.interedges_mono hP hΓ)

/-- The number of incidences is additive over a disjoint union of sets of points. -/
theorem incidences_union_left [DecidableEq α] {P Q : Finset α} (h : Disjoint P Q)
    (Γ : Finset β) : incidences (P ∪ Q) Γ = incidences P Γ + incidences Q Γ := by
  classical
  rw [incidences_eq_sum_points, sum_union h, incidences_eq_sum_points,
    incidences_eq_sum_points]

/-- The number of incidences is additive over a disjoint union of families. -/
theorem incidences_union_right [DecidableEq β] (P : Finset α) {Γ Δ : Finset β}
    (h : Disjoint Γ Δ) : incidences P (Γ ∪ Δ) = incidences P Γ + incidences P Δ := by
  classical
  rw [incidences_eq_sum_members, sum_union h, incidences_eq_sum_members,
    incidences_eq_sum_members]

/-- Injective maps `f` of the points and `g` of the members that preserve and reflect membership
on `P × Γ`, that is `f p ∈ g γ ↔ p ∈ γ` for `p ∈ P` and `γ ∈ Γ`, preserve the number of
incidences. -/
theorem incidences_map {α' β' : Type*} [Membership α' β'] (f : α ↪ α') (g : β ↪ β')
    (P : Finset α) (Γ : Finset β) (h : ∀ p ∈ P, ∀ γ ∈ Γ, f p ∈ g γ ↔ p ∈ γ) :
    incidences (P.map f) (Γ.map g) = incidences P Γ := by
  classical
  rw [incidences_eq_sum_points, incidences_eq_sum_points, sum_map]
  refine sum_congr rfl fun p hp => ?_
  rw [filter_map, card_map]
  refine congrArg card (filter_congr fun γ hγ => ?_)
  rw [Function.comp_apply]
  exact h p hp γ hγ

/-- A finite family `Γ` has `k` degrees of freedom with multiplicity `s`: two distinct members
share at most `s` points, and at most `s` members contain `k` given distinct points. This is the
condition of Pach and Sharir, with one constant `s` in the place of two. -/
structure HasDegreesOfFreedom (Γ : Finset β) (k s : ℕ) : Prop where
  /-- Two distinct members share at most `s` points. -/
  encard_setOf_mem_and_mem_le : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → {p : α | p ∈ γ ∧ p ∈ γ'}.encard ≤ s
  /-- At most `s` members contain `k` given distinct points. -/
  encard_setOf_forall_mem_le :
    ∀ T : Finset α, #T = k → {γ : β | γ ∈ Γ ∧ ∀ p ∈ T, p ∈ γ}.encard ≤ s

/-- A subfamily of a family with `k` degrees of freedom has `k` degrees of freedom, with the same
multiplicity. -/
theorem HasDegreesOfFreedom.subset {Γ Γ' : Finset β} {k s : ℕ}
    (h : HasDegreesOfFreedom Γ k s) (hΓ : Γ' ⊆ Γ) : HasDegreesOfFreedom Γ' k s where
  encard_setOf_mem_and_mem_le γ hγ γ' hγ' := h.encard_setOf_mem_and_mem_le γ (hΓ hγ) γ' (hΓ hγ')
  encard_setOf_forall_mem_le T hT :=
    (h.encard_setOf_forall_mem_le T hT).trans' (Set.encard_le_encard fun _ hγ => ⟨hΓ hγ.1, hγ.2⟩)

/-- The multiplicity of a family with `k` degrees of freedom can be increased. -/
theorem HasDegreesOfFreedom.mono {Γ : Finset β} {k s s' : ℕ} (h : HasDegreesOfFreedom Γ k s)
    (hs : s ≤ s') : HasDegreesOfFreedom Γ k s' where
  encard_setOf_mem_and_mem_le γ hγ γ' hγ' hne :=
    (h.encard_setOf_mem_and_mem_le γ hγ γ' hγ' hne).trans (Nat.cast_le.2 hs)
  encard_setOf_forall_mem_le T hT := (h.encard_setOf_forall_mem_le T hT).trans (Nat.cast_le.2 hs)

/-- An injective map of the members that preserves the points on each member of a family with `k`
degrees of freedom gives a family with `k` degrees of freedom, with the same multiplicity. -/
theorem HasDegreesOfFreedom.map {β' : Type*} [Membership α β'] {Γ : Finset β} {k s : ℕ}
    (h : HasDegreesOfFreedom Γ k s) (g : β ↪ β') (hg : ∀ γ ∈ Γ, ∀ p : α, p ∈ g γ ↔ p ∈ γ) :
    HasDegreesOfFreedom (Γ.map g) k s where
  encard_setOf_mem_and_mem_le := by
    simp only [forall_mem_map]
    intro γ hγ γ' hγ' hne
    simpa only [hg γ hγ, hg γ' hγ'] using
      h.encard_setOf_mem_and_mem_le γ hγ γ' hγ' (ne_of_apply_ne g hne)
  encard_setOf_forall_mem_le T hT := by
    refine (Set.encard_le_encard ?_).trans
      ((Set.encard_image_le g _).trans (h.encard_setOf_forall_mem_le T hT))
    rintro _ ⟨hgγ, hTγ⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_map.1 hgγ
    exact ⟨γ, ⟨hγ, fun p hp => (hg γ hγ p).1 (hTγ p hp)⟩, rfl⟩

/-- For `1 ≤ s < k`, a finite family has `k` degrees of freedom with multiplicity `s` if and only
if two distinct members share at most `s` points: then at most one member contains `k` given
distinct points. -/
theorem hasDegreesOfFreedom_iff_of_lt {Γ : Finset β} {k s : ℕ} (hs : 1 ≤ s) (hsk : s < k) :
    HasDegreesOfFreedom Γ k s ↔
      ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → {p : α | p ∈ γ ∧ p ∈ γ'}.encard ≤ s := by
  refine ⟨fun h => h.encard_setOf_mem_and_mem_le, fun h => ⟨h, fun T hT => ?_⟩⟩
  -- Two distinct members through the points of `T` share them all, so `T` has at most `s`.
  refine (Set.encard_le_one_iff.2 fun γ γ' hγ hγ' => ?_).trans (Nat.one_le_cast.2 hs)
  by_contra hne
  have hTs : #T ≤ s := Nat.cast_le.1 ((h γ hγ.1 γ' hγ'.1 hne).trans'
    (card_le_encard fun p hp => ⟨hγ.2 p hp, hγ'.2 p hp⟩))
  omega

/-- A finite family has two degrees of freedom with multiplicity one if and only if two distinct
members share at most one point: then at most one member contains two given distinct points. -/
theorem hasDegreesOfFreedom_two_one_iff {Γ : Finset β} :
    HasDegreesOfFreedom Γ 2 1 ↔
      ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → {p : α | p ∈ γ ∧ p ∈ γ'}.Subsingleton := by
  simp only [hasDegreesOfFreedom_iff_of_lt le_rfl one_lt_two, Nat.cast_one,
    Set.encard_le_one_iff_subsingleton]

/-- The first elementary bound for incidences: if two distinct members of `Γ` share at most `s`
points of `P`, then `P` and `Γ` have at most `#P + s * #Γ ^ 2` incidences. -/
theorem incidences_le_card_add_mul_sq (P : Finset α) (Γ : Finset β) {s : ℕ}
    (h : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → {p : α | p ∈ P ∧ p ∈ γ ∧ p ∈ γ'}.encard ≤ s) :
    incidences P Γ ≤ #P + s * #Γ ^ 2 := by
  classical
  rw [incidences_eq_sum_points]
  -- Double counting with the pairs of members: a point is related to the members through it.
  refine (sum_card_filter_le_mul_card_add_mul_choose (k := 1) (c := s)
    (fun (γ : β) (p : α) => p ∈ γ) fun T hT => ?_).trans ?_
  · obtain ⟨hTΓ, hT2⟩ := mem_powersetCard.1 hT
    obtain ⟨γ, γ', hne, rfl⟩ := card_eq_two.1 hT2
    have hγ : γ ∈ ({γ, γ'} : Finset β) := mem_insert_self γ _
    have hγ' : γ' ∈ ({γ, γ'} : Finset β) := mem_insert_of_mem (mem_singleton_self γ')
    refine Nat.cast_le.1 ((card_le_encard fun p hp => ?_).trans
      (h γ (hTΓ hγ) γ' (hTΓ hγ') hne))
    obtain ⟨hpP, hpT⟩ := mem_filter.1 hp
    exact ⟨hpP, hpT γ hγ, hpT γ' hγ'⟩
  · rw [one_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.choose_le_pow _ _)) _

/-- The second elementary bound for incidences, for a set of at most `M` points: if at most `s`
members of `Γ` contain `k` given distinct points of `P` and `#P ≤ M`, then `P` and `Γ` have at
most `(k - 1) * #Γ + s * M ^ (k - 1) * #P` incidences. Here `k - 1` is the truncated subtraction
of natural numbers: for `k = 0` the family has at most `s` members and the bound is `s * #P`. The
second term is linear in `#P`, so the bound can be summed over the parts of a partition of a set
of points into parts of at most `M` points. -/
theorem incidences_le_mul_card_add_mul_pow_mul_card (P : Finset α) (Γ : Finset β) {k s M : ℕ}
    (h : ∀ T : Finset α, T ⊆ P → #T = k → {γ : β | γ ∈ Γ ∧ ∀ p ∈ T, p ∈ γ}.encard ≤ s)
    (hM : #P ≤ M) : incidences P Γ ≤ (k - 1) * #Γ + s * M ^ (k - 1) * #P := by
  classical
  have hcard (T : Finset α) (hTP : T ⊆ P) (hT : #T = k) : #{γ ∈ Γ | ∀ p ∈ T, p ∈ γ} ≤ s :=
    Nat.cast_le.1 ((card_le_encard fun γ hγ => mem_filter.1 hγ).trans (h T hTP hT))
  rcases k with _ | k
  · -- The empty set of points lies on every member, so there are at most `s` members.
    have hΓ : #Γ ≤ s := by simpa using hcard ∅ (empty_subset P) card_empty
    calc incidences P Γ ≤ #P * #Γ := incidences_le_card_mul_card P Γ
      _ ≤ #P * s := Nat.mul_le_mul_left _ hΓ
      _ = (0 - 1) * #Γ + s * M ^ (0 - 1) * #P := by simp [mul_comm]
  · -- Double counting with the sets of `k + 1` points: a member is related to its points.
    rw [incidences_eq_sum_members, Nat.add_sub_cancel, mul_assoc]
    refine (sum_card_filter_le_mul_card_add_mul_choose (fun (p : α) (γ : β) => p ∈ γ)
      fun T hT => hcard T (mem_powersetCard.1 hT).1 (mem_powersetCard.1 hT).2).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left s ?_) _)
    calc (#P).choose (k + 1) ≤ #P ^ (k + 1) := Nat.choose_le_pow _ _
      _ = #P ^ k * #P := pow_succ _ _
      _ ≤ M ^ k * #P := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM k)

/-- The second elementary bound for incidences: if `k ≥ 1` and at most `s` members of `Γ`
contain `k` given distinct points of `P`, then `P` and `Γ` have at most
`(k - 1) * #Γ + s * #P ^ k` incidences. -/
theorem incidences_le_mul_card_add_mul_pow (P : Finset α) (Γ : Finset β) {k s : ℕ} (hk : 1 ≤ k)
    (h : ∀ T : Finset α, T ⊆ P → #T = k → {γ : β | γ ∈ Γ ∧ ∀ p ∈ T, p ∈ γ}.encard ≤ s) :
    incidences P Γ ≤ (k - 1) * #Γ + s * #P ^ k :=
  (incidences_le_mul_card_add_mul_pow_mul_card P Γ h le_rfl).trans_eq <| by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

/-- The second elementary bound for incidences, summed over the cells of a partition of the points.
Let `c` assign a cell to each point, so that each cell contains at most `M` points of `P` and each
member of `Γ` meets `P` in at most `B` cells. If at most `s` members of `Γ` contain `k` given
distinct points of `P`, then `P` and `Γ` have at most
`(k - 1) * (B * #Γ) + s * M ^ (k - 1) * #P` incidences. -/
theorem incidences_le_mul_card_add_mul_pow_mul_card_of_cells {κ : Type*} [DecidableEq κ]
    [∀ γ : β, DecidablePred fun p : α => p ∈ γ] (P : Finset α) (Γ : Finset β) (c : α → κ)
    {k s M B : ℕ}
    (h : ∀ T : Finset α, T ⊆ P → #T = k → {γ : β | γ ∈ Γ ∧ ∀ p ∈ T, p ∈ γ}.encard ≤ s)
    (hM : ∀ i, #{p ∈ P | c p = i} ≤ M) (hB : ∀ γ ∈ Γ, #({p ∈ P | p ∈ γ}.image c) ≤ B) :
    incidences P Γ ≤ (k - 1) * (B * #Γ) + s * M ^ (k - 1) * #P := by
  classical
  -- The members that meet the points of `P` in the cell `i`.
  let Δ (i : κ) : Finset β := {γ ∈ Γ | i ∈ {p ∈ P | p ∈ γ}.image c}
  have hcell (i : κ) : incidences {p ∈ P | c p = i} Γ ≤
      (k - 1) * #(Δ i) + s * M ^ (k - 1) * #{p ∈ P | c p = i} := by
    have hΔ : incidences {p ∈ P | c p = i} Γ = incidences {p ∈ P | c p = i} (Δ i) := by
      rw [incidences_eq_sum_points, incidences_eq_sum_points]
      refine sum_congr rfl fun p hp => congrArg card ?_
      ext γ
      simp only [mem_filter, mem_image, Δ] at hp ⊢
      exact ⟨fun hγ => ⟨⟨hγ.1, p, ⟨hp.1, hγ.2⟩, hp.2⟩, hγ.2⟩, fun hγ => ⟨hγ.1.1, hγ.2⟩⟩
    rw [hΔ]
    refine incidences_le_mul_card_add_mul_pow_mul_card _ _ (fun T hT hTk => ?_) (hM i)
    refine (Set.encard_le_encard ?_).trans (h T (hT.trans (filter_subset _ _)) hTk)
    exact fun γ hγ => ⟨(mem_filter.1 hγ.1).1, hγ.2⟩
  have hP (p) (hp : p ∈ P) : c p ∈ P.image c := mem_image_of_mem c hp
  have hsum : ∑ i ∈ P.image c, #(Δ i) ≤ B * #Γ := by
    calc ∑ i ∈ P.image c, #(Δ i)
        = ∑ γ ∈ Γ, #{i ∈ P.image c | i ∈ {p ∈ P | p ∈ γ}.image c} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun i γ => i ∈ {p ∈ P | p ∈ γ}.image c
      _ ≤ #Γ • B := sum_le_card_nsmul _ _ _ fun γ hγ =>
          (card_le_card fun i hi => (mem_filter.1 hi).2).trans (hB γ hγ)
      _ = B * #Γ := by rw [smul_eq_mul, mul_comm]
  calc incidences P Γ = ∑ i ∈ P.image c, incidences {p ∈ P | c p = i} Γ := by
        simp_rw [incidences_eq_sum_points]
        exact (sum_fiberwise_of_maps_to hP _).symm
    _ ≤ ∑ i ∈ P.image c, ((k - 1) * #(Δ i) + s * M ^ (k - 1) * #{p ∈ P | c p = i}) :=
        sum_le_sum fun i _ => hcell i
    _ = (k - 1) * ∑ i ∈ P.image c, #(Δ i) + s * M ^ (k - 1) * #P := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← card_eq_sum_card_fiberwise hP]
    _ ≤ (k - 1) * (B * #Γ) + s * M ^ (k - 1) * #P := by gcongr

/-- The first elementary bound for incidences, for a family with `k` degrees of freedom and
multiplicity `s`. -/
theorem HasDegreesOfFreedom.incidences_le_card_add_mul_sq {Γ : Finset β} {k s : ℕ}
    (h : HasDegreesOfFreedom Γ k s) (P : Finset α) : incidences P Γ ≤ #P + s * #Γ ^ 2 :=
  Finset.incidences_le_card_add_mul_sq P Γ fun γ hγ γ' hγ' hne =>
    (h.encard_setOf_mem_and_mem_le γ hγ γ' hγ' hne).trans' (Set.encard_le_encard fun _ hp => hp.2)

/-- The second elementary bound for incidences, for a family with `k` degrees of freedom and
multiplicity `s` and a set of at most `M` points. -/
theorem HasDegreesOfFreedom.incidences_le_mul_card_add_mul_pow_mul_card {Γ : Finset β} {k s M : ℕ}
    (h : HasDegreesOfFreedom Γ k s) {P : Finset α} (hM : #P ≤ M) :
    incidences P Γ ≤ (k - 1) * #Γ + s * M ^ (k - 1) * #P :=
  Finset.incidences_le_mul_card_add_mul_pow_mul_card P Γ
    (fun T _ hT => h.encard_setOf_forall_mem_le T hT) hM

/-- The second elementary bound for incidences, for a family with `k ≥ 1` degrees of freedom and
multiplicity `s`. -/
theorem HasDegreesOfFreedom.incidences_le_mul_card_add_mul_pow {Γ : Finset β} {k s : ℕ}
    (h : HasDegreesOfFreedom Γ k s) (hk : 1 ≤ k) (P : Finset α) :
    incidences P Γ ≤ (k - 1) * #Γ + s * #P ^ k :=
  Finset.incidences_le_mul_card_add_mul_pow P Γ hk
    fun T _ hT => h.encard_setOf_forall_mem_le T hT

/-- The second elementary bound for incidences, summed over the cells of a partition of the points,
for a family with `k` degrees of freedom and multiplicity `s`. Here `c` assigns a cell to each
point, each cell contains at most `M` points of `P`, and each member of `Γ` meets `P` in at most `B`
cells. -/
theorem HasDegreesOfFreedom.incidences_le_mul_card_add_mul_pow_mul_card_of_cells {κ : Type*}
    [DecidableEq κ] [∀ γ : β, DecidablePred fun p : α => p ∈ γ] {Γ : Finset β} {k s M B : ℕ}
    (h : HasDegreesOfFreedom Γ k s) {P : Finset α} (c : α → κ)
    (hM : ∀ i, #{p ∈ P | c p = i} ≤ M) (hB : ∀ γ ∈ Γ, #({p ∈ P | p ∈ γ}.image c) ≤ B) :
    incidences P Γ ≤ (k - 1) * (B * #Γ) + s * M ^ (k - 1) * #P :=
  Finset.incidences_le_mul_card_add_mul_pow_mul_card_of_cells P Γ c
    (fun T _ hT => h.encard_setOf_forall_mem_le T hT) hM hB

/-- The points lying on at least `k` members of a finite family `Γ`. -/
def richPoints (Γ : Finset β) (k : ℕ) : Set α :=
  {p | k ≤ {γ | γ ∈ Γ ∧ p ∈ γ}.ncard}

/-- A point is `k`-rich if and only if at least `k` members of the family contain it, for any
decidability of the membership relation. -/
@[simp]
theorem mem_richPoints {Γ : Finset β} {k : ℕ} {p : α} [DecidablePred fun γ : β => p ∈ γ] :
    p ∈ richPoints Γ k ↔ k ≤ #{γ ∈ Γ | p ∈ γ} := by
  rw [richPoints, Set.mem_ofPred_eq, ← Set.ncard_coe_finset, coe_filter]

/-- Every point lies on at least zero members. -/
@[simp]
theorem richPoints_zero (Γ : Finset β) : richPoints Γ 0 = (Set.univ : Set α) := by
  simp [richPoints]

/-- Raising the threshold shrinks the set of rich points. -/
theorem richPoints_antitone (Γ : Finset β) : Antitone (richPoints Γ : ℕ → Set α) :=
  fun _ _ hk _ hp => hk.trans hp

/-- Enlarging the family enlarges the set of rich points. -/
@[gcongr]
theorem richPoints_subset_richPoints {Γ Γ' : Finset β} (hΓ : Γ ⊆ Γ') (k : ℕ) :
    richPoints Γ k ⊆ (richPoints Γ' k : Set α) := by
  classical
  intro p hp
  rw [mem_richPoints] at hp ⊢
  exact hp.trans (card_le_card (filter_subset_filter _ hΓ))

/-- An injective map of the members that preserves the points on each member preserves the rich
points. -/
theorem richPoints_map {β' : Type*} [Membership α β'] (g : β ↪ β') (Γ : Finset β) (k : ℕ)
    (hg : ∀ γ ∈ Γ, ∀ p : α, p ∈ g γ ↔ p ∈ γ) :
    richPoints (Γ.map g) k = (richPoints Γ k : Set α) := by
  classical
  ext p
  rw [mem_richPoints, mem_richPoints, filter_map, card_map]
  exact Eq.to_iff (congrArg (k ≤ #·) (filter_congr fun γ hγ => hg γ hγ p))

/-- No point lies on more members than the family has. -/
theorem richPoints_eq_empty {Γ : Finset β} {k : ℕ} (hk : #Γ < k) :
    richPoints Γ k = (∅ : Set α) := by
  classical
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  exact ((mem_richPoints.1 hp).trans (card_filter_le _ _)).not_gt hk

/-- If two distinct members of a finite family share only finitely many points, then only finitely
many points lie on two or more of its members. -/
theorem finite_richPoints {Γ : Finset β} {k : ℕ}
    (h : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → {p : α | p ∈ γ ∧ p ∈ γ'}.Finite) (hk : 2 ≤ k) :
    (richPoints Γ k : Set α).Finite := by
  classical
  refine (Γ.offDiag.finite_toSet.biUnion (t := fun x => {p : α | p ∈ x.1 ∧ p ∈ x.2})
    fun x hx => ?_).subset fun p hp => ?_
  · obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.1 (mem_coe.1 hx)
    exact h _ h₁ _ h₂ hne
  · obtain ⟨γ, hγ, γ', hγ', hne⟩ := one_lt_card.1 (hk.trans (mem_richPoints.1 hp))
    rw [mem_filter] at hγ hγ'
    exact Set.mem_biUnion (x := (γ, γ')) (by simp [hγ.1, hγ'.1, hne]) ⟨hγ.2, hγ'.2⟩

/-- If a family has `m` degrees of freedom, only finitely many points lie on two or more of its
members. -/
theorem HasDegreesOfFreedom.finite_richPoints {Γ : Finset β} {m s k : ℕ}
    (h : HasDegreesOfFreedom Γ m s) (hk : 2 ≤ k) : (richPoints Γ k : Set α).Finite :=
  Finset.finite_richPoints (fun γ hγ γ' hγ' hne =>
    Set.finite_of_encard_le_coe (h.encard_setOf_mem_and_mem_le γ hγ γ' hγ' hne)) hk

/-- If every point of `P` lies on at least `r` members of `Γ`, then `P` and `Γ` have at least
`r * #P` incidences. -/
theorem mul_card_le_incidences_of_subset_richPoints {P : Finset α} {Γ : Finset β} {r : ℕ}
    (hP : (P : Set α) ⊆ richPoints Γ r) : r * #P ≤ incidences P Γ := by
  classical
  rw [incidences_eq_sum_points, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun p hp => mem_richPoints.1 (hP (mem_coe.2 hp))

/-- A consequence of the first elementary bound for incidences, for a set `P` of points that lie on
at least `r` members of `Γ`: if two distinct members of `Γ` share at most `s` points of `P`, then
`(r - 1) * #P ≤ s * #Γ ^ 2`. For `r ≤ 1` the subtraction is truncated and the bound is trivial. -/
theorem sub_one_mul_card_le_of_subset_richPoints {P : Finset α} {Γ : Finset β} {s r : ℕ}
    (h : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → {p : α | p ∈ P ∧ p ∈ γ ∧ p ∈ γ'}.encard ≤ s)
    (hP : (P : Set α) ⊆ richPoints Γ r) : (r - 1) * #P ≤ s * #Γ ^ 2 := by
  rw [Nat.sub_one_mul]
  exact Nat.sub_le_iff_le_add'.2 ((mul_card_le_incidences_of_subset_richPoints hP).trans
    (incidences_le_card_add_mul_sq P Γ h))

/-- If every point of `P` lies on at least `r` members of a family `Γ` with `k` degrees of freedom
and multiplicity `s`, then `(r - 1) * #P ≤ s * #Γ ^ 2`. For `r ≤ 1` the subtraction is truncated and
the bound is trivial. -/
theorem HasDegreesOfFreedom.sub_one_mul_card_le_of_subset_richPoints {Γ : Finset β} {k s r : ℕ}
    (h : HasDegreesOfFreedom Γ k s) {P : Finset α} (hP : (P : Set α) ⊆ richPoints Γ r) :
    (r - 1) * #P ≤ s * #Γ ^ 2 :=
  Finset.sub_one_mul_card_le_of_subset_richPoints (fun γ hγ γ' hγ' hne =>
    (h.encard_setOf_mem_and_mem_le γ hγ γ' hγ' hne).trans'
      (Set.encard_le_encard fun _ hp => hp.2)) hP

end Incidences

/-- A finite family of lines of an affine space over a division ring has two degrees of freedom
with multiplicity one: two distinct lines share at most one point, and at most one line contains
two given distinct points. Here a line is an affine subspace whose direction has dimension one. -/
theorem hasDegreesOfFreedom_two_one_of_finrank_direction_eq_one {k V E : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V E] (L : Finset (AffineSubspace k E))
    (hL : ∀ ℓ ∈ L, Module.finrank k ℓ.direction = 1) : HasDegreesOfFreedom L 2 1 :=
  hasDegreesOfFreedom_two_one_iff.2 fun ℓ hℓ ℓ' hℓ' hne _ hp _ hq =>
    AffineSubspace.subsingleton_inter_of_finrank_direction_eq_one (hL ℓ hℓ) (hL ℓ' hℓ') hne
      (Set.mem_inter (SetLike.mem_coe.2 hp.1) (SetLike.mem_coe.2 hp.2))
      (Set.mem_inter (SetLike.mem_coe.2 hq.1) (SetLike.mem_coe.2 hq.2))

end Finset
