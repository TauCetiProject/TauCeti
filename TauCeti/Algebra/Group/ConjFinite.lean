/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.GroupTheory.ClassEquation

/-!
# Sizes of conjugacy classes

Two elementary facts about the carrier of a conjugacy class: the class of the identity is the
singleton `{1}`, and every finite class has positive size. A sum over a finite monoid of a function
of the conjugacy class is a sum over the classes weighted by their sizes. The class equation then
counts the conjugacy classes of a finite group whose noncentral classes all have two elements, as
happens for groups `G` with a central element `ε` of order two such that every noncentral `x` is
conjugate to `ε * x` and to nothing else: there are `(|G| + |Z(G)|) / 2` classes.

## Main results

* `ConjClasses.carrier_mk_one`: the class of `1` is `{1}`, with its counting form
  `ConjClasses.card_carrier_mk_one`.
* `ConjClasses.card_carrier_pos`: a finite conjugacy class has positive size.
* `ConjClasses.sum_comp_mk`: a sum over a finite monoid of a function of the conjugacy class is
  the sum over the classes, each counted as often as its size.
* `ConjClasses.sum_card_carrier_eq_card`: the classes contained in a set closed under conjugacy
  partition it, so their sizes add up to its size.
* `ConjClasses.natCard_eq_natCard_center_add_ncard_noncenter`: when a group has finitely many
  conjugacy classes, they are its central elements and its nontrivial classes.
* `ConjClasses.two_mul_natCard_eq_of_forall_noncenter`: if every nontrivial class has two
  elements, then twice the number of classes is `|G| + |Z(G)|`.
-/

public section

namespace ConjClasses

variable {G : Type*} [Monoid G]

/-- **The conjugacy class of the identity is the singleton `{1}`**: an element conjugate to `1` is
`1`. -/
@[simp]
theorem carrier_mk_one : (ConjClasses.mk (1 : G)).carrier = {1} := by
  ext g
  rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, isConj_one_left, Set.mem_singleton_iff]

/-- **The identity conjugacy class has exactly one element.** This is the weight that normalizes the
identity column of a character table.

This is not a `@[simp]` lemma: `Nat.card` of a coerced set is not in simp normal form, `Set.ncard`
being what `Nat.card_coe_set_eq` rewrites it to. -/
theorem card_carrier_mk_one : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
  simp

/-- **A finite conjugacy class has positive size**, for instance any conjugacy class of a finite
monoid. -/
theorem card_carrier_pos (C : ConjClasses G) [Finite C.carrier] : 0 < Nat.card C.carrier := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  have : Nonempty (ConjClasses.mk g).carrier := ⟨⟨g, mem_carrier_mk⟩⟩
  exact Nat.card_pos

/-- **A sum grouped by conjugacy class**: a function of the conjugacy class of an element is summed
over a finite monoid by summing over the classes `C`, with the class sizes as multiplicities. -/
theorem sum_comp_mk {M : Type*} [AddCommMonoid M] [Fintype G] [Fintype (ConjClasses G)]
    (f : ConjClasses G → M) :
    ∑ g : G, f (ConjClasses.mk g) = ∑ C : ConjClasses G, Nat.card C.carrier • f C := by
  classical
  simp_rw [Finset.sum_comp f ConjClasses.mk, Finset.image_univ_of_surjective mk_surjective,
    carrier_eq_preimage_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

open scoped Classical in
/-- **A set closed under conjugacy is the disjoint union of the classes it contains**: in a finite
monoid, the sizes of the conjugacy classes contained in such a set add up to its size. -/
theorem sum_card_carrier_eq_card [Fintype G] {X : Set G}
    (hX : ∀ g ∈ X, ∀ h, IsConj g h → h ∈ X) :
    ∑ C ∈ Finset.univ.filter (fun C : ConjClasses G ↦ C.carrier ⊆ X), Nat.card C.carrier =
      Nat.card X := by
  have hX' : X.toFinset = (Finset.univ.filter (fun C : ConjClasses G ↦ C.carrier ⊆ X)).biUnion
      fun C ↦ C.carrier.toFinset := by
    ext g
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hg ↦ ⟨ConjClasses.mk g, fun h hh ↦ hX g hg h ?_, mem_carrier_mk⟩,
      fun ⟨_, hC, hg⟩ ↦ hC hg⟩
    exact (mk_eq_mk_iff_isConj.mp (mem_carrier_iff_mk_eq.mp hh)).symm
  rw [Nat.card_eq_card_toFinset, hX', Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun C _ ↦ Nat.card_eq_card_toFinset _
  · intro C _ D _ hCD
    refine Set.disjoint_toFinset.mpr (Set.disjoint_left.mpr fun g hC hD ↦ hCD ?_)
    exact (mem_carrier_iff_mk_eq.mp hC).symm.trans (mem_carrier_iff_mk_eq.mp hD)

section Group

variable {G : Type*} [Group G]

/-- **Finitely many conjugacy classes are the central elements and the nontrivial classes**: a
class is a singleton exactly when its element is central. This holds in particular for a finite
group. -/
theorem natCard_eq_natCard_center_add_ncard_noncenter [Finite (ConjClasses G)] :
    Nat.card (ConjClasses G) = Nat.card (Subgroup.center G) + (noncenter G).ncard := by
  rw [← Set.ncard_add_ncard_compl (noncenter G), add_comm, ← (mk_bijOn G).ncard_eq,
    ← SetLike.coe_sort_coe, Nat.card_coe_set_eq]

/-- **Counting conjugacy classes when every nontrivial class has two elements.** If every
noncentral conjugacy class of a finite group `G` has exactly two elements, then twice the number of
conjugacy classes is `|G| + |Z(G)|`. -/
theorem two_mul_natCard_eq_of_forall_noncenter [Finite G]
    (h : ∀ C ∈ noncenter G, Nat.card C.carrier = 2) :
    2 * Nat.card (ConjClasses G) = Nat.card G + Nat.card (Subgroup.center G) := by
  have hfin := (noncenter G).toFinite
  have hclass := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  rw [finsum_mem_congr rfl h, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
    smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at hclass
  rw [natCard_eq_natCard_center_add_ncard_noncenter, ← hclass]
  omega

end Group

end ConjClasses
