/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Completion.Basic
public import TauCeti.Combinatorics.Tree.Plane.Labelling.ConditionedLaw
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Tree.Plane.Labelling.Mirror

/-!
# Counting the completions of a revealed part of a labelled tree with positive labels

Reveal the depths and labels of the vertices visited by the depth-first walk around a labelled tree
up to the time `k`, when the walk is at a vertex of depth `h`. This determines the labels
`W 0, …, W h` of the ancestors of this vertex. The labelled trees with positive labels and the
revealed visits correspond to the families of `h + 1` labelled trees with positive labels, started
at the labels `W 0, …, W h`, whose total number of edges is what remains to be explored. So their
number is a sum over the possible numbers of edges `m 0, …, m h` of the products of the numbers
`positiveLabelCount (W j) (m j)`.

In terms of the uniform law on the labelled trees with positive labels: given the visits up to the
time `k` and the numbers of edges `m j` of the trees explored afterwards, these trees are
independent and uniform on the labelled trees with `m j` edges and positive labels, started at
`W j`.

By mirroring, the same count holds when the visits from the time `k` on are revealed.

The label of the root is an arbitrary natural number `i`, which is added to all labels.

## Main statements

* `TauCeti.LabelledTree.ncard_mem_visitAtom_exploresAfter`: the number of completions such that the
  explored trees have given numbers of edges and belong to given sets.
* `TauCeti.LabelledTree.ncard_positive_inter_visitAtom_zero`,
  `TauCeti.LabelledTree.ncard_positive_inter_visitAtom_two_mul`: the numbers of labelled trees with
  positive labels and given visits up to a time, or from a time on.
* `TauCeti.LabelledTree.positiveLaw_real_visitAtom_exploresAfter`: the conditional independence of
  the explored trees.

## References

* J.-F. Le Gall, *Geodesics in large planar maps and in the Brownian map*, Acta Math. 205 (2010),
  287–360, appendix, pp. 57–58 of the author's version.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/GeoFinal.pdf
-/

public section

open Finset MeasureTheory

namespace TauCeti.LabelledTree

variable {n i k h r : ℕ}

/-- The number of labelled trees that agree with `x` up to the time `k` and explore, after the time
`k`, labelled trees with `m 0, …, m h` edges that belong to the sets `B 0, …, B h`. -/
theorem ncard_mem_visitAtom_exploresAfter (x : LabelledTree n) (hh : (x.visit k).1 = h)
    (m : Fin (h + 1) → ℕ) (hm : k + h + 2 * ∑ j, m j = 2 * n) (B : ∀ j, Set (LabelledTree (m j))) :
    {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
      (∀ j, z j ∈ B j) ∧ y.ExploresAfter k fun j ↦ ⟨m j, z j⟩}.ncard = ∏ j, (B j).ncard := by
  choose f hf using fun z : ∀ j, B j ↦
    (existsUnique_mem_visitAtom_exploresAfter x hh (fun j ↦ ⟨m j, (z j).val⟩) hm).exists
  let F : (∀ j, B j) → {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
      (∀ j, z j ∈ B j) ∧ y.ExploresAfter k fun j ↦ ⟨m j, z j⟩} :=
    fun z ↦ ⟨f z, (hf z).1, fun j ↦ z j, fun j ↦ (z j).property, (hf z).2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun z z' hz ↦ funext fun j ↦ Subtype.ext ?_, fun ⟨y, hy, z, hz, hyz⟩ ↦ ?_⟩
    · have h₁ := (hf z).2
      rw [show f z = f z' from congrArg Subtype.val hz] at h₁
      exact eq_of_heq (Sigma.mk.inj (congrFun (h₁.unique (hf z').2) j)).2
    · refine ⟨fun j ↦ ⟨z j, hz j⟩, Subtype.ext ?_⟩
      exact (existsUnique_mem_visitAtom_exploresAfter x hh _ hm).unique (hf _) ⟨hy, hyz⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_pi]
  simp only [Nat.card_coe_set_eq]

/-- The completions with positive labels, decomposed according to the numbers of edges `m 0, …, m h`
of the explored trees: these numbers are a distribution of the `r` remaining edges, and the explored
trees have positive labels when started at the labels of the ancestors. -/
private theorem positive_inter_visitAtom_eq {x : LabelledTree n} (hx : x ∈ positive n i)
    (hh : (x.visit k).1 = h) (hr : k + h + 2 * r = 2 * n) :
    positive n i ∩ visitAtom 0 k x = ⋃ m ∈ ((univ : Finset (Fin (h + 1))).piAntidiag r :
      Set (Fin (h + 1) → ℕ)),
      {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
        (∀ j, z j ∈ positive (m j) ((i : ℤ) + x.ancestorLabel k j).toNat) ∧
          y.ExploresAfter k fun j ↦ ⟨m j, z j⟩} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mem_coe,
    mem_piAntidiag]
  refine ⟨fun ⟨hy, hyx⟩ ↦ ?_, fun ⟨m, _, hyx, z, hz, hyz⟩ ↦ ⟨?_, hyx⟩⟩
  · obtain ⟨z, hz, -⟩ := existsUnique_exploresAfter (h := h) y (by omega : k ≤ 2 * n)
      (by rw [mem_visitAtom.1 hyx k ⟨k.zero_le, le_rfl⟩, hh])
    have := hz.add_eq
    exact ⟨fun j ↦ (z j).1, ⟨by omega, by simp⟩, hyx, fun j ↦ (z j).2,
      (hz.mem_positive_iff hx hyx).1 hy, hz⟩
  · exact (hyz.mem_positive_iff hx hyx).2 hz

/-- **Labelled trees with positive labels and given visits up to a time.** Let `x` have positive
labels when started at the label `i`, and let its depth-first walk be at a vertex of depth `h` at
the time `k`, so that `r` edges remain to be explored, where `k + h + 2 * r = 2 * n`. The number of
labelled trees with positive labels and the same visits as `x` up to the time `k` is the sum, over
the distributions `m` of `r` edges among the ancestors of this vertex, of the products of the
numbers of labelled trees with `m j` edges and positive labels when started at the label of the
ancestor at depth `j`. -/
theorem ncard_positive_inter_visitAtom_zero {x : LabelledTree n} (hx : x ∈ positive n i)
    (hh : (x.visit k).1 = h) (hr : k + h + 2 * r = 2 * n) :
    (positive n i ∩ visitAtom 0 k x).ncard =
      ∑ m ∈ (univ : Finset (Fin (h + 1))).piAntidiag r,
        ∏ j : Fin (h + 1), positiveLabelCount ((i : ℤ) + x.ancestorLabel k j).toNat (m j) := by
  rw [positive_inter_visitAtom_eq hx hh hr, (finite_toSet _).ncard_biUnion
    (fun _ _ ↦ Set.toFinite _), finsum_mem_coe_finset]
  · refine sum_congr rfl fun m hm ↦ ?_
    rw [ncard_mem_visitAtom_exploresAfter x hh m (by rw [(mem_piAntidiag.1 hm).1, hr])]
    simp only [ncard_positive]
  · -- The numbers of edges of the explored trees are determined by the completion.
    refine fun m _ m' _ hmm' ↦ Set.disjoint_left.2 fun y ⟨_, z, _, hz⟩ ⟨_, z', _, hz'⟩ ↦ hmm' ?_
    exact funext fun j ↦ congrArg Sigma.fst (congrFun (hz.unique hz') j)

/-- **Labelled trees with positive labels and given visits from a time on.** Let `x` have positive
labels when started at the label `i`, and let its depth-first walk be at a vertex of depth `h` at
the time `k`, so that it has explored `r` edges off the path from the root to this vertex, where
`h + 2 * r = k`. The number of labelled trees with positive labels and the same visits as `x` from
the time `k` on is the sum, over the distributions `m` of `r` edges among the ancestors of this
vertex, of the products of the numbers of labelled trees with `m j` edges and positive labels when
started at the label of the ancestor at depth `j`. -/
theorem ncard_positive_inter_visitAtom_two_mul {x : LabelledTree n} (hx : x ∈ positive n i)
    (hk : k ≤ 2 * n) (hh : (x.visit k).1 = h) (hr : h + 2 * r = k) :
    (positive n i ∩ visitAtom k (2 * n) x).ncard =
      ∑ m ∈ (univ : Finset (Fin (h + 1))).piAntidiag r,
        ∏ j : Fin (h + 1), positiveLabelCount ((i : ℤ) + x.ancestorLabel k j).toNat (m j) := by
  have hmirror : mirror '' (positive n i ∩ visitAtom k (2 * n) x) =
      positive n i ∩ visitAtom 0 (2 * n - k) x.mirror := by
    rw [Set.image_inter mirror_involutive.injective, image_mirror_visitAtom, Nat.sub_self,
      image_mirror_positive]
  rw [← Set.ncard_image_of_injective _ mirror_involutive.injective, hmirror,
    ncard_positive_inter_visitAtom_zero (mirror_mem_positive_iff.2 hx) (h := h) (r := r)
      (by rw [visit_mirror, Nat.sub_sub_self hk, hh]) (by omega),
    ancestorLabel_mirror, Nat.sub_sub_self hk]

/-- **Conditional independence of the explored trees.** Let the depth-first walk around `x` be at a
vertex of depth `h` at the time `k`. Under the uniform law on the labelled trees with positive
labels when started at the label `i`, given that the visits up to the time `k` are those of `x` and
that the trees explored after this time have `m 0, …, m h` edges, these trees are independent, and
the tree attached to the ancestor at depth `j` is uniform on the labelled trees with `m j` edges and
positive labels when started at the label of this ancestor. The statement is multiplied through by
the probability of the conditioning, so it also holds when this probability is zero, in particular
when the vertex visited at the time `k` does not have depth `h`. -/
theorem positiveLaw_real_visitAtom_exploresAfter (x : LabelledTree n) (m : Fin (h + 1) → ℕ)
    (B : ∀ j, Set (LabelledTree (m j))) :
    (positiveLaw n i).real {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
        (∀ j, z j ∈ B j) ∧ y.ExploresAfter k fun j ↦ ⟨m j, z j⟩} =
      (positiveLaw n i).real {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
        y.ExploresAfter k fun j ↦ ⟨m j, z j⟩} *
      ∏ j, (positiveLaw (m j) ((i : ℤ) + x.ancestorLabel k j).toNat).real (B j) := by
  rcases (positive n i ∩ {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
    y.ExploresAfter k fun j ↦ ⟨m j, z j⟩}).eq_empty_or_nonempty with he | ⟨x', hx, hx', z, hz⟩
  · -- The conditioning has probability zero.
    have he' : positive n i ∩ {y ∈ visitAtom 0 k x | ∃ z : ∀ j, LabelledTree (m j),
        (∀ j, z j ∈ B j) ∧ y.ExploresAfter k fun j ↦ ⟨m j, z j⟩} = ∅ :=
      Set.subset_empty_iff.1 fun y ⟨hy, hyx, z, _, hz⟩ ↦ he.subset ⟨hy, hyx, z, hz⟩
    simp only [positiveLaw_real_apply, he, he', Set.ncard_empty, Nat.cast_zero, zero_div, zero_mul]
  · -- Replace `x` by a labelled tree with positive labels and the same visits up to the time `k`.
    have hatom : visitAtom 0 k x = visitAtom 0 k x' := Set.ext fun y ↦ by
      simp only [mem_visitAtom]
      exact forall₂_congr fun j hj ↦ by rw [mem_visitAtom.1 hx' j hj]
    rw [hatom, ← ancestorLabel_eq_of_mem_visitAtom (.inl hx')]
    have key (B : ∀ j, Set (LabelledTree (m j))) :
        (positive n i ∩ {y ∈ visitAtom 0 k x' | ∃ z : ∀ j, LabelledTree (m j),
          (∀ j, z j ∈ B j) ∧ y.ExploresAfter k fun j ↦ ⟨m j, z j⟩}).ncard =
          ∏ j, (positive (m j) ((i : ℤ) + x'.ancestorLabel k j).toNat ∩ B j).ncard := by
      rw [← ncard_mem_visitAtom_exploresAfter x' hz.visit_fst m hz.add_eq]
      congr 1
      ext y
      refine ⟨fun ⟨hy, hyx, z, hzB, hz⟩ ↦
        ⟨hyx, z, fun j ↦ ⟨(hz.mem_positive_iff hx hyx).1 hy j, hzB j⟩, hz⟩,
        fun ⟨hyx, z, hzB, hz⟩ ↦
          ⟨(hz.mem_positive_iff hx hyx).2 fun j ↦ (hzB j).1, hyx, z, fun j ↦ (hzB j).2, hz⟩⟩
    have huniv := key fun _ ↦ Set.univ
    simp only [Set.mem_univ, implies_true, true_and, Set.inter_univ, ncard_positive] at huniv
    have hne (j : Fin (h + 1)) :
        (positiveLabelCount ((i : ℤ) + x'.ancestorLabel k j).toNat (m j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 <| (positiveLabelCount_pos_iff.2 <|
        Int.lt_toNat.2 <| mod_cast add_ancestorLabel_pos hx k j).ne'
    simp only [positiveLaw_real_apply, key, huniv, prod_div_distrib, Nat.cast_prod]
    rw [div_mul_div_comm, mul_comm (positiveLabelCount i n : ℝ),
      mul_div_mul_left _ _ (prod_ne_zero_iff.2 fun j _ ↦ hne j)]

end TauCeti.LabelledTree
