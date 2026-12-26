/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.Enumerative.StarsAndBars
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Tree.Plane.Vervaat
import TauCeti.Combinatorics.Tree.Plane.WeightedCycleLemma
import TauCeti.Data.List.Finite
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Data.Vector.Basic

/-!
# Enumeration of plane trees and forests

This module counts finite rooted plane trees and forests with ordered children by their numbers of
vertices and, for forests, their numbers of trees. It also counts forests by type, meaning the
number of vertices with each number of children. Labels do not create additional shapes: the
counts are stated for `PlaneTree Unit` and `PlaneForest Unit`. For trees, positivity of the size
is essential, since there are no trees of size zero whereas `catalan 0 = 1`.

The tree count uses the marked-word bijection `PlaneTree.markedTreeEquivRotatedDegrees` and the
stars-and-bars count `List.card_length_sum_eq_choose` for the resulting degree words.
Multiplication by the positive size is cancelled after applying the originating Mathlib result
`succ_mul_catalan_eq_centralBinom`.

Plane forests are counted by the number of trees and of vertices
(`TauCeti.PlaneForest.mul_card_planeForest_size`): for `r ≤ n`, `n` times the number of forests of
`r` trees with `n` vertices is `r * Nat.choose (2 * n - r - 1) (n - 1)`. By the weighted
cycle lemma `TauCeti.nsmul_finsum_isForestCode_of_forall_rotate`, a double count of words and
rotations, `n` times the number of forest codes for `r` of length `n` is `r` times the number of
words `w` of length `n` with `w.sum + r = n`, and codes are the degree words of forests by
`List.isForestCode_iff_existsUnique`. The count holds for words restricted by any predicate
closed under rotation, such as a prescribed number of vertices with each number of children.
Taking this predicate to be equality of every letter count with a finitely supported degree type
`m` gives `Finsupp.mul_card_planeForest_count_degrees`: the words are then the
orderings of the multiset of degrees, whose number is `m.multinomial`
(`Multiset.natCard_coe_eq_countPerms`).

Sums of an arbitrary function over the forest codes of a given length satisfy a recursion on the
first letter, `List.finsum_mem_isForestCode_succ`, which computes weighted counts of forests.

## Main results

* `List.finite_setOf_length_eq_and_isForestCode`: there are finitely many forest codes for `r` of
  length `n`.
* `List.finsum_mem_isForestCode_succ`: a sum over the forest codes for `r + 1` of length `n + 1`,
  split by the first letter.
* `TauCeti.PlaneTree.card_planeTree_size`: the number of plane trees with `n` vertices.
* `TauCeti.PlaneTree.finite_size_le`: there are finitely many plane trees with at most `n` vertices.
* `TauCeti.PlaneTree.firstChildEquiv`: removing the first child of the root splits a plane tree with
  `n + 2` vertices into two plane trees with `n + 2` vertices in total.
* `TauCeti.PlaneForest.mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate`: for
  rotation-closed `P`, `n` times the number of forests of `r` trees with `n` vertices whose
  degrees satisfy `P` equals `r` times the number of words `w` of length `n` with `w.sum + r = n`
  and `P w`.
* `TauCeti.PlaneForest.mul_card_planeForest_size_eq_mul_card_length_sum`: `n` times the number of
  forests of `r` trees with `n` vertices equals `r` times the number of words `w` of length `n`
  with `w.sum + r = n`.
* `TauCeti.PlaneForest.mul_card_planeForest_size`: for `r ≤ n`, `n` times the number of forests of
  `r` trees with `n` vertices is `r * Nat.choose (2 * n - r - 1) (n - 1)`; for `n ≥ 1`, this gives
  the number of such forests by division.
* `Finsupp.mul_card_planeForest_count_degrees`: for a type `m` with `n` vertices
  whose degree sum plus `r` is `n`, `n` times the number of forests of `r` trees with `n` vertices
  having `m k` vertices with `k` children for every `k` is `r * m.multinomial`; for `n ≥ 1`, this
  gives the number of such forests by division. `Finsupp.mul_card_planeTree_count_degrees` is the
  case of one tree.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Remark 2.2, p. 5, and the marked-word argument in the
  proof of Theorem 14.5, pp. 63–64.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006):
  the cycle lemma, Lemma 6.1, and Kemperman's formula, (6.3), p. 123, which Takács derives from it
  by a double count of words and rotations; the coding of forests by walks, Lemma 6.3, p. 128; the
  number of plane forests of `k` trees with `n` vertices, (6.27), p. 131; and Exercise 6.2.1,
  (6.18)–(6.19), p. 129, the enumeration of plane forests by type.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, v1.0.1,
  module `BGW.Tree.ForestCycle`, theorem
  `BGW.natCast_mul_forestWeight`: an earlier Lean formalization, in a different encoding of plane
  trees, of the weighted cycle lemma for plane forests (Kemperman's formula for forests); the
  proofs here are not adapted from it.
-/

public section

namespace List

/-- There are finitely many forest codes for `r` of length `n`. -/
theorem finite_setOf_length_eq_and_isForestCode (r n : ℕ) :
    {w : List ℕ | w.length = n ∧ w.IsForestCode r}.Finite :=
  (TauCeti.finite_setOf_length_eq_and_sum_le n n).subset fun _ hw ↦
    ⟨hw.1, (Nat.le_add_right _ r).trans (hw.2.sum_add_eq_length.trans hw.1).le⟩

/-- Summation over forest codes by their first letter: a forest code for `r + 1` of length `n + 1`
is a letter `k ≤ n` followed by a forest code for `r + k` of length `n`. -/
theorem finsum_mem_isForestCode_succ {M : Type*} [AddCommMonoid M] (F : List ℕ → M) (r n : ℕ) :
    ∑ᶠ w ∈ {w : List ℕ | w.length = n + 1 ∧ w.IsForestCode (r + 1)}, F w =
      ∑ k ∈ Finset.range (n + 1),
        ∑ᶠ w ∈ {w : List ℕ | w.length = n ∧ w.IsForestCode (r + k)}, F (k :: w) := by
  have hset : {w : List ℕ | w.length = n + 1 ∧ w.IsForestCode (r + 1)} =
      ⋃ k ∈ (Finset.range (n + 1) : Set ℕ),
        cons k '' {w | w.length = n ∧ w.IsForestCode (r + k)} := by
    ext w
    cases w with
    | nil => simp
    | cons k w =>
      have hk (hw : w.IsForestCode (r + k)) : r + k ≤ w.length :=
        hw.sum_add_eq_length ▸ Nat.le_add_left _ _
      simp only [Set.mem_ofPred_eq, length_cons, isForestCode_cons_succ_iff, Set.mem_iUnion]
      grind
  rw [hset, finsum_mem_biUnion ?_ (Finset.finite_toSet _) fun k _ ↦
    (finite_setOf_length_eq_and_isForestCode _ _).image _, finsum_mem_coe_finset]
  · exact Finset.sum_congr rfl fun k _ ↦ finsum_mem_image (cons_injective.injOn)
  · intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
    exact hij (cons.inj h).1.symm

end List

namespace TauCeti.PlaneTree

/-- There are `catalan (n - 1)` plane trees with `n` vertices when `1 ≤ n`.
The `Unit` labels record that only ordered tree shapes are counted. -/
theorem card_planeTree_size {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {t : PlaneTree Unit // t.size = n} = catalan (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcard :
      Nat.card {t : PlaneTree Unit // t.size = k + 1} * (k + 1) = k.centralBinom := by
    calc
      _ = Nat.card ({t : PlaneTree Unit // t.size = k + 1} × Fin (k + 1)) := by
        rw [Nat.card_prod, Nat.card_fin]
      _ = Nat.card {w : List ℕ // w.length = k + 1 ∧ w.sum + 1 = k + 1} :=
        Nat.card_congr (markedTreeEquivRotatedDegrees (k + 1))
      _ = Nat.card {w : List ℕ // w.length = k + 1 ∧ w.sum = k} := by
        apply Nat.card_congr
        exact Equiv.subtypeEquivRight fun w => by
          constructor <;> rintro ⟨hl, hs⟩ <;> exact ⟨hl, by omega⟩
      _ = ((k + 1) + k - 1).choose k := List.card_length_sum_eq_choose (k + 1) k
      _ = k.centralBinom := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        congr 1
        omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  simp only [Nat.succ_sub_one]
  calc
    _ = k.centralBinom := hcard
    _ = (k + 1) * catalan k := (succ_mul_catalan_eq_centralBinom k).symm
    _ = catalan k * (k + 1) := Nat.mul_comm (k + 1) (catalan k)

/-- There are finitely many plane trees with at most `n` vertices. -/
instance finite_size_le (n : ℕ) : Finite {t : PlaneTree Unit // t.size ≤ n} := by
  have h : {t : PlaneTree Unit | t.size ≤ n} = ⋃ k ∈ Set.Icc 1 n, {t | t.size = k} := by
    ext t
    simpa using fun _ ↦ Nat.one_le_iff_ne_zero.2 t.size_pos.ne'
  suffices {t : PlaneTree Unit | t.size ≤ n}.Finite from this.to_subtype
  rw [h]
  refine (Set.finite_Icc 1 n).biUnion fun k hk ↦ Set.finite_coe_iff.1 ?_
  exact Nat.finite_of_card_ne_zero (card_planeTree_size hk.1 ▸ (Nat.catalan_pos _).ne')

/-- There are finitely many plane trees with `n` vertices. -/
instance finite_size_eq (n : ℕ) : Finite {t : PlaneTree Unit // t.size = n} :=
  .of_injective _ (Subtype.impEmbedding _ (·.size ≤ n) fun _ h ↦ h.le).injective

/-- Removing the first child of the root: a plane tree with `n + 2` vertices is a pair of plane
trees with `k + 1` and `l + 1` vertices for some `k + l = n`. The first is the subtree of the first
child of the root, and the second is what remains, with the same root. A tree with at least two
vertices has a first child, and both parts have at least one vertex. -/
def firstChildEquiv (α : Type*) (n : ℕ) :
    {t : PlaneTree α // t.size = n + 2} ≃
      Σ p : Finset.antidiagonal n,
        {s : PlaneTree α // s.size = p.val.1 + 1} × {r : PlaneTree α // r.size = p.val.2 + 1} where
  toFun
    | ⟨node _ [], h⟩ => absurd h (by simp)
    | ⟨node a (s :: ts), h⟩ =>
      ⟨⟨(s.size - 1, (node a ts).size - 1), by
          have := s.size_pos
          simp only [size_node, List.map_cons, List.sum_cons, Finset.mem_antidiagonal] at h ⊢
          omega⟩,
        ⟨s, (Nat.sub_add_cancel s.size_pos).symm⟩,
        ⟨node a ts, (Nat.sub_add_cancel (node a ts).size_pos).symm⟩⟩
  invFun
    | ⟨⟨p, hp⟩, ⟨s, hs⟩, ⟨node a ts, hr⟩⟩ => ⟨node a (s :: ts), by
        simp only [size_node, List.map_cons, List.sum_cons, Finset.mem_antidiagonal] at hp hs hr ⊢
        omega⟩
  left_inv
    | ⟨node _ [], h⟩ => absurd h (by simp)
    | ⟨node _ (_ :: _), _⟩ => rfl
  right_inv
    | ⟨⟨⟨k, l⟩, _⟩, ⟨s, hs⟩, ⟨node a ts, hr⟩⟩ => by
      obtain rfl : k = s.size - 1 := Nat.eq_sub_of_add_eq hs.symm
      obtain rfl : l = (node a ts).size - 1 := Nat.eq_sub_of_add_eq hr.symm
      rfl

/-- The two indices are the numbers of vertices of the two trees, minus one. -/
@[simp] theorem firstChildEquiv_apply_fst_coe {α : Type*} {n : ℕ} {a : α} {s : PlaneTree α}
    {ts : PlaneForest α} (h : (node a (s :: ts)).size = n + 2) :
    ((firstChildEquiv α n ⟨node a (s :: ts), h⟩).1 : ℕ × ℕ) =
      (s.size - 1, (node a ts).size - 1) :=
  (rfl)

/-- The first tree of the pair is the subtree of the first child of the root. -/
@[simp] theorem firstChildEquiv_apply_snd_fst_coe {α : Type*} {n : ℕ} {a : α} {s : PlaneTree α}
    {ts : PlaneForest α} (h : (node a (s :: ts)).size = n + 2) :
    ((firstChildEquiv α n ⟨node a (s :: ts), h⟩).2.1 : PlaneTree α) = s :=
  (rfl)

/-- The second tree of the pair is the tree without the subtree of the first child of the root. -/
@[simp] theorem firstChildEquiv_apply_snd_snd_coe {α : Type*} {n : ℕ} {a : α} {s : PlaneTree α}
    {ts : PlaneForest α} (h : (node a (s :: ts)).size = n + 2) :
    ((firstChildEquiv α n ⟨node a (s :: ts), h⟩).2.2 : PlaneTree α) = node a ts :=
  (rfl)

/-- The tree given by a pair of trees is the second one, with the first one attached to its root as
a new first child. -/
@[simp] theorem firstChildEquiv_symm_apply_coe {α : Type*} {n : ℕ} (x : Σ p : Finset.antidiagonal n,
      {s : PlaneTree α // s.size = p.val.1 + 1} × {r : PlaneTree α // r.size = p.val.2 + 1}) :
    ((firstChildEquiv α n).symm x : PlaneTree α) =
      node x.2.2.val.label (x.2.1.val :: x.2.2.val.children) := by
  obtain ⟨_, _, ⟨⟨a, ts⟩, _⟩⟩ := x
  simp only [label_node, children_node]
  rfl

end TauCeti.PlaneTree

namespace TauCeti.PlaneForest

/-- For a predicate `P` on words closed under rotation, `n` times the number of plane forests
of `r` trees with `n` vertices whose degree word satisfies `P` equals `r` times the number of words
`w` of length `n` with `w.sum + r = n` and `P w`:
`n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} =
  r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w}`
holds without positivity or size hypotheses. At `n = 0` both sides vanish. -/
theorem mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate (r n : ℕ)
    (P : List ℕ → Prop) (hP : ∀ w i, P w → P (w.rotate i)) :
    n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} =
      r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} := by
  have hforest :
      Nat.card {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} =
        Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} := by
    have h := (bijOn_degrees r n).subset_right
      (r := {c | c.length = n ∧ c.IsForestCode r ∧ P c}) fun c hc ↦ ⟨hc.1, hc.2.1⟩
    refine (Nat.card_congr ((Equiv.subtypeEquivRight fun f ↦ ?_).trans (h.equiv _))).symm
    refine ⟨fun hf ↦ ?_, fun hf ↦ ⟨hf.1.1, hf.1.2, hf.2.2.2⟩⟩
    obtain ⟨hlen, hcode⟩ := (bijOn_degrees r n).mapsTo ⟨hf.1, hf.2.1⟩
    exact ⟨⟨hf.1, hf.2.1⟩, hlen, hcode, hf.2.2⟩
  -- A predicate closed under rotation is invariant, since rotations can be undone.
  have hP' (w : List ℕ) (i : ℕ) : P (w.rotate i) ↔ P w := by
    refine ⟨fun h ↦ ?_, hP w i⟩
    obtain ⟨j, hj⟩ := List.IsRotated.forall w i
    exact hj ▸ hP _ j h
  -- Apply the weighted cycle lemma to the indicator function of `P`.
  have hcycle := nsmul_finsum_isForestCode_of_forall_rotate (r := r) (n := n)
    (F := Set.indicator {w | P w} fun _ ↦ 1) fun w _ _ i ↦ by
      classical simp only [Set.indicator_apply, Set.mem_ofPred_eq, hP']
  have hcount (s : Set (List ℕ)) :
      ∑ᶠ w ∈ s, Set.indicator {w | P w} (fun _ ↦ 1) w = (s ∩ {w | P w}).ncard := by
    simp only [← finsum_one, finsum_mem_def, Set.indicator_indicator]
  rw [← hforest]
  simpa only [hcount, smul_eq_mul, ← Nat.card_coe_set_eq, ← Set.ofPred_and, and_assoc,
    Set.coe_ofPred] using hcycle

/-- `n` times the number of plane forests of `r` trees with `n` vertices equals `r` times the
number of words `w` of length `n` with `w.sum + r = n`:
`n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n} =
  r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n}`
holds without hypotheses. At `n = 0` both sides vanish. -/
theorem mul_card_planeForest_size_eq_mul_card_length_sum (r n : ℕ) :
    n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n} =
      r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n} := by
  simpa only [and_true] using
    mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate r n
      (fun _ ↦ True) (fun _ _ h ↦ h)

/-- The number of plane forests of `r` trees with `n` vertices, in multiplied form: for `r ≤ n`,
`n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n} =
  r * Nat.choose (2 * n - r - 1) (n - 1)`
holds. So for `n ≥ 1` the number of such forests is
`r * Nat.choose (2 * n - r - 1) (n - 1) / n`, the division being exact. Without `r ≤ n` the
identity can fail, as at `(n, r) = (1, 2)`. -/
theorem mul_card_planeForest_size {r n : ℕ} (hrn : r ≤ n) :
    n * Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n} =
      r * Nat.choose (2 * n - r - 1) (n - 1) := by
  rw [mul_card_planeForest_size_eq_mul_card_length_sum]
  congr 1
  calc
    _ = Nat.choose (n + (n - r) - 1) (n - r) := by
      simpa only [eq_tsub_iff_add_eq_of_le hrn] using
        List.card_length_sum_eq_choose n (n - r)
    _ = Nat.choose (2 * n - r - 1) (n - r) := by congr 2; omega
    _ = Nat.choose (2 * n - r - 1) (n - 1) := by
      apply Nat.choose_symm_of_eq_add
      omega

end TauCeti.PlaneForest

namespace Finsupp

open TauCeti TauCeti.PlaneForest

/-- The number of plane forests by type, in multiplied form. Let `m : ℕ →₀ ℕ` be a type with `n`
vertices (`hcard`) and degree sum plus `r` equal to `n` (`hdeg`). Then `n` times the number of
plane forests of `r` trees with `n` vertices having exactly `m k` vertices with `k` children for
every `k` is `r * m.multinomial`. For `n ≥ 1` the number of such forests is
`r * m.multinomial / n`, the division being exact; at `n = 0` both sides vanish. The conditions
`f.length = r` and `f.size = n` on the forests follow from the type and the hypotheses. Neither
hypothesis can be dropped: two leaves with `r = 1`, `n = 2` satisfy `hcard` but not `hdeg`, and
one leaf with `r = n = 2` satisfies `hdeg` but not `hcard`; in both cases no forest of `r` trees
with `n` vertices has the type, while the right-hand side is positive. -/
theorem mul_card_planeForest_count_degrees {r n : ℕ} (m : ℕ →₀ ℕ)
    (hcard : (m.sum fun _ c ↦ c) = n) (hdeg : (m.sum fun k c ↦ k * c) + r = n) :
    n * Nat.card {f : PlaneForest Unit //
        f.length = r ∧ f.size = n ∧ ∀ k, f.degrees.count k = m k} =
      r * m.multinomial := by
  rw [mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate r n
    (fun w ↦ ∀ k, w.count k = m k)
    (fun w i hw k ↦ ((List.rotate_perm w i).count_eq k).trans (hw k))]
  congr 1
  have hsum (w : List ℕ) (h : (w : Multiset ℕ) = Finsupp.toMultiset m) :
      w.sum = m.sum (fun k c ↦ k * c) := by
    rw [← Multiset.sum_coe, h, Finsupp.sum_toMultiset]
    simp only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  calc
    Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ ∀ k, w.count k = m k} =
        Nat.card {w : List ℕ // (w : Multiset ℕ) = Finsupp.toMultiset m} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ⟨
        fun h ↦ Multiset.ext' fun k ↦ by
          rw [Multiset.coe_count, Finsupp.count_toMultiset, h.2.2],
        fun h ↦ by
          have hc (k : ℕ) : w.count k = m k := by
            rw [← Multiset.coe_count, h, Finsupp.count_toMultiset]
          refine ⟨?_, ?_, hc⟩
          · rw [← Multiset.coe_card, h, Finsupp.card_toMultiset]
            exact hcard
          · rw [← hdeg, ← hsum w h]⟩)
    _ = (Finsupp.toMultiset m).countPerms := Multiset.natCard_coe_eq_countPerms _
    _ = m.multinomial := by rw [Multiset.countPerms, Finsupp.toMultiset_toFinsupp]

/-- The number of plane trees by type, in multiplied form. Let `m : ℕ →₀ ℕ` be a type with `n`
vertices (`hcard`) and degree sum plus one equal to `n` (`hdeg`). Then `n` times the number of
plane trees with `n` vertices having exactly `m k` vertices with `k` children for every `k` is
`m.multinomial`. This is the case of one tree of `Finsupp.mul_card_planeForest_count_degrees`.
Neither hypothesis can be dropped: for `m = 0` and `n = 1`, and for two vertices without children
and `n = 2`, there is no such tree and the right-hand side is `1`. -/
theorem mul_card_planeTree_count_degrees {n : ℕ} (m : ℕ →₀ ℕ)
    (hcard : (m.sum fun _ c ↦ c) = n) (hdeg : (m.sum fun k c ↦ k * c) + 1 = n) :
    n * Nat.card {t : PlaneTree Unit // t.size = n ∧ ∀ k, t.degrees.count k = m k} =
      m.multinomial := by
  rw [← one_mul m.multinomial, ← mul_card_planeForest_count_degrees m hcard hdeg]
  simpa using congrArg (n * ·) (Nat.card_congr
    (List.singletonEquiv fun f : PlaneForest Unit ↦ f.size = n ∧ ∀ k, f.degrees.count k = m k))

end Finsupp
