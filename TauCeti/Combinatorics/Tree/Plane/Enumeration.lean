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

import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Tree.Plane.Vervaat
import TauCeti.Data.List.Finite
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Data.Set.Card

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
`r` trees with `n` vertices is `r * Nat.choose (2 * n - r - 1) (n - 1)`. The proof is a double
count of the pairs `(w, i)` of a word `w` of length `n` with `w.sum + r = n` and an index `i < n`
such that `w.rotate i` is a forest code for `r`. The cycle lemma
`List.card_filter_isForestCode_rotate` gives `r` such indices for each word; it counts indices, not
distinct rotated words. Rotating back identifies the pairs with the pairs (forest code, index), so
each code is counted `n` times, and codes are the degree words of forests by
`List.isForestCode_iff_existsUnique`. The double count holds for words restricted by any predicate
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
  gives the number of such forests by division.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Remark 2.2, p. 5, and the marked-word argument in the
  proof of Theorem 14.5, pp. 63–64.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006):
  the cycle lemma, Lemma 6.1, and Kemperman's formula, (6.3), p. 123, which Takács derives from it
  by this double count; the coding of forests by walks, Lemma 6.3, p. 128; the
  number of plane forests of `k` trees with `n` vertices, (6.27), p. 131; and Exercise 6.2.1,
  (6.18)–(6.19), p. 129, the enumeration of plane forests by type.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, v1.0.1,
  module `BGW.Tree.ForestCycle`, theorem
  `BGW.natCast_mul_forestWeight`: an earlier Lean formalization, in a different encoding of plane
  trees, of this double count in weighted form (Kemperman's formula for forests); the proofs here
  are not adapted from it.
-/

public section

namespace List

/-- There are finitely many forest codes for `r` of length `n`. -/
theorem finite_setOf_length_eq_and_isForestCode (r n : ℕ) :
    {w : List ℕ | w.length = n ∧ w.IsForestCode r}.Finite := by
  refine (TauCeti.finite_setOf_sum_map_le_nat (s := Set.univ) (· + 1) (2 * n)
    (fun k _ ↦ k.succ_pos) ((Set.finite_le_nat (2 * n)).subset fun k hk ↦ ?_)).subset ?_
  · exact (Nat.le_succ k).trans hk.2
  · rintro w ⟨hn, hw⟩
    have := hw.sum_add_eq_length
    refine ⟨fun _ _ ↦ Set.mem_univ _, ?_⟩
    simp only [sum_map_add, map_id', map_const', sum_replicate, smul_eq_mul]
    omega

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

end TauCeti.PlaneTree

namespace TauCeti.PlaneForest

private def forestCountRotateEquiv {r n : ℕ} (P : List ℕ → Prop)
    (hP : ∀ w i, P w → P (w.rotate i)) :
    {p : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} × Fin n //
        (p.1.val.rotate p.2).IsForestCode r} ≃
      {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} × Fin n :=
  have rotate_back (l : List ℕ) (i j : ℕ) (hij : i + j = l.length) :
      (l.rotate i).rotate j = l := by
    rw [List.rotate_rotate, hij, List.rotate_length]
  { toFun := fun p ↦
      ⟨⟨p.val.1.val.rotate p.val.2, by
        refine ⟨?_, p.property, hP _ _ p.val.1.property.2.2⟩
        simpa only [List.length_rotate] using p.val.1.property.1⟩, p.val.2⟩
    invFun := fun q ↦
      ⟨⟨⟨q.1.val.rotate (n - q.2.val), by
        refine ⟨?_, ?_, hP _ _ q.1.property.2.2⟩
        · simpa only [List.length_rotate] using q.1.property.1
        · rw [List.sum_rotate, q.1.property.2.1.sum_add_eq_length, q.1.property.1]⟩, q.2⟩, by
          dsimp only
          rw [rotate_back _ _ _ ((Nat.sub_add_cancel q.2.isLt.le).trans q.1.property.1.symm)]
          exact q.1.property.2.1⟩
    left_inv := fun p ↦ by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact rotate_back _ _ _
          ((Nat.add_sub_of_le p.val.2.isLt.le).trans p.val.1.property.1.symm)
      · rfl
    right_inv := fun q ↦ by
      apply Prod.ext
      · apply Subtype.ext
        exact rotate_back _ _ _
          ((Nat.sub_add_cancel q.2.isLt.le).trans q.1.property.1.symm)
      · rfl }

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
  have hrot :
      Nat.card {p : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} × Fin n //
          (p.1.val.rotate p.2).IsForestCode r} =
        n * Nat.card {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} := by
    calc
      _ = Nat.card ({c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} × Fin n) :=
        Nat.card_congr (forestCountRotateEquiv P hP)
      _ = _ := by rw [Nat.card_prod, Nat.card_fin, Nat.mul_comm]
  have hcycle :
      Nat.card {p : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} × Fin n //
          (p.1.val.rotate p.2).IsForestCode r} =
        r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} := by
    calc
      _ = Nat.card (Σ w : {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w},
          {i : Fin n // (w.val.rotate i).IsForestCode r}) :=
        Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype _)
      _ = r * Nat.card {w : List ℕ // w.length = n ∧ w.sum + r = n ∧ P w} :=
        Nat.card_sigma_of_forall_card_eq (d := r) fun w ↦ by
          rw [← Set.coe_ofPred, Nat.card_coe_set_eq,
            Fin.ncard_setOf_val n (fun i ↦ (w.val.rotate i).IsForestCode r)]
          simpa only [← w.property.1] using
            List.card_filter_isForestCode_rotate (w.property.2.1.trans w.property.1.symm)
  have hforest :
      Nat.card {c : List ℕ // c.length = n ∧ c.IsForestCode r ∧ P c} =
        Nat.card {f : PlaneForest Unit // f.length = r ∧ f.size = n ∧ P f.degrees} := by
    have h := (bijOn_degrees r n).subset_right
      (r := {c | c.length = n ∧ c.IsForestCode r ∧ P c}) fun c hc ↦ ⟨hc.1, hc.2.1⟩
    refine (Nat.card_congr ((Equiv.subtypeEquivRight fun f ↦ ?_).trans (h.equiv _))).symm
    refine ⟨fun hf ↦ ?_, fun hf ↦ ⟨hf.1.1, hf.1.2, hf.2.2.2⟩⟩
    obtain ⟨hlen, hcode⟩ := (bijOn_degrees r n).mapsTo ⟨hf.1, hf.2.1⟩
    exact ⟨⟨hf.1, hf.2.1⟩, hlen, hcode, hf.2.2⟩
  rw [← hforest, ← hrot]
  exact hcycle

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

end Finsupp
