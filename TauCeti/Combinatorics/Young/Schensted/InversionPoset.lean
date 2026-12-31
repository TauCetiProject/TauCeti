/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Order.Layer

import Mathlib.Order.Interval.Set.Nat
import TauCeti.Combinatorics.Young.Schensted.LongestSubsequence.Basic
import TauCeti.Combinatorics.Young.Schensted.Symmetry
import TauCeti.Data.List.Sort
import TauCeti.Data.List.TakeDrop
import TauCeti.Data.Set.Graph
import TauCeti.Order.KrullDimension
import TauCeti.Order.Prod

/-!
# The inversion poset of a word and the first rows of its tableaux

A word `w` of length `n` over a linear order is drawn as the set of points `(i, w i)`, the graph
`univ.graphOn w`, in the product order: `(i, w i) < (j, w j)` when `i < j` and `w i ≤ w j`. The
chains of this ordered set are the weakly increasing subsequences of `w`. For a permutation `σ`
both coordinates are injective on the graph, so `(i, σ i) < (j, σ j)` means `i < j` and `σ i < σ j`
(`Set.InjOn.prod_lt_iff_of_injOn_snd`); this is Stanley's *inversion poset*.

The layers of the graph (`Set.heightLayer`, numbered from `0`) describe the first row of the
Robinson--Schensted tableaux. The letter `w i` enters the first row in the column `k` for which
`(i, w i)` lies in the layer `k`. Along a layer the letters decrease strictly as the position
increases (`Set.isAntichain_heightLayer`, `IsAntichain.fst_lt_fst_iff`), so the last point of a
layer carries its least letter, and this is the entry of the insertion tableau in the first row and
column `k`. For a permutation the corresponding entry of the recording tableau is the position of
the first point of the layer.

For example the layers of the permutation `2 0 1` are `{(0, 2), (1, 0)}` and `{(2, 1)}`. The last
points give the first row `0 1` of the insertion tableau, and the first points give the first row
`0 2` of the recording tableau.

## Main results

* `TauCeti.nonempty_heightLayer_graphOn_iff_exists_sublist`: the layer `k` is nonempty exactly when
  the word has a weakly increasing subsequence of length `k + 1`.
* `TauCeti.mem_heightLayer_graphOn_iff`: the layer of a point is the column in which its letter
  enters the first row.
* `TauCeti.isLeast_image_snd_heightLayer_graphOn`: the first row of the insertion tableau lists the
  least letters of the layers.
* `TauCeti.ncard_setOf_nonempty_heightLayer_graphOn`: there are as many nonempty layers as columns
  in the insertion tableau.
* `Equiv.Perm.exists_val_snd_fst_rsk_apply_eq_of_isGreatest`,
  `Equiv.Perm.exists_val_snd_snd_rsk_apply_eq_of_isLeast`: the first rows of the insertion and
  recording tableaux of a permutation, read off the last and first points of the layers.
* `TauCeti.isGreatest_ncard_setOf_nonempty_heightLayer_graphOn`,
  `Function.Injective.isGreatest_ncard_setOf_nonempty_heightLayer_graphOn`: the number of nonempty
  layers is the greatest length of a weakly increasing subsequence, and for a word with distinct
  letters that of a strictly increasing one. For a permutation `σ` the latter is
  `σ.injective.isGreatest_ncard_setOf_nonempty_heightLayer_graphOn`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.13, Lemmas 7.13.3 and 7.13.4, pp. 325--326.
* C. Defant, *Stanley's Enumerative Combinatorics formalized in Lean 4*, Axiom Math,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The file
  `EnumerativeCombinatorics/YoungTableau/InversionPoset.lean` proves Lemma 7.13.4 for matrices
  whose two-line arrays have distinct top and distinct bottom letters, as
  `rsk_fst_head_eq_invLayerList`, `rsk_snd_head_eq_invLayerList` and
  `insertionPath_head_eq_of_mem_invLayer`. It argues by induction on the array with layers defined
  by removing minimal elements. Here the layers are defined by height, the statements about the
  insertion tableau allow repeated letters, and the proofs use Schensted's theorem.
-/

public section

namespace TauCeti

open List Set

section Preorder

variable {α : Type*} [Preorder α] {n : ℕ}

/-- A point of the graph has height at least `k + 1` exactly when some point below it has height at
least `k`. -/
private theorem natCast_succ_le_height_graphOn_iff (w : Fin n → α) (i : Fin n) (k : ℕ) :
    (k + 1 : ℕ) ≤ Order.height (⟨(i, w i), by simp⟩ : univ.graphOn w) ↔
      ∃ j < i, w j ≤ w i ∧ k ≤ Order.height (⟨(j, w j), by simp⟩ : univ.graphOn w) := by
  have hlt {p q : univ.graphOn w} : p < q ↔ p.val.1 < q.val.1 ∧ p.val.2 ≤ q.val.2 :=
    fst_injOn_graph.prod_lt_iff p.property q.property
  rw [Order.natCast_succ_le_height_iff]
  simp [hlt, and_assoc]

/-- The point `(i, w i)` has height at least `k` in the graph of `w` exactly when `k` letters before
position `i` form with `w i` a weakly increasing subsequence. -/
theorem natCast_le_height_graphOn_iff (w : Fin n → α) (i : Fin n) (k : ℕ) :
    k ≤ Order.height (⟨(i, w i), by simp⟩ : univ.graphOn w) ↔
      ∃ s, s <+ (ofFn w).take i ∧ (s ++ [w i]).SortedLE ∧ s.length = k := by
  induction k generalizing i with
  | zero => simp [sortedLE_iff_pairwise]
  | succ k ih =>
    have hsorted (s : List α) (a b : α) :
        (s ++ [a] ++ [b]).SortedLE ↔ (s ++ [a]).SortedLE ∧ a ≤ b := by
      rw [sortedLE_append_singleton]
      simp
    simp only [natCast_succ_le_height_graphOn_iff, ih]
    constructor
    · rintro ⟨j, hji, hle, s, hs, hsort, rfl⟩
      refine ⟨s ++ [w j], append_singleton_sublist_iff.mpr ⟨j, by simpa using hji, by simp, ?_⟩,
        (hsorted ..).mpr ⟨hsort, hle⟩, by simp⟩
      rwa [take_take, min_eq_left (by omega)]
    · rintro ⟨t, ht, hsort, hlen⟩
      obtain ⟨s, a, rfl⟩ := (eq_nil_or_concat' t).resolve_left (by rintro rfl; simp at hlen)
      obtain ⟨j, hj, rfl, hs⟩ := append_singleton_sublist_iff.mp ht
      simp only [length_take, length_ofFn, lt_inf_iff] at hj
      rw [take_take, min_eq_left hj.1.le] at hs
      rw [hsorted] at hsort
      simp only [getElem_take, List.getElem_ofFn] at hsort
      exact ⟨⟨j, hj.2⟩, hj.1, hsort.2, s, hs, hsort.1, by simpa using hlen⟩

/-- A weakly increasing subsequence of length `k + 1` can end in the letter `a` exactly when `a` is
the letter of a point of height at least `k`. -/
private theorem exists_sublist_getLast?_iff {w : Fin n → α} {k : ℕ} {a : α} :
    (∃ s, s <+ ofFn w ∧ s.SortedLE ∧ s.length = k + 1 ∧ s.getLast? = some a) ↔
      ∃ i, w i = a ∧ k ≤ Order.height (⟨(i, w i), by simp⟩ : univ.graphOn w) := by
  simp only [natCast_le_height_graphOn_iff]
  constructor
  · rintro ⟨t, ht, hsort, hlen, hlast⟩
    obtain ⟨s, rfl⟩ := getLast?_eq_some_iff.mp hlast
    obtain ⟨i, hi, rfl, hs⟩ := append_singleton_sublist_iff.mp ht
    exact ⟨⟨i, by simpa using hi⟩, by simp, s, hs, by simpa using hsort, by simpa using hlen⟩
  · rintro ⟨i, rfl, s, hs, hsort, rfl⟩
    exact ⟨s ++ [w i], append_singleton_sublist_iff.mpr ⟨i, by simp, by simp, hs⟩, hsort, by simp,
      by simp⟩

/-- The layer `k` of the graph of a word is nonempty exactly when the word has a weakly increasing
subsequence of length `k + 1`. -/
theorem nonempty_heightLayer_graphOn_iff_exists_sublist {w : Fin n → α} {k : ℕ} :
    ((univ.graphOn w).heightLayer k).Nonempty ↔
      ∃ s, s <+ ofFn w ∧ s.SortedLE ∧ s.length = k + 1 := by
  constructor
  · rintro ⟨⟨i, a⟩, hp⟩
    obtain ⟨_, hi⟩ := mem_heightLayer_iff.mp hp
    obtain rfl : w i = a := by simpa using heightLayer_subset _ _ hp
    obtain ⟨s, hs, hsort, hlen, -⟩ := exists_sublist_getLast?_iff.mpr ⟨i, rfl, hi.ge⟩
    exact ⟨s, hs, hsort, hlen⟩
  · rintro ⟨s, hs, hsort, hlen⟩
    obtain ⟨i, -, hi⟩ := exists_sublist_getLast?_iff.mp ⟨s, hs, hsort, hlen,
      getLast?_eq_some_getLast (ne_nil_of_length_eq_add_one hlen)⟩
    obtain ⟨p, hp, -⟩ := exists_le_mem_heightLayer ((finite_univ.graphOn w).height_lt_top _) hi
    exact ⟨p, hp⟩

/-- The number of nonempty layers of the graph of a word is the greatest length of a weakly
increasing subsequence of the word. -/
theorem isGreatest_ncard_setOf_nonempty_heightLayer_graphOn (w : Fin n → α) :
    IsGreatest {m | ∃ s, s <+ ofFn w ∧ s.SortedLE ∧ s.length = m}
      {k | ((univ.graphOn w).heightLayer k).Nonempty}.ncard := by
  obtain ⟨m, hm⟩ := BddAbove.exists_isGreatest_of_nonempty
    (S := {m | ∃ s, s <+ ofFn w ∧ s.SortedLE ∧ s.length = m})
    ⟨n, by rintro _ ⟨s, hs, -, rfl⟩; simpa using hs.length_le⟩ ⟨0, [], by simp [sortedLE_nil]⟩
  suffices h : {k | ((univ.graphOn w).heightLayer k).Nonempty} = Iio m by
    rwa [h, ncard_Iio_nat]
  ext k
  rw [mem_ofPred_eq, nonempty_heightLayer_graphOn_iff_exists_sublist, mem_Iio]
  refine ⟨fun h => hm.2 h, fun hk => ?_⟩
  obtain ⟨s, hs, hsort, rfl⟩ := hm.1
  exact ⟨s.take (k + 1), (take_sublist _ _).trans hs,
    hsort.pairwise.take.sortedLE, by simpa using hk⟩

end Preorder

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The height of the point `(i, w i)` in the graph of `w` is the number of entries at most `w i` in
the first row of the insertion tableau of the letters before position `i`. By
`TauCeti.headD_robinsonSchensted_append_singleton_fst` this is the column in which `w i` enters the
first row. -/
theorem height_graphOn_eq_countP (w : Fin n → α) (i : Fin n) :
    Order.height (⟨(i, w i), by simp⟩ : univ.graphOn w) =
      ((robinsonSchensted ((ofFn w).take i)).1.headD []).countP (· ≤ w i) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    ((finite_univ.graphOn w).height_lt_top ⟨(i, w i), by simp⟩).ne
  have hset (k : ℕ) := natCast_le_height_graphOn_iff w i k
  rw [← hm] at hset ⊢
  have hgreatest := isGreatest_countP_headD_robinsonSchensted_fst ((ofFn w).take i) (w i)
  simp only [← hset, Nat.cast_le] at hgreatest
  exact_mod_cast isGreatest_Iic.unique hgreatest

/-- The point `(i, w i)` lies in the layer `k` exactly when `w i` enters the first row of the
insertion tableau in column `k`, that is, when exactly `k` entries of the first row for the letters
before position `i` are at most `w i`. -/
theorem mem_heightLayer_graphOn_iff {w : Fin n → α} {i : Fin n} {k : ℕ} :
    (i, w i) ∈ (univ.graphOn w).heightLayer k ↔
      ((robinsonSchensted ((ofFn w).take i)).1.headD []).countP (· ≤ w i) = k := by
  rw [← ENat.natCast_inj, ← height_graphOn_eq_countP, ← coe_mem_heightLayer_iff]

/-- **The first row of the insertion tableau through the layers**: its entry in column `k` is the
least letter of the layer `k` of the graph of the word. -/
theorem isLeast_image_snd_heightLayer_graphOn (w : Fin n → α) {k : ℕ}
    (hk : k < ((robinsonSchensted (ofFn w)).1.headD []).length) :
    IsLeast (Prod.snd '' (univ.graphOn w).heightLayer k)
      ((robinsonSchensted (ofFn w)).1.headD [])[k] := by
  have h := isLeast_getElem_headD_robinsonSchensted_fst (ofFn w) k hk
  simp only [exists_sublist_getLast?_iff] at h
  obtain ⟨⟨i, hi, hki⟩, hlower⟩ := h
  have hle : ∀ p ∈ (univ.graphOn w).heightLayer k,
      ((robinsonSchensted (ofFn w)).1.headD [])[k] ≤ p.2 := by
    rintro ⟨j, a⟩ hp
    obtain rfl : w j = a := by simpa using heightLayer_subset _ _ hp
    exact hlower ⟨j, rfl, (mem_heightLayer_iff.mp hp).choose_spec.ge⟩
  obtain ⟨p, hp, hpi⟩ := exists_le_mem_heightLayer
    ((finite_univ.graphOn w).height_lt_top _) hki
  exact ⟨⟨p, hp, (hpi.2.trans hi.le).antisymm (hle p hp)⟩, forall_mem_image.mpr hle⟩

/-- The layer `k` is nonempty exactly when the first row of the insertion tableau has a column
`k`. -/
theorem nonempty_heightLayer_graphOn_iff {w : Fin n → α} {k : ℕ} :
    ((univ.graphOn w).heightLayer k).Nonempty ↔
      k < ((robinsonSchensted (ofFn w)).1.headD []).length := by
  rw [nonempty_heightLayer_graphOn_iff_exists_sublist,
    exists_sortedLE_sublist_length_iff_le_length_headD_robinsonSchensted_fst, Nat.add_one_le_iff]

/-- The number of nonempty layers of the graph of a word is the length of the first row of its
insertion tableau. By `TauCeti.isGreatest_ncard_setOf_nonempty_heightLayer_graphOn` this is the
greatest length of a weakly increasing subsequence. -/
theorem ncard_setOf_nonempty_heightLayer_graphOn (w : Fin n → α) :
    {k | ((univ.graphOn w).heightLayer k).Nonempty}.ncard =
      ((robinsonSchensted (ofFn w)).1.headD []).length := by
  simp only [nonempty_heightLayer_graphOn_iff]
  exact ncard_Iio_nat _

end TauCeti

open List Set TauCeti

/-- The number of nonempty layers of the graph of a word with distinct letters in a partial order is
the greatest length of a strictly increasing subsequence of the word. For a permutation `σ` apply
this to `σ.injective`. -/
theorem Function.Injective.isGreatest_ncard_setOf_nonempty_heightLayer_graphOn {α : Type*}
    [PartialOrder α] {n : ℕ} {w : Fin n → α} (hw : Function.Injective w) :
    IsGreatest {m | ∃ s, s <+ ofFn w ∧ s.SortedLT ∧ s.length = m}
      {k | ((univ.graphOn w).heightLayer k).Nonempty}.ncard := by
  have hset : {m | ∃ s, s <+ ofFn w ∧ s.SortedLT ∧ s.length = m} =
      {m | ∃ s, s <+ ofFn w ∧ s.SortedLE ∧ s.length = m} :=
    Set.ext fun m => exists_congr fun s => and_congr_right fun hs => and_congr_left' <|
      ((nodup_ofFn.mpr hw).sublist hs).sortedLT_iff_sortedLE
  exact hset ▸ TauCeti.isGreatest_ncard_setOf_nonempty_heightLayer_graphOn w

namespace Equiv.Perm

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ}

/-- The layer `k` of the graph of a permutation is nonempty exactly when the first row of its
Robinson--Schensted shape has a column `k`. -/
theorem nonempty_heightLayer_graphOn_iff_lt_rowLen :
    ((univ.graphOn σ).heightLayer k).Nonempty ↔
      k < (YoungDiagram.ofPartition (rsk n σ).1).rowLen 0 := by
  rw [nonempty_heightLayer_graphOn_iff, ← YoungDiagram.getD_rowLens, rowLens_ofPartition_rsk_apply]
  cases (robinsonSchensted (ofFn σ)).1 <;> simp

/-- If `j` is the least letter of the layer `k` of a permutation, it is the entry of the insertion
tableau in the first row and column `k`. -/
private theorem exists_val_snd_fst_rsk_apply_eq_of_isLeast {j : Fin n}
    (hj : IsLeast (Prod.snd '' (univ.graphOn σ).heightLayer k) j) :
    ∃ hk : (0, k) ∈ (YoungDiagram.ofPartition (rsk n σ).1).cells,
      ((rsk n σ).2.1 ⟨(0, k), hk⟩ : ℕ) = j := by
  have hne := hj.nonempty.of_image
  have hk : (0, k) ∈ (YoungDiagram.ofPartition (rsk n σ).1).cells :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (σ.nonempty_heightLayer_graphOn_iff_lt_rowLen.mp hne)
  refine ⟨hk, ?_⟩
  have hlen := nonempty_heightLayer_graphOn_iff.mp hne
  have hrow := (isLeast_image_snd_heightLayer_graphOn σ hlen).unique hj
  have hget {m : ℕ} (rows : List (List (Fin m))) :
      ((rows.map (map Fin.val)).headD [])[k]? = (rows.headD [])[k]?.map Fin.val := by
    rw [← getElem?_map, ← headD_map (f := map Fin.val), map_nil]
  have hmap := congrArg (fun rows => (rows.headD [])[k]?) σ.map_val_toRows_rsk_apply
  simp only [hget, getElem?_eq_getElem hlen, hrow] at hmap
  have hcell := (rsk n σ).2.1.getElem?_getD_getElem?_toRows ⟨(0, k), hk⟩
  rw [← head?_eq_getElem?, ← headD_eq_head?_getD] at hcell
  rw [hcell] at hmap
  simpa using hmap

/-- **The first row of the insertion tableau of a permutation**: if `(i, σ i)` is the last point of
the layer `k`, then the entry in the first row and column `k` is `σ i`. -/
theorem exists_val_snd_fst_rsk_apply_eq_of_isGreatest {i : Fin n}
    (hi : IsGreatest (Prod.fst '' (univ.graphOn σ).heightLayer k) i) :
    ∃ hk : (0, k) ∈ (YoungDiagram.ofPartition (rsk n σ).1).cells,
      ((rsk n σ).2.1 ⟨(0, k), hk⟩ : ℕ) = σ i := by
  obtain ⟨⟨⟨i, a⟩, hp, rfl⟩, -⟩ := id hi
  obtain rfl : σ i = a := by simpa using heightLayer_subset _ _ hp
  exact σ.exists_val_snd_fst_rsk_apply_eq_of_isLeast
    (((isAntichain_heightLayer _ k).isGreatest_image_fst_iff hp).mp hi)

/-- **The first row of the recording tableau of a permutation**: if `(i, σ i)` is the first point of
the layer `k`, then the entry in the first row and column `k` is `i`. -/
theorem exists_val_snd_snd_rsk_apply_eq_of_isLeast {i : Fin n}
    (hi : IsLeast (Prod.fst '' (univ.graphOn σ).heightLayer k) i) :
    ∃ hk : (0, k) ∈ (YoungDiagram.ofPartition (rsk n σ).1).cells,
      ((rsk n σ).2.2 ⟨(0, k), hk⟩ : ℕ) = i := by
  have h := exists_val_snd_fst_rsk_apply_eq_of_isLeast σ⁻¹ (k := k) (j := i) (by
    rw [Equiv.Perm.inv_def, ← Equiv.image_swap_graphOn_univ, heightLayer_image_swap]
    simpa only [image_image, Prod.snd_swap] using hi)
  rwa [rsk_inv] at h

end Equiv.Perm
