/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Lattice.Nat

/-!
# Largest unions of chains of positions in a list

For a relation `r` on the entries of a list `w`, an *`r`-chain* of `w` is a set of positions of `w`
such that `r` relates the entry at each of them to the entry at each later one. The number
`w.maxUnionLength r k` is the largest size of a union of `k` such chains. For a word over an ordered
alphabet and `r = (≤)` or `r = (>)` these are the Greene invariants `I_k` and `D_k` of the word: the
largest sizes of a union of `k` weakly increasing, or of `k` strictly decreasing, subsequences.

Whether `m` positions can be covered by `k` chains is a statement about colorings: give each covered
position one of the `k` chains containing it as its color, and leave the other positions uncolored.
The resulting criterion `List.le_maxUnionLength_iff` is about a list of colored entries, so it can
be used with the library's lemmas on `List.Pairwise`, `List.append` and `List.reverse`, without
arithmetic on positions.

## Main definitions

* `List.maxUnionLength`: the largest size of a union of `k` chains of positions.

## Main statements

* `List.card_biUnion_le_maxUnionLength`, `List.exists_card_biUnion_eq_maxUnionLength`: the defining
  property of the maximum.
* `List.le_maxUnionLength_iff`, `List.maxUnionLength_le_iff`: the criteria by colorings for lower
  and for upper bounds.
* `List.le_maxUnionLength_one_iff`: a single chain is a sublist on which `r` holds pairwise.
* `List.maxUnionLength_append_le`, `List.maxUnionLength_flatten_le`,
  `List.add_le_maxUnionLength_append`: the bounds for a concatenation.
* `List.maxUnionLength_flatten_eq_length`, `List.Pairwise.maxUnionLength_eq_min`: the values for a
  concatenation of at most `k` chains, and for a list that meets every chain at most once.
* `List.Sublist.maxUnionLength_le`, `List.maxUnionLength_map`, `List.maxUnionLength_reverse`: the
  behavior under passing to a sublist, relabeling the entries, and reversal.

## References

* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254–265.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Section A1.1.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. `List.maxUnionLength` generalizes
  `EnumerativeCombinatorics.maxIncUnionLength` and `EnumerativeCombinatorics.maxDecUnionLength`,
  in `EnumerativeCombinatorics/Definitions.lean`, from strictly increasing and strictly decreasing
  subsequences to an arbitrary relation. In
  `EnumerativeCombinatorics/YoungTableau/GreeneTheorem.lean`,
  `List.card_biUnion_le_maxUnionLength`, `List.exists_card_biUnion_eq_maxUnionLength` and
  `List.maxUnionLength_le_of_orderEmbedding` follow `card_biUnion_le_maxIncUnionLength`,
  `exists_card_biUnion_eq_maxIncUnionLength` and `maxIncUnionLength_le_of_embedding`. In
  `EnumerativeCombinatorics/YoungTableau/Knuth/GreeneInvariants.lean`,
  `List.maxUnionLength_zero`, `List.maxUnionLength_map` and `List.maxUnionLength_reverse` follow
  `maxIncUnionLength_zero`, `maxDecUnionLength_comp_strictMono` and
  `maxDecUnionLength_get_eq_reverse`.
-/

public section

namespace List

open Finset

variable {α β : Type*} {r : α → α → Prop} {w : List α} {k m : ℕ}

/-- The largest size of a union of `k` sets of positions of the list `w`, on each of which `r`
relates every entry of `w` to every later one. -/
noncomputable def maxUnionLength (r : α → α → Prop) (w : List α) (k : ℕ) : ℕ :=
  sSup {m | ∃ S : Fin k → Finset (Fin w.length),
    (∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p < q → r w[p] w[q]) ∧ #(univ.biUnion S) = m}

/-- The defining equation of `List.maxUnionLength`, as a supremum over the unions of `k` chains of
positions. -/
theorem maxUnionLength_def (r : α → α → Prop) (w : List α) (k : ℕ) :
    w.maxUnionLength r k = sSup {m | ∃ S : Fin k → Finset (Fin w.length),
      (∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p < q → r w[p] w[q]) ∧ #(univ.biUnion S) = m} :=
  (rfl)

private theorem bddAbove_maxUnionLength (r : α → α → Prop) (w : List α) (k : ℕ) :
    BddAbove {m | ∃ S : Fin k → Finset (Fin w.length),
      (∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p < q → r w[p] w[q]) ∧ #(univ.biUnion S) = m} :=
  ⟨w.length, by rintro _ ⟨S, -, rfl⟩; exact card_finset_fin_le _⟩

/-- A union of `k` chains of positions of `w` has at most `w.maxUnionLength r k` elements. -/
theorem card_biUnion_le_maxUnionLength {S : Fin k → Finset (Fin w.length)}
    (hS : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p < q → r w[p] w[q]) :
    #(univ.biUnion S) ≤ w.maxUnionLength r k :=
  le_csSup (bddAbove_maxUnionLength r w k) ⟨S, hS, rfl⟩

/-- Some union of `k` chains of positions of `w` has `w.maxUnionLength r k` elements. -/
theorem exists_card_biUnion_eq_maxUnionLength (r : α → α → Prop) (w : List α) (k : ℕ) :
    ∃ S : Fin k → Finset (Fin w.length),
      (∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p < q → r w[p] w[q]) ∧
        #(univ.biUnion S) = w.maxUnionLength r k := by
  refine Nat.sSup_mem ?_ (bddAbove_maxUnionLength r w k)
  exact ⟨_, fun _ => ∅, by simp, rfl⟩

/-- If the positions of `w` embed in those of `w'`, in the same order and carrying entries related
by `r` to entries related by `r'`, then `w'` has unions of `k` chains at least as large as `w`. -/
theorem maxUnionLength_le_of_orderEmbedding {r' : β → β → Prop} {w' : List β}
    (f : Fin w.length ↪o Fin w'.length)
    (hf : ∀ p q, p < q → r w[p] w[q] → r' w'[f p] w'[f q]) (k : ℕ) :
    w.maxUnionLength r k ≤ w'.maxUnionLength r' k := by
  obtain ⟨S, hS, hcard⟩ := exists_card_biUnion_eq_maxUnionLength r w k
  rw [← hcard, ← card_image_of_injective _ f.injective, biUnion_image]
  refine card_biUnion_le_maxUnionLength fun i => ?_
  simp only [forall_mem_image]
  exact fun p hp q hq hpq => hf p q (f.lt_iff_lt.mp hpq) (hS i p hp q hq (f.lt_iff_lt.mp hpq))

/-- A weaker relation has at least as large unions of `k` chains. -/
theorem maxUnionLength_le_of_imp {r' : α → α → Prop} (h : ∀ a b, r a b → r' a b) (w : List α)
    (k : ℕ) : w.maxUnionLength r k ≤ w.maxUnionLength r' k :=
  maxUnionLength_le_of_orderEmbedding (RelEmbedding.refl _) (fun _ _ _ => h _ _) k

/-- A sublist has no larger unions of `k` chains. -/
theorem Sublist.maxUnionLength_le {w' : List α} (h : w' <+ w) (r : α → α → Prop) (k : ℕ) :
    w'.maxUnionLength r k ≤ w.maxUnionLength r k := by
  obtain ⟨f, hf⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  have hf (p : Fin w'.length) : w'[p] = w[f p] := by
    simpa only [get_eq_getElem, Fin.getElem_fin] using hf p
  exact maxUnionLength_le_of_orderEmbedding f (fun p q _ hpq => by rwa [← hf, ← hf]) k

/-- Relabeling the entries of a list along `f` pulls the relation back along `f`. -/
@[simp]
theorem maxUnionLength_map (r : β → β → Prop) (f : α → β) (w : List α) (k : ℕ) :
    (w.map f).maxUnionLength r k = w.maxUnionLength (fun a b => r (f a) (f b)) k :=
  le_antisymm
    (maxUnionLength_le_of_orderEmbedding (Fin.castOrderIso (length_map f)).toOrderEmbedding
      (by simp) k)
    (maxUnionLength_le_of_orderEmbedding (Fin.castOrderIso (length_map f).symm).toOrderEmbedding
      (by simp) k)

/-- **Unions of chains as colorings**: there are `k` chains of positions of `w` whose union has at
least `m` elements if and only if at least `m` entries of `w` can be colored with `k` colors so that
`r` relates every colored entry to every later entry of the same color. An uncolored entry carries
`none`. -/
theorem le_maxUnionLength_iff :
    m ≤ w.maxUnionLength r k ↔ ∃ l : List (α × Option (Fin k)), l.map Prod.fst = w ∧
      l.Pairwise (fun a b => a.2.isSome → a.2 = b.2 → r a.1 b.1) ∧ m ≤ l.countP (·.2.isSome) := by
  constructor
  · intro hm
    obtain ⟨S, hS, hcard⟩ := exists_card_biUnion_eq_maxUnionLength r w k
    let c (p : Fin w.length) : Option (Fin k) := Fin.find? (p ∈ S ·)
    have hcS (p i) (h : c p = some i) : p ∈ S i :=
      of_decide_eq_true (Fin.eq_true_of_find?_eq_some h)
    have hc (p) : (c p).isSome ↔ p ∈ univ.biUnion S := by simp [c]
    refine ⟨ofFn fun p => (w[p], c p), by simp [map_ofFn, Function.comp_def], ?_, ?_⟩
    · refine pairwise_ofFn.mpr fun p q hpq hp hcpq => ?_
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp
      exact hS i p (hcS p i hi) q (hcS q i (hcpq.symm.trans hi)) hpq
    · simp_rw [countP_ofFn, hc, filter_univ_mem, hcard, hm]
  · rintro ⟨l, rfl, hl, hm⟩
    rw [← ofFn_getElem (xs := l), countP_ofFn] at hm
    rw [maxUnionLength_map]
    refine hm.trans (le_of_eq_of_le ?_ (card_biUnion_le_maxUnionLength
      (S := fun i => {p | l[p].2 = some i}) fun i p hp q hq hpq => ?_))
    · exact congrArg card (by ext p; simp [Option.isSome_iff_exists])
    · simp only [mem_filter_univ] at hp hq
      exact pairwise_iff_getElem.mp hl p q _ _ hpq (Option.isSome_of_eq_some hp) (hp.trans hq.symm)

/-- **Upper bounds by colorings**: every union of `k` chains of positions of `w` has at most `n`
elements if and only if at most `n` entries are colored in every coloring of entries of `w` with `k`
colors for which `r` relates every colored entry to every later entry of the same color. -/
theorem maxUnionLength_le_iff {n : ℕ} :
    w.maxUnionLength r k ≤ n ↔ ∀ l : List (α × Option (Fin k)), l.map Prod.fst = w →
      l.Pairwise (fun a b => a.2.isSome → a.2 = b.2 → r a.1 b.1) → l.countP (·.2.isSome) ≤ n := by
  refine ⟨fun h l hlw hl => (le_maxUnionLength_iff.mpr ⟨l, hlw, hl, le_rfl⟩).trans h, fun h => ?_⟩
  obtain ⟨l, hlw, hl, hm⟩ := le_maxUnionLength_iff.mp (le_refl (w.maxUnionLength r k))
  exact hm.trans (h l hlw hl)

/-- There are at most as many covered positions as there are entries. -/
theorem maxUnionLength_le_length (r : α → α → Prop) (w : List α) (k : ℕ) :
    w.maxUnionLength r k ≤ w.length := by
  refine maxUnionLength_le_iff.mpr ?_
  rintro l rfl -
  exact countP_le_length.trans_eq (length_map _).symm

/-- The empty list has no positions to cover. -/
@[simp]
theorem maxUnionLength_nil (r : α → α → Prop) (k : ℕ) : ([] : List α).maxUnionLength r k = 0 :=
  Nat.le_zero.mp (maxUnionLength_le_length r [] k)

/-- A union of zero chains is empty. -/
@[simp]
theorem maxUnionLength_zero (r : α → α → Prop) (w : List α) : w.maxUnionLength r 0 = 0 := by
  obtain ⟨S, -, hS⟩ := exists_card_biUnion_eq_maxUnionLength r w 0
  simpa using hS.symm

/-- More chains cover at least as many positions. -/
theorem monotone_maxUnionLength (r : α → α → Prop) (w : List α) :
    Monotone (w.maxUnionLength r) := by
  refine fun k k' hk => maxUnionLength_le_iff.mpr fun l hlw hl => ?_
  refine le_maxUnionLength_iff.mpr ⟨l.map (Prod.map id (Option.map (Fin.castLE hk))),
    by simpa [Function.comp_def] using hlw, ?_, by simp [countP_map, Function.comp_def]⟩
  refine pairwise_map.mpr (hl.imp fun h ha hab => h (by simpa using ha) ?_)
  exact Option.map_injective (Fin.castLE_injective hk) hab

/-- The chains of the reversed list are those of the list for the converse relation. -/
@[simp]
theorem maxUnionLength_reverse (r : α → α → Prop) (w : List α) (k : ℕ) :
    w.reverse.maxUnionLength r k = w.maxUnionLength (fun a b => r b a) k := by
  have key (r : α → α → Prop) (w : List α) :
      w.maxUnionLength (fun a b => r b a) k ≤ w.reverse.maxUnionLength r k := by
    refine maxUnionLength_le_iff.mpr ?_
    rintro l rfl hl
    exact le_maxUnionLength_iff.mpr ⟨l.reverse, map_reverse,
      pairwise_reverse.mpr (hl.imp fun h hb hba => h (by rwa [← hba]) hba.symm), by simp⟩
  exact le_antisymm (by simpa using key (fun a b => r b a) w.reverse) (key r w)

/-- A list on which `r` holds pairwise is a single chain. -/
theorem Pairwise.maxUnionLength_eq_length (h : w.Pairwise r) (hk : k ≠ 0) :
    w.maxUnionLength r k = w.length := by
  have : NeZero k := ⟨hk⟩
  refine le_antisymm (maxUnionLength_le_length r w k) (le_maxUnionLength_iff.mpr
    ⟨w.map (·, some 0), by simp [Function.comp_def], pairwise_map.mpr (h.imp fun h _ _ => h), ?_⟩)
  simp [countP_map, Function.comp_def]

/-- At most as many positions are covered in a concatenation as in its two parts together. -/
theorem maxUnionLength_append_le (r : α → α → Prop) (u v : List α) (k : ℕ) :
    (u ++ v).maxUnionLength r k ≤ u.maxUnionLength r k + v.maxUnionLength r k := by
  refine maxUnionLength_le_iff.mpr fun l hlw hl => ?_
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := map_eq_append_iff.mp hlw
  obtain ⟨hl₁, hl₂, -⟩ := pairwise_append.mp hl
  rw [countP_append]
  exact Nat.add_le_add (maxUnionLength_le_iff.mp le_rfl l₁ h₁ hl₁)
    (maxUnionLength_le_iff.mp le_rfl l₂ h₂ hl₂)

/-- At most as many positions are covered in a concatenation of lists as in these lists together. -/
theorem maxUnionLength_flatten_le (r : α → α → Prop) (L : List (List α)) (k : ℕ) :
    L.flatten.maxUnionLength r k ≤ (L.map (·.maxUnionLength r k)).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [flatten_cons, map_cons, sum_cons]
    exact (maxUnionLength_append_le r l _ k).trans (Nat.add_le_add_left ih _)

/-- As many positions as `k` chains cover in `u` and `k'` chains cover in `v` can be covered
together by `k + k'` chains in `u ++ v`. -/
theorem add_le_maxUnionLength_append (r : α → α → Prop) (u v : List α) (k k' : ℕ) :
    u.maxUnionLength r k + v.maxUnionLength r k' ≤ (u ++ v).maxUnionLength r (k + k') := by
  obtain ⟨l₁, rfl, hl₁, hm₁⟩ := le_maxUnionLength_iff.mp (le_refl (u.maxUnionLength r k))
  obtain ⟨l₂, rfl, hl₂, hm₂⟩ := le_maxUnionLength_iff.mp (le_refl (v.maxUnionLength r k'))
  -- The colors of the second part are shifted past those of the first part.
  refine le_maxUnionLength_iff.mpr
    ⟨l₁.map (Prod.map id (Option.map (Fin.castAdd k'))) ++
      l₂.map (Prod.map id (Option.map (Fin.natAdd k))), by simp [Function.comp_def], ?_,
      by simpa [countP_map, Function.comp_def] using Nat.add_le_add hm₁ hm₂⟩
  refine pairwise_append.mpr ⟨pairwise_map.mpr (hl₁.imp fun h ha hab => h (by simpa using ha)
      (Option.map_injective (Fin.castAdd_injective k k') hab)),
    pairwise_map.mpr (hl₂.imp fun h ha hab => h (by simpa using ha)
      (Option.map_injective (Fin.natAdd_injective k' k) hab)), ?_⟩
  simp only [mem_map]
  rintro _ ⟨⟨a, _ | i⟩, -, rfl⟩ _ ⟨⟨b, _ | j⟩, -, rfl⟩ <;> grind

/-- **Blocks that are chains**: `k` chains cover a concatenation of at most `k` lists on each of
which `r` holds pairwise. -/
theorem maxUnionLength_flatten_eq_length {L : List (List α)} (h : ∀ l ∈ L, l.Pairwise r)
    (hk : L.length ≤ k) : L.flatten.maxUnionLength r k = L.flatten.length := by
  refine le_antisymm (maxUnionLength_le_length r _ k)
    (le_trans ?_ (monotone_maxUnionLength r _ hk))
  clear hk
  induction L with
  | nil => simp
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := forall_mem_cons.mp h
    rw [flatten_cons, length_append, length_cons, Nat.add_comm L.length,
      ← hl.maxUnionLength_eq_length one_ne_zero]
    exact (Nat.add_le_add_left (ih hL) _).trans (add_le_maxUnionLength_append r _ _ _ _)

/-- If `r` relates no entry of `w` to a later one, then a chain has at most one position, so `k`
chains cover `k` positions, or all of them if there are fewer. -/
theorem Pairwise.maxUnionLength_eq_min (h : w.Pairwise fun a b => ¬ r a b) (k : ℕ) :
    w.maxUnionLength r k = min k w.length := by
  refine le_antisymm (le_min (maxUnionLength_le_iff.mpr ?_) (maxUnionLength_le_length r w k)) ?_
  · rintro l rfl hl
    -- The colored entries have distinct colors.
    have hnodup : (l.filterMap Prod.snd).Nodup := by
      refine pairwise_filterMap.mpr ((hl.and (pairwise_map.mp h)).imp ?_)
      rintro ⟨a, _⟩ ⟨b, _⟩ ⟨hab, hr⟩ i rfl _ rfl rfl
      exact hr (hab rfl rfl)
    simpa [length_filterMap_eq_countP] using hnodup.length_le_card
  · -- Each of the first `k` positions is a chain.
    have hsingle : (w.take k).maxUnionLength r k = (w.take k).length := by
      simpa only [← flatMap_def, flatMap_singleton'] using maxUnionLength_flatten_eq_length
        (r := r) (k := k) (L := (w.take k).map ([·]))
        (forall_mem_map.mpr fun _ _ => pairwise_singleton _ _) (by simp)
    rw [← length_take, ← hsingle]
    exact (take_sublist k w).maxUnionLength_le r k

/-- **One chain is a sublist**: `r` has a chain of at least `m` positions of `w` if and only if `w`
has a sublist of length `m` on which `r` holds pairwise. -/
theorem le_maxUnionLength_one_iff :
    m ≤ w.maxUnionLength r 1 ↔ ∃ s, s <+ w ∧ s.Pairwise r ∧ s.length = m := by
  constructor
  · intro hm
    obtain ⟨l, rfl, hl, hm⟩ := le_maxUnionLength_iff.mp hm
    refine ⟨((l.filter (·.2.isSome)).map Prod.fst).take m,
      (take_sublist _ _).trans (filter_sublist.map _), ?_,
      by simpa [countP_eq_length_filter] using hm⟩
    refine (pairwise_map.mpr (pairwise_filter.mpr (hl.imp fun h ha hb => h ha ?_))).take
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hb
    rw [hi, hj, Subsingleton.elim i j]
  · rintro ⟨s, hs, hsr, rfl⟩
    exact (hsr.maxUnionLength_eq_length one_ne_zero).ge.trans (hs.maxUnionLength_le r 1)

/-- In a list without repeated entries over a partial order, the largest union of `k` weakly
increasing subsequences has the same length as the largest union of `k` strictly increasing
subsequences. -/
theorem Nodup.maxUnionLength_le_eq_maxUnionLength_lt [PartialOrder α] (hw : w.Nodup) (k : ℕ) :
    w.maxUnionLength (· ≤ ·) k = w.maxUnionLength (· < ·) k := by
  refine eq_of_forall_le_iff fun m => ?_
  simp only [le_maxUnionLength_iff]
  constructor
  · rintro ⟨l, rfl, hl, hm⟩
    refine ⟨l, rfl, (hl.and (pairwise_map.mp hw)).imp ?_, hm⟩
    rintro a b ⟨hab, hne⟩ ha he
    exact lt_of_le_of_ne (hab ha he) hne
  · rintro ⟨l, rfl, hl, hm⟩
    exact ⟨l, rfl, hl.imp fun hab ha he => (hab ha he).le, hm⟩

end List
