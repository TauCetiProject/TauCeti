/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
import TauCeti.Combinatorics.Young.PPartition
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# Recording words of skew tableaux

The Robinson--Schensted correspondence sends the Knuth reading word of a skew semistandard tableau
`T` to its insertion tableau, which is the rectification of `T`, and to its recording word. This
file is about the recording word. Two words with the same recording word are also called **dually
equivalent**.

**The reading words of the tableaux of a skew shape are closed under dual equivalence**: a word with
the recording word of a reading word of a tableau of shape `outer / inner` is itself the reading
word of a tableau of this shape
(`TauCeti.SkewSemistandardYoungTableau.exists_knuthReadingWord_eq_of_robinsonSchensted_snd_eq`). So
the shape `outer / inner` determines a set of recording words, and for every semistandard tableau
`U` of straight shape `ν` the tableaux of shape `outer / inner` with rectification `U` correspond to
the recording words of shape `ν` in this set
(`TauCeti.SkewSemistandardYoungTableau.bijOn_robinsonSchensted_snd`). In particular **their number
does not depend on `U`**, but only on `ν`
(`TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_rectify`).

For example, the tableaux of shape `(2, 1) / (1)` have the words `a b` with arbitrary letters. The
word `1 0` rectifies to the column with entries `0` and `1`, the word `2 0` to the column with
entries `0` and `2`, and both have the recording word `0 1`.

The proof passes to the word that lists the cells of the shape by increasing entry, cells with equal
entries in reading order. A filling is a semistandard tableau, that is, a P-partition of the cells
for the bottom-up labelling, exactly when this word lists every cell after the cells weakly above
and to the left of it. By the symmetry of the
Robinson--Schensted--Knuth correspondence, fillings with the same recording word give words of cells
that are Knuth equivalent for the reading order. A Knuth relation exchanges two cells next to a cell
that lies between them in reading order. In a word that lists every cell of the shape after the
cells weakly above and to the left of it, that is, in a linear extension of the componentwise order,
two such cells are not comparable, so the exchange gives a linear extension again.

## Main results

* `TauCeti.SkewSemistandardYoungTableau.exists_knuthReadingWord_eq_of_robinsonSchensted_snd_eq`: the
  reading words of the tableaux of a skew shape are closed under dual equivalence.
* `TauCeti.SkewSemistandardYoungTableau.bijOn_robinsonSchensted_snd`: the tableaux of a skew shape
  with a given rectification correspond to recording words.
* `TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_rectify`: the number of tableaux
  of a skew shape with a given rectification depends only on the shape of the rectification.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 5.1.
* M. A. A. van Leeuwen, *The Littlewood--Richardson rule, and related combinatorics*, in:
  Interaction of Combinatorics and Representation Theory, MSJ Memoirs 11 (2001), 95--145,
  Corollary 2.5.3.
* M. D. Haiman, *Dual equivalence with applications, including a conjecture of Proctor*, Discrete
  Math. 99 (1992), 79--113.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The closure under dual equivalence follows
  `EnumerativeCombinatorics.exists_readingWord_eq_oneLineWord_of_rsk_snd_eq` and its lemma
  `EnumerativeCombinatorics.not_readsBetween` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`. There the
  tableaux are standard, and the Knuth relations act on inverse permutations, which are the words of
  cells of this file. `TauCeti.SkewSemistandardYoungTableau.natCard_rectify_eq_natCard_rectify`
  corresponds to `EnumerativeCombinatorics.card_rectify_eq_card_rectify` in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/JdtGrowthCount.lean`, which is proved
  there for standard tableaux with growth diagrams.
-/

public section

namespace TauCeti

open List YoungDiagram
open Prod (bottomUpLabel bottomUpLabel_le_bottomUpLabel_iff bottomUpLabel_lt_bottomUpLabel_iff
  bottomUpLabel_lt_of_lt bottomUpLabel_lt_of_row)

/-! ### Knuth relations between lists of cells -/

/-- Let a list contain with two cells all cells between them for the product order, and let it list
no cell after a cell weakly below and to the right of it. If three consecutive cells of the list are
`x`, `y` and `z` in some order, with `y` first or last, and `y` lies between `x` and `z` in reading
order, then `x` and `z` are not comparable. -/
private theorem not_le_and_not_le_of_pairwise {u v m : List (ℕ × ℕ)} {x y z : ℕ × ℕ}
    (hxy : bottomUpLabel x ≤ bottomUpLabel y) (hyz : bottomUpLabel y ≤ bottomUpLabel z)
    (hm : m ∈ [[x, z, y], [z, x, y], [y, x, z], [y, z, x]])
    (hconv : {c | c ∈ u ++ m ++ v}.OrdConnected)
    (h : (u ++ m ++ v).Pairwise fun a b => ¬ b ≤ a) : ¬ x ≤ z ∧ ¬ z ≤ x := by
  obtain ⟨⟨hxm, hym, hzm⟩, hm', hy⟩ : (x ∈ m ∧ y ∈ m ∧ z ∈ m) ∧
      (∀ w ∈ m, w = x ∨ w = y ∨ w = z) ∧ (m.Pairwise (fun a b => ¬ b ≤ a) →
        x ≠ z ∧ (¬ y ≤ x ∧ ¬ y ≤ z ∨ ¬ x ≤ y ∧ ¬ z ≤ y)) := by
    simp only [mem_cons, not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> grind
  obtain ⟨⟨-, hmp, hu⟩, -, hv⟩ := by simpa only [pairwise_append] using h
  -- A cell of the list between two of the three cells is one of them, or it is listed before all of
  -- them, or after all of them.
  have key {a b : ℕ × ℕ} (ha : a ∈ m) (hb : b ∈ m) (w : ℕ × ℕ) (haw : a ≤ w) (hwb : w ≤ b) :
      w = x ∨ w = y ∨ w = z := by
    have hw : w ∈ u ++ m ++ v :=
      hconv.out (mem_append_left v (mem_append_right u ha))
        (mem_append_left v (mem_append_right u hb)) ⟨haw, hwb⟩
    rw [mem_append, mem_append] at hw
    obtain (hw | hw) | hw := hw
    · exact absurd haw (hu w hw a ha)
    · exact hm' w hw
    · exact absurd hwb (hv b (mem_append_right u hb) w hw)
  obtain ⟨hxz, hy⟩ := hy hmp
  have h₁ := key hzm hxm (z.1 + 1, z.2)
  have h₂ := key hzm hym (z.1, z.2 + 1)
  have h₃ := key hym hxm (z.1 + 1, y.2)
  rw [bottomUpLabel_le_bottomUpLabel_iff] at hxy hyz
  simp only [Prod.le_def, Prod.ext_iff, ne_eq] at *
  omega

/-- If a word of cells contains with two cells all cells between them for the product order, then a
Knuth relation for the reading order preserves the property that no cell is listed after a cell
weakly below and to the right of it. -/
private theorem pairwise_not_le_iff_of_knuthMove {l l' : List (ℕᵒᵈ ×ₗ ℕ)} (h : KnuthMove l l')
    (hl : {c | c ∈ l.map bottomUpLabel.symm}.OrdConnected) :
    ((l.map bottomUpLabel.symm).Pairwise fun a b => ¬ b ≤ a) ↔
      (l'.map bottomUpLabel.symm).Pairwise fun a b => ¬ b ≤ a := by
  have hl' : {c | c ∈ l'.map bottomUpLabel.symm}.OrdConnected := by
    simpa only [(h.perm.map bottomUpLabel.symm).mem_iff] using hl
  cases h with
  | @xzy u v x y z hxy hyz =>
    have hxy' : (bottomUpLabel.symm x).bottomUpLabel ≤ (bottomUpLabel.symm y).bottomUpLabel := by
      simpa using hxy
    have hyz' : (bottomUpLabel.symm y).bottomUpLabel ≤ (bottomUpLabel.symm z).bottomUpLabel := by
      simpa using hyz.le
    simp only [map_append, map_cons, map_nil] at hl hl' ⊢
    have h₁ := not_le_and_not_le_of_pairwise hxy' hyz' (by simp) hl
    have h₂ := not_le_and_not_le_of_pairwise hxy' hyz' (by simp) hl'
    grind
  | @yxz u v x y z hxy hyz =>
    have hxy' : (bottomUpLabel.symm x).bottomUpLabel ≤ (bottomUpLabel.symm y).bottomUpLabel := by
      simpa using hxy.le
    have hyz' : (bottomUpLabel.symm y).bottomUpLabel ≤ (bottomUpLabel.symm z).bottomUpLabel := by
      simpa using hyz
    simp only [map_append, map_cons, map_nil] at hl hl' ⊢
    have h₁ := not_le_and_not_le_of_pairwise hxy' hyz' (by simp) hl
    have h₂ := not_le_and_not_le_of_pairwise hxy' hyz' (by simp) hl'
    grind

private theorem pairwise_not_le_of_knuthEquiv {l l' : List (ℕᵒᵈ ×ₗ ℕ)} (h : KnuthEquiv l l')
    (hl : {c | c ∈ l.map bottomUpLabel.symm}.OrdConnected)
    (hp : (l.map bottomUpLabel.symm).Pairwise fun a b => ¬ b ≤ a) :
    (l'.map bottomUpLabel.symm).Pairwise fun a b => ¬ b ≤ a := by
  let P (w : List (ℕᵒᵈ ×ₗ ℕ)) : Prop :=
    {c | c ∈ w.map bottomUpLabel.symm}.OrdConnected ∧
      (w.map bottomUpLabel.symm).Pairwise fun a b => ¬ b ≤ a
  have hP (u v) (h : KnuthMove u v) : P u ↔ P v := by
    simp only [P, ← (h.perm.map bottomUpLabel.symm).mem_iff]
    exact and_congr_right (pairwise_not_le_iff_of_knuthMove h)
  exact ((Relation.eqvGen_le (r' := InvImage (· ↔ ·) P) hP _ _
    (knuthEquiv_iff_eqvGen.mp h)).mp ⟨hl, hp⟩).2

/-! ### The cells of a filling by increasing entry -/

section Filling

variable {inner outer : YoungDiagram}

/-- The entries of a filling `f` of a skew shape, each with its cell, in lexicographic order. -/
private def sortedEntries (inner outer : YoungDiagram) (f : ℕ × ℕ → ℕ) :
    List (ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ)) :=
  ((inner.skewReadingCells outer).map fun c => toLex (f c, bottomUpLabel c)).mergeSort (· ≤ ·)

/-- The cells of a skew shape by increasing entry of a filling `f`, cells with equal entries in
reading order. -/
private def sortedCells (inner outer : YoungDiagram) (f : ℕ × ℕ → ℕ) : List (ℕᵒᵈ ×ₗ ℕ) :=
  (sortedEntries inner outer f).map fun p => (ofLex p).2

private theorem mem_sortedEntries {f : ℕ × ℕ → ℕ} {p : ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ)} :
    p ∈ sortedEntries inner outer f ↔
      ∃ c ∈ outer.cells \ inner.cells, toLex (f c, bottomUpLabel c) = p := by
  simp only [sortedEntries, mem_mergeSort, mem_map, mem_skewReadingCells]

private theorem toLex_bottomUpLabel_injective (f : ℕ × ℕ → ℕ) :
    Function.Injective fun c => toLex (f c, bottomUpLabel c) := fun a b h => by
  simpa using congrArg (fun p => bottomUpLabel.symm (ofLex p).2) h

private theorem sortedLT_sortedEntries (f : ℕ × ℕ → ℕ) :
    (sortedEntries inner outer f).SortedLT :=
  sortedLE_mergeSort.sortedLT_of_nodup <| (mergeSort_perm _ _).nodup_iff.mpr <|
    (inner.nodup_skewReadingCells outer).map (toLex_bottomUpLabel_injective f)

private theorem mem_map_sortedCells {f : ℕ × ℕ → ℕ} {c : ℕ × ℕ} :
    c ∈ (sortedCells inner outer f).map bottomUpLabel.symm ↔ c ∈ outer.cells \ inner.cells := by
  simp only [sortedCells, map_map, mem_map, mem_sortedEntries]
  simp [-Prod.exists]

private theorem ordConnected_sortedCells (f : ℕ × ℕ → ℕ) :
    {c | c ∈ (sortedCells inner outer f).map bottomUpLabel.symm}.OrdConnected := by
  simp only [mem_map_sortedCells]
  refine ⟨fun a ha c hc b hb => ?_⟩
  exact (mem_cells_sdiff_of_le hb.1 (Finset.mem_sdiff.mp ha).2
    (outer.isLowerSet hb.2 (Finset.mem_sdiff.mp hc).1)).2

/-- By the symmetry of the Robinson--Schensted--Knuth correspondence, the insertion tableau of the
cells sorted by entry is the recording tableau of the filling read in reading order. -/
private theorem robinsonSchensted_sortedCells_fst (f : ℕ × ℕ → ℕ) :
    (robinsonSchensted (sortedCells inner outer f)).1 =
      (robinsonSchenstedKnuth
        ((inner.skewReadingCells outer).map fun c => (bottomUpLabel c, f c))).2 := by
  have h := robinsonSchenstedKnuth_eq_swap_of_perm
    (ws := (inner.skewReadingCells outer).map fun c => (bottomUpLabel c, f c))
    (vs := (sortedEntries inner outer f).map ofLex) ?_ ?_ ?_
  · rw [← Prod.fst_swap, ← h, robinsonSchenstedKnuth_fst, map_map, sortedCells, Function.comp_def]
  · rw [map_map, sortedLE_iff_pairwise, pairwise_map]
    refine (inner.pairwise_skewReadingCells outer).imp fun h => ?_
    exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (bottomUpLabel_lt_bottomUpLabel_iff.mpr h))).le
  · simpa [Function.comp_def] using (sortedLT_sortedEntries f).sortedLE
  · refine ((mergeSort_perm _ _).map ofLex).trans (.of_eq ?_)
    simp [Function.comp_def]

/-- The cells sorted by entry list every cell after the cells weakly above and to the left of it
exactly when the filling is a P-partition for the bottom-up labelling, that is, a tableau. -/
private theorem pairwise_sortedCells_iff {f : ℕ × ℕ → ℕ} :
    ((sortedCells inner outer f).map bottomUpLabel.symm).Pairwise (fun a b => ¬ b ≤ a) ↔
      IsPPartition (fun c : ↥(outer.cells \ inner.cells) => bottomUpLabel c) fun c => f c := by
  have hsort := (sortedLT_sortedEntries (inner := inner) (outer := outer) f).pairwise
  refine .trans ?_ (isPPartition_iff_strictMono_toLex
    (bottomUpLabel.injective.comp Subtype.val_injective)).symm
  rw [sortedCells, map_map, pairwise_map]
  constructor
  · intro h a b hab
    let R (p q : ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ)) : Prop :=
      p < q → ¬ bottomUpLabel.symm (ofLex q).2 ≤ bottomUpLabel.symm (ofLex p).2
    have hR : (sortedEntries inner outer f).Pairwise fun p q => R p q ∧ R q p :=
      (hsort.and h).imp fun hpq => ⟨fun _ => hpq.2, fun hqp => absurd hqp hpq.1.not_gt⟩
    have : Std.Symm fun p q => R p q ∧ R q p := ⟨fun _ _ => And.symm⟩
    have hne := (toLex_bottomUpLabel_injective f).ne (Subtype.coe_injective.ne hab.ne)
    refine lt_of_not_ge fun hle => (hR.forall (mem_sortedEntries.mpr ⟨a, a.property, rfl⟩)
      (mem_sortedEntries.mpr ⟨b, b.property, rfl⟩) hne).2 (hle.lt_of_ne hne.symm) ?_
    simpa using hab.le
  · refine fun h => hsort.imp_of_mem fun {p q} hp hq hpq hle => ?_
    obtain ⟨a, ha, rfl⟩ := mem_sortedEntries.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_sortedEntries.mp hq
    simp only [Function.comp_apply, ofLex_toLex, Equiv.symm_apply_apply] at hle
    exact hpq.not_ge (h.monotone (a := ⟨b, hb⟩) (b := ⟨a, ha⟩) hle)

end Filling

namespace SkewSemistandardYoungTableau

variable {inner outer : YoungDiagram}

/-- A filling of a skew shape that is a P-partition for the bottom-up labelling, read in reading
order, is the Knuth reading word of a tableau. -/
private theorem exists_knuthReadingWord_eq_map (hle : inner ≤ outer) {f : ℕ × ℕ → ℕ}
    (hf : IsPPartition (fun c : ↥(outer.cells \ inner.cells) => bottomUpLabel c) fun c => f c) :
    ∃ U : SkewSemistandardYoungTableau inner outer,
      U.knuthReadingWord = (inner.skewReadingCells outer).map f := by
  obtain ⟨n, hn⟩ := ((outer.cells \ inner.cells).image f).exists_nat_subset_range
  let g (c : ↥(outer.cells \ inner.cells)) : Fin n :=
    ⟨f c, Finset.mem_range.mp (hn (Finset.mem_image_of_mem f c.property))⟩
  refine ⟨((BoundedSkewSSYT.pPartitionEquiv hle
    (fun _ _ h h' => (bottomUpLabel_lt_of_row h h').not_gt)
    fun _ _ _ => bottomUpLabel_lt_of_lt).symm
      ⟨g, (isPPartition_comp_iff (Fin.valOrderEmb n)).mp hf⟩).val, ?_⟩
  rw [knuthReadingWord_eq_map_skewReadingCells]
  refine map_congr_left fun c hc => ?_
  rw [BoundedSkewSSYT.pPartitionEquiv_symm_apply,
    BoundedSkewSSYT.equivFilling_symm_apply_val _ _ (mem_skewReadingCells.mp hc)]

/-- **The reading words of the tableaux of a skew shape are closed under dual equivalence**: a word
with the same recording word as the Knuth reading word of a tableau of shape `outer / inner` is the
Knuth reading word of a tableau of this shape. -/
theorem exists_knuthReadingWord_eq_of_robinsonSchensted_snd_eq
    (T : SkewSemistandardYoungTableau inner outer) {v : List ℕ}
    (h : (robinsonSchensted v).2 = (robinsonSchensted T.knuthReadingWord).2) :
    ∃ U : SkewSemistandardYoungTableau inner outer, U.knuthReadingWord = v := by
  -- Write the letters of `v` into the cells of the shape, in reading order.
  obtain ⟨f, rfl⟩ : ∃ f : ℕ × ℕ → ℕ, (inner.skewReadingCells outer).map f = v := by
    have hlen : v.length = (inner.skewReadingCells outer).length := by
      rw [← length_robinsonSchensted_snd, h, length_robinsonSchensted_snd,
        T.knuthReadingWord_eq_map_skewReadingCells, length_map]
    refine ⟨fun c => v.getD ((inner.skewReadingCells outer).idxOf c) 0,
      ext_getElem (by simp [hlen]) fun k hk _ => ?_⟩
    rw [getElem_map, (inner.nodup_skewReadingCells outer).idxOf_getElem, getD_eq_getElem]
  have hK :
      KnuthEquiv (sortedCells inner outer fun c => T c.1 c.2) (sortedCells inner outer f) := by
    rw [knuthEquiv_iff_robinsonSchensted_fst_eq, robinsonSchensted_sortedCells_fst,
      robinsonSchensted_sortedCells_fst, robinsonSchenstedKnuth_snd_eq_foldl,
      robinsonSchenstedKnuth_snd_eq_foldl]
    simp only [map_map, Function.comp_def, h, ← T.knuthReadingWord_eq_map_skewReadingCells]
  exact exists_knuthReadingWord_eq_map T.le <| pairwise_sortedCells_iff.mp <|
    pairwise_not_le_of_knuthEquiv hK (ordConnected_sortedCells _) <| pairwise_sortedCells_iff.mpr <|
      T.isPPartition fun _ _ h h' => (bottomUpLabel_lt_of_row h h').not_gt

/-- **The tableaux of a skew shape with a given rectification `U` correspond to recording words**:
taking the recording word of the Knuth reading word is a bijection from the tableaux of shape
`outer / inner` with rectification `U` onto the recording words of tableaux of shape `outer / inner`
that contain every `i` as often as the shape `ν` of `U` has cells in row `i`. -/
theorem bijOn_robinsonSchensted_snd {ν : YoungDiagram} (U : SkewSemistandardYoungTableau ⊥ ν) :
    Set.BijOn (fun T : SkewSemistandardYoungTableau inner outer =>
        (robinsonSchensted T.knuthReadingWord).2) {T | T.rectify = ⟨ν, U⟩}
      {r | (∃ T : SkewSemistandardYoungTableau inner outer,
        (robinsonSchensted T.knuthReadingWord).2 = r) ∧ ∀ i, r.count i = ν.rowLen i} := by
  have hU (i : ℕ) : ((robinsonSchensted U.knuthReadingWord).1.getD i []).length = ν.rowLen i := by
    rw [← rowLen_wordShape, wordShape_knuthReadingWord]
  refine ⟨fun T hT => ⟨⟨T, rfl⟩, fun i => ?_⟩, fun T hT T' hT' h => ?_, ?_⟩
  · rw [← length_getD_robinsonSchensted_fst, rectify_eq_iff_robinsonSchensted_fst_eq.mp hT, hU]
  · exact knuthReadingWord_injective <| robinsonSchensted_injective <|
      Prod.ext ((rectify_eq_iff_robinsonSchensted_fst_eq.mp hT).trans
        (rectify_eq_iff_robinsonSchensted_fst_eq.mp hT').symm) h
  · rintro _ ⟨⟨T, rfl⟩, hr⟩
    obtain ⟨v, hv⟩ := (exists_robinsonSchensted_eq_iff
      (p := ((robinsonSchensted U.knuthReadingWord).1,
        (robinsonSchensted T.knuthReadingWord).2))).mpr
      ⟨isTableauRows_robinsonSchensted_fst _, isLatticeWord_robinsonSchensted_snd _,
        fun i => (hU i).trans (hr i).symm⟩
    rw [Prod.ext_iff] at hv
    obtain ⟨T', rfl⟩ := T.exists_knuthReadingWord_eq_of_robinsonSchensted_snd_eq hv.2
    exact ⟨T', rectify_eq_iff_robinsonSchensted_fst_eq.mpr hv.1, hv.2⟩

/-- **The number of tableaux of a skew shape with a given rectification depends only on the shape of
the rectification.** -/
theorem natCard_rectify_eq_natCard_rectify {ν : YoungDiagram}
    (U V : SkewSemistandardYoungTableau ⊥ ν) :
    Nat.card {T : SkewSemistandardYoungTableau inner outer // T.rectify = ⟨ν, U⟩} =
      Nat.card {T : SkewSemistandardYoungTableau inner outer // T.rectify = ⟨ν, V⟩} :=
  Nat.card_congr <| ((bijOn_robinsonSchensted_snd U).equiv _).trans
    ((bijOn_robinsonSchensted_snd V).equiv _).symm

end SkewSemistandardYoungTableau

end TauCeti
