/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PiLex
public import TauCeti.Combinatorics.Young.RowStandardTableau.Dominance
import TauCeti.Data.Finset.Card

/-!
# Row Garnir belts and termination of tableau straightening

The row Garnir belt at `(i, j)` consists of the suffix of row `i` starting at column `j`
and the prefix of row `i + 1` ending at column `j`. For a row-standard tableau with a column
inversion there, every label in the lower part is smaller than every label in the upper part.
A permutation supported in this belt either preserves every row, or, after sorting the rows,
strictly decreases the row word in lexicographic order. The row word records the row of each
label, in increasing label order.

The same separation makes every belt permutation move the tableau up in the dominance order of
tableaux (`YoungTableau.tabloidDominates_relabel_of_rowGarnirBelt`,
`RowStandardTableau.le_smul_of_rowGarnirBelt`): it can only trade labels of the upper part for
smaller labels of the lower part, so afterwards at least as many labels below each threshold lie
in each initial segment of the rows. Hence straightening only produces tableaux dominating the
tableau it starts from.

`RowStandardTableau.garnir_induction` packages this descent as an induction principle: to
establish a property of all row-standard tableaux, it suffices to establish it for standard
tableaux and to reduce at each column inversion to the nontrivial belt permutations. This is
the combinatorial termination argument for straightening Murphy elements; the algebraic
Garnir relation supplies the reduction step, separately.

These are row belts for symmetrizer straightening. The column belts for polytabloid
straightening are defined in `TauCeti.RepresentationTheory.Symmetric.Specht.Garnir`.

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Sections 3.1–3.3.
-/

public section

namespace TauCeti

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The upper part of the row Garnir belt: the suffix of row `i` starting at column `j`. -/
def rowGarnirUpper (t : YoungTableau μ) (i j : ℕ) : Finset (Fin μ.card) :=
  {k | rowIndex t k = i ∧ j ≤ colIndex t k}

/-- The lower part of the row Garnir belt: the prefix of row `i + 1` ending at column `j`. -/
def rowGarnirLower (t : YoungTableau μ) (i j : ℕ) : Finset (Fin μ.card) :=
  {k | rowIndex t k = i + 1 ∧ colIndex t k ≤ j}

/-- The row Garnir belt: a suffix of row `i` and a prefix of row `i + 1`, both including
column `j`. -/
def rowGarnirBelt (t : YoungTableau μ) (i j : ℕ) : Finset (Fin μ.card) :=
  rowGarnirUpper t i j ∪ rowGarnirLower t i j

@[simp]
theorem mem_rowGarnirUpper {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ t.rowGarnirUpper i j ↔ rowIndex t k = i ∧ j ≤ colIndex t k := by
  simp [rowGarnirUpper]

@[simp]
theorem mem_rowGarnirLower {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ t.rowGarnirLower i j ↔ rowIndex t k = i + 1 ∧ colIndex t k ≤ j := by
  simp [rowGarnirLower]

@[simp]
theorem mem_rowGarnirBelt {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ t.rowGarnirBelt i j ↔
      (rowIndex t k = i ∧ j ≤ colIndex t k) ∨
        (rowIndex t k = i + 1 ∧ colIndex t k ≤ j) := by
  simp [rowGarnirBelt]

/-- The upper part is contained in the belt. -/
theorem rowGarnirUpper_subset_rowGarnirBelt (t : YoungTableau μ) (i j : ℕ) :
    t.rowGarnirUpper i j ⊆ t.rowGarnirBelt i j :=
  Finset.subset_union_left

/-- The complement of the upper part in the belt is exactly its lower part. -/
theorem mem_rowGarnirBelt_sdiff_rowGarnirUpper {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ t.rowGarnirBelt i j \ t.rowGarnirUpper i j ↔
      k ∈ t.rowGarnirLower i j := by
  simp only [Finset.mem_sdiff, mem_rowGarnirBelt, mem_rowGarnirUpper, mem_rowGarnirLower]
  omega

/-- The upper part contains the cells left over after the first `j` cells of row `i`. -/
@[simp]
theorem card_rowGarnirUpper (t : YoungTableau μ) (i j : ℕ) :
    (t.rowGarnirUpper i j).card = μ.rowLen i - j := by
  classical
  have hsplit := (Finset.univ.filter fun k => rowIndex t k = i).card_filter_add_card_filter_not
    (fun k => colIndex t k < j)
  simp only [Finset.filter_filter, and_comm, not_lt, card_filter_colIndex_lt_and_rowIndex_eq,
    card_filter_rowIndex_eq] at hsplit
  simp only [rowGarnirUpper, and_comm]
  omega

/-- The lower part has one label for each column up to and including `j`. -/
@[simp]
theorem card_rowGarnirLower (t : YoungTableau μ) {i j : ℕ} (hc : (i + 1, j) ∈ μ) :
    (t.rowGarnirLower i j).card = j + 1 := by
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hc
  simpa only [rowGarnirLower, Nat.lt_succ_iff, and_comm,
    min_eq_right (Nat.succ_le_iff.mpr hj)] using
    card_filter_colIndex_lt_and_rowIndex_eq t (i + 1) (j + 1)

/-- A row Garnir belt contains one more label than the length of its upper row. -/
theorem card_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ} (hc : (i + 1, j) ∈ μ) :
    (t.rowGarnirBelt i j).card = μ.rowLen i + 1 := by
  classical
  have hdisj : Disjoint (t.rowGarnirUpper i j) (t.rowGarnirLower i j) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have := (mem_rowGarnirUpper.mp hk).1
    have := (mem_rowGarnirLower.mp hk').1
    omega
  have hupper : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl hc
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hupper
  rw [rowGarnirBelt, Finset.card_union_of_disjoint hdisj, card_rowGarnirUpper,
    card_rowGarnirLower t hc]
  omega

/-- The row Garnir belt of the row-reading tableau is the interval between its two cells
in column `j`. -/
theorem mem_rowGarnirBelt_rowSuperstandard_iff {μ : YoungDiagram} {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) (k : Fin μ.card) :
    k ∈ (StandardYoungTableau.rowSuperstandard μ).toTableau.rowGarnirBelt i j ↔
      μ.readingIndex (i, j) ≤ (k : ℕ) ∧ (k : ℕ) ≤ μ.readingIndex (i + 1, j) := by
  obtain ⟨⟨⟨r, c⟩, hrc⟩, rfl⟩ :=
    (StandardYoungTableau.rowSuperstandard μ).toTableau.surjective k
  simp only [mem_rowGarnirBelt, rowIndex_apply, colIndex_apply]
  simp only [StandardYoungTableau.toTableau_apply,
    StandardYoungTableau.rowSuperstandard_apply_val]
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp
    (μ.up_left_mem (Nat.le_succ i) le_rfl hc)
  have hcol := YoungDiagram.mem_iff_lt_rowLen.mp hrc
  rcases lt_trichotomy r i with hri | rfl | hri
  · have hlt := YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
      (d := (i, j)) hrc hri
    omega
  · simp only [YoungDiagram.readingIndex_def, Finset.sum_range_succ]
    simp only [true_and]
    omega
  · by_cases hr : r = i + 1
    · subst r
      simp only [YoungDiagram.readingIndex_def, Finset.sum_range_succ]
      simp only [true_and]
      omega
    · have hlt := YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
        (d := (r, c)) hc (by omega)
      omega

private theorem rowGarnirBelt_map_perm (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k) :
    (t.rowGarnirBelt i j).map σ.toEmbedding = t.rowGarnirBelt i j :=
  Finset.map_perm fun a ha => by_contra fun h => ha (hfix a h)

private theorem inv_mem_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    {k : Fin μ.card} (hk : k ∈ t.rowGarnirBelt i j) : σ⁻¹ k ∈ t.rowGarnirBelt i j := by
  rw [← rowGarnirBelt_map_perm t hfix] at hk
  exact Finset.mem_map_equiv.mp hk

private theorem image_rowGarnirUpper_subset_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k) :
    (t.rowGarnirUpper i j).image σ ⊆ t.rowGarnirBelt i j := by
  rw [← rowGarnirBelt_map_perm t hfix, Finset.map_eq_image]
  exact Finset.image_subset_image (t.rowGarnirUpper_subset_rowGarnirBelt i j)

private theorem inv_apply_of_not_mem_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    {k : Fin μ.card} (hk : k ∉ t.rowGarnirBelt i j) : σ⁻¹ k = k :=
  Equiv.Perm.inv_eq_iff_eq.mpr (hfix k hk).symm

/-- For a permutation supported in the belt, a belt label ends up in row `i` exactly when it
is in the image of the upper part. -/
private theorem rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    {k : Fin μ.card} (hk : k ∈ t.rowGarnirBelt i j) :
    rowIndex (relabel σ t) k = i ↔ k ∈ (t.rowGarnirUpper i j).image σ := by
  have hpre : σ⁻¹ k ∈ t.rowGarnirBelt i j :=
    inv_mem_rowGarnirBelt t hfix hk
  rw [rowIndex_relabel]
  constructor
  · intro hr
    refine Finset.mem_image.mpr ⟨σ⁻¹ k, ?_, by simp⟩
    rcases mem_rowGarnirBelt.mp hpre with h | h
    · exact mem_rowGarnirUpper.mpr h
    · omega
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    simpa using (mem_rowGarnirUpper.mp ha).1

/-- Changing the upper set of a separated belt strictly decreases the row word. The first
changed label belongs to the lower part and moves to the upper row. -/
private theorem toLex_rowIndex_relabel_lt_of_image_rowGarnirUpper_ne (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    (hne : (t.rowGarnirUpper i j).image σ ≠ t.rowGarnirUpper i j)
    (hsep : ∀ a ∈ t.rowGarnirUpper i j, ∀ b ∈ t.rowGarnirBelt i j \ t.rowGarnirUpper i j,
      b < a) :
    toLex (rowIndex (relabel σ t)) < toLex (rowIndex t) := by
  classical
  let A := t.rowGarnirUpper i j
  let X := t.rowGarnirBelt i j
  have himg : A.image σ ⊆ X := image_rowGarnirUpper_subset_rowGarnirBelt t hfix
  have hnon : (A.image σ \ A).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
    hne (Finset.eq_of_subset_of_card_le h
      (Finset.card_image_of_injective A σ.injective).ge)
  let k := (A.image σ \ A).min' hnon
  have hk := (A.image σ \ A).min'_mem hnon
  have hkX : k ∈ X := himg (Finset.mem_sdiff.mp hk).1
  have hkB : k ∈ X \ A := Finset.mem_sdiff.mpr ⟨hkX, (Finset.mem_sdiff.mp hk).2⟩
  have hkrow := (mem_rowGarnirLower.mp (mem_rowGarnirBelt_sdiff_rowGarnirUpper.mp hkB)).1
  have hknew := (rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper t hfix hkX).2
    (Finset.mem_sdiff.mp hk).1
  refine ⟨k, ?_, ?_⟩
  swap
  · simpa only [Pi.toLex_apply, hknew, hkrow] using Nat.lt_succ_self i
  intro l hl
  simp only [Pi.toLex_apply]
  by_cases hlX : l ∈ X
  · have hlA : l ∉ A := fun h => (hsep l h k hkB).not_gt hl
    have hlold := (mem_rowGarnirLower.mp
      (mem_rowGarnirBelt_sdiff_rowGarnirUpper.mp (Finset.mem_sdiff.mpr ⟨hlX, hlA⟩))).1
    have hlnew : rowIndex (relabel σ t) l ≠ i := by
      intro h
      have hlmem := (rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper t hfix hlX).1 h
      exact (not_le_of_gt hl) ((A.image σ \ A).min'_le l
        (Finset.mem_sdiff.mpr ⟨hlmem, hlA⟩))
    have hpre : σ⁻¹ l ∈ X := inv_mem_rowGarnirBelt t hfix hlX
    have hrows := mem_rowGarnirBelt.mp hpre
    rw [rowIndex_relabel] at hlnew
    rw [rowIndex_relabel, hlold]
    omega
  · have he : σ⁻¹ l = l := inv_apply_of_not_mem_rowGarnirBelt t hfix hlX
    simp [rowIndex_relabel, he]

/-- Every label of the belt lies in row `i` or row `i + 1`, before and after a permutation
supported in the belt. -/
private theorem rowIndex_relabel_mem_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    {k : Fin μ.card} (hk : k ∈ t.rowGarnirBelt i j) :
    rowIndex (relabel σ t) k = i ∨ rowIndex (relabel σ t) k = i + 1 := by
  rw [rowIndex_relabel]
  rcases mem_rowGarnirBelt.mp (inv_mem_rowGarnirBelt t hfix hk) with h | h
  exacts [Or.inl h.1, Or.inr h.1]

open Finset in
/-- A permutation supported in a separated row Garnir belt moves the tableau up in dominance. It
can only exchange labels of the upper part for smaller labels of the lower part, so afterwards at
least as many labels below every threshold lie in each initial segment of the rows. -/
theorem tabloidDominates_relabel_of_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    (hsep : ∀ a ∈ t.rowGarnirUpper i j, ∀ b ∈ t.rowGarnirBelt i j \ t.rowGarnirUpper i j,
      b < a) :
    TabloidDominates (relabel σ t) t := by
  classical
  refine tabloidDominates_iff.mpr fun m r => ?_
  set X := t.rowGarnirBelt i j
  set A := t.rowGarnirUpper i j
  -- Split both counts into the labels in the belt and the labels off it.
  have hsplit (u : YoungTableau μ) : rowCount u m r =
      #{k ∈ X | k.val < m ∧ rowIndex u k ≤ r} +
        #{k ∈ Xᶜ | k.val < m ∧ rowIndex u k ≤ r} := by
    rw [rowCount_def, ← card_union_of_disjoint
      (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]
  -- Off the belt the two tableaux agree.
  have hoff : #{k ∈ Xᶜ | k.val < m ∧ rowIndex (relabel σ t) k ≤ r} =
      #{k ∈ Xᶜ | k.val < m ∧ rowIndex t k ≤ r} := by
    refine congrArg card (filter_congr fun k hk => ?_)
    rw [rowIndex_relabel, inv_apply_of_not_mem_rowGarnirBelt t hfix (mem_compl.mp hk)]
  rw [hsplit, hsplit, hoff]
  refine Nat.add_le_add_right ?_ _
  have ht (k) (hk : k ∈ X) := mem_rowGarnirBelt.mp hk
  have hu (k) (hk : k ∈ X) := rowIndex_relabel_mem_rowGarnirBelt t hfix hk
  rcases lt_trichotomy r i with hr | rfl | hr
  · -- No label of the belt lies in the first `r + 1` rows of `t`.
    refine (Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k hk h => ?_))).trans
      (Nat.zero_le _)
    rcases ht k hk with h' | h' <;> omega
  · -- The belt labels in the first `r + 1` rows form the upper part for `t`, and its image
    -- under `σ` for the relabelled tableau.
    have himg : A.image σ ⊆ X := image_rowGarnirUpper_subset_rowGarnirBelt t hfix
    have h₁ : {k ∈ X | k.val < m ∧ rowIndex t k ≤ r} = {k ∈ A | k.val < m} := by
      ext k
      simp only [mem_filter, X, A, mem_rowGarnirBelt, mem_rowGarnirUpper]
      omega
    have h₂ : {k ∈ X | k.val < m ∧ rowIndex (relabel σ t) k ≤ r} =
        {k ∈ A.image σ | k.val < m} := by
      ext k
      simp only [mem_filter]
      refine ⟨fun ⟨hk, hkm, hkr⟩ => ⟨?_, hkm⟩, fun ⟨hk, hkm⟩ => ⟨himg hk, hkm,
        ((rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper t hfix (himg hk)).mpr hk).le⟩⟩
      exact (rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper t hfix hk).mp
        ((hu k hk).resolve_right fun h => absurd hkr (by omega))
    rw [h₁, h₂]
    exact card_filter_le_card_filter_of_subset_union (u := X \ A)
      (fun k hk => by simpa using Or.inr (himg hk)) (card_image_of_injective _ σ.injective).ge
      (fun a ha b hb => (hsep a ha b hb).le) _
      fun x y hxy hy => lt_of_le_of_lt (Fin.le_def.mp hxy) hy
  · -- Every label of the belt lies in the first `r + 1` rows of both tableaux.
    refine (card_le_card fun k hk => ?_)
    obtain ⟨hkX, hkm, -⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkX, hkm, ?_⟩
    rcases hu k hkX with h | h <;> omega

end YoungTableau

namespace RowStandardTableau

open YoungTableau

variable {μ : YoungDiagram}

/-- The internal belt permutations are exactly those fixing the row-standard tableau. -/
theorem smul_eq_self_iff_image_rowGarnirUpper_eq (t : RowStandardTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.toTableau.rowGarnirBelt i j, σ k = k) :
    σ • t = t ↔ (t.toTableau.rowGarnirUpper i j).image σ = t.toTableau.rowGarnirUpper i j := by
  classical
  constructor
  · intro heq
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_image_of_injective _ σ.injective).ge
    rintro k hk
    have hkX := image_rowGarnirUpper_subset_rowGarnirBelt t.toTableau hfix hk
    have hrow := (rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper t.toTableau hfix hkX).2 hk
    have hrows : rowIndex (relabel σ t.toTableau) = rowIndex t.toTableau := by
      rw [← rowIndex_rowStandardize, ← smul_def, heq]
    rw [hrows] at hrow
    rcases mem_rowGarnirBelt.mp hkX with h | h
    · exact mem_rowGarnirUpper.mpr h
    · omega
  · intro heq
    apply rowIndex_injective
    funext k
    dsimp only
    rw [rowIndex_smul]
    by_cases hk : k ∈ t.toTableau.rowGarnirBelt i j
    · have hpre : σ⁻¹ k ∈ t.toTableau.rowGarnirBelt i j :=
        inv_mem_rowGarnirBelt t.toTableau hfix hk
      have hiff := rowIndex_relabel_eq_iff_mem_image_rowGarnirUpper t.toTableau hfix hk
      rw [heq, mem_rowGarnirUpper, rowIndex_relabel] at hiff
      rcases mem_rowGarnirBelt.mp hk with h | h <;>
        rcases mem_rowGarnirBelt.mp hpre with h' | h' <;> simp_all
    · have he : σ⁻¹ k = k := inv_apply_of_not_mem_rowGarnirBelt t.toTableau hfix hk
      rw [he]

/-- A column inversion in a row-standard tableau separates the two halves of its row Garnir
belt: every lower label is smaller than every upper label. -/
theorem lt_of_mem_rowGarnirBelt_sdiff_rowGarnirUpper (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {a b : Fin μ.card} (ha : a ∈ t.toTableau.rowGarnirUpper i j)
    (hb : b ∈ t.toTableau.rowGarnirBelt i j \ t.toTableau.rowGarnirUpper i j) : b < a := by
  obtain ⟨har, haj⟩ := mem_rowGarnirUpper.mp ha
  obtain ⟨hbr, hbj⟩ := mem_rowGarnirLower.mp (mem_rowGarnirBelt_sdiff_rowGarnirUpper.mp hb)
  have ha' : t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ ≤ a :=
    t.le_of_colIndex_le (by simpa only [← toTableau_apply, rowIndex_apply] using har.symm)
      (by simpa only [← toTableau_apply, colIndex_apply] using haj)
  have hb' : b ≤ t ⟨(i + 1, j), hc⟩ :=
    t.le_of_colIndex_le (by simpa only [← toTableau_apply, rowIndex_apply] using hbr)
      (by simpa only [← toTableau_apply, colIndex_apply] using hbj)
  exact hb'.trans_lt (hinv.trans_le ha')

/-- A noninternal permutation of an inverted row Garnir belt strictly decreases the row word,
even after the rows have been sorted again. -/
theorem toLex_rowIndex_smul_lt (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {σ : Equiv.Perm (Fin μ.card)}
    (hfix : ∀ k ∉ t.toTableau.rowGarnirBelt i j, σ k = k) (hne : σ • t ≠ t) :
    toLex (rowIndex (σ • t).toTableau) < toLex (rowIndex t.toTableau) := by
  have hrows : rowIndex (σ • t).toTableau = rowIndex (relabel σ t.toTableau) := by
    rw [smul_def, rowIndex_rowStandardize]
  rw [hrows]
  exact toLex_rowIndex_relabel_lt_of_image_rowGarnirUpper_ne t.toTableau hfix
    (mt (t.smul_eq_self_iff_image_rowGarnirUpper_eq hfix).2 hne)
    (fun _ ha _ hb => t.lt_of_mem_rowGarnirBelt_sdiff_rowGarnirUpper hc hinv ha hb)

/-- A permutation of an inverted row Garnir belt moves a row-standard tableau up in the
dominance order, even after the rows have been sorted again. -/
theorem le_smul_of_rowGarnirBelt (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {σ : Equiv.Perm (Fin μ.card)}
    (hfix : ∀ k ∉ t.toTableau.rowGarnirBelt i j, σ k = k) : t ≤ σ • t := by
  refine le_iff_tabloidDominates.mpr (tabloidDominates_iff.mpr fun m r => ?_)
  rw [rowCount_congr (t := (σ • t).toTableau) (u := relabel σ t.toTableau)
    (by rw [smul_def, rowIndex_rowStandardize])]
  exact tabloidDominates_iff.mp (tabloidDominates_relabel_of_rowGarnirBelt t.toTableau hfix
    fun _ ha _ hb => t.lt_of_mem_rowGarnirBelt_sdiff_rowGarnirUpper hc hinv ha hb) m r

/-- Induction by row Garnir straightening. It suffices to treat standard tableaux and, at a
column inversion, to reduce to all belt permutations that change the row-standard tableau.
The induction holds for every Young diagram, including the empty diagram. -/
theorem garnir_induction {P : RowStandardTableau μ → Prop}
    (hstd : ∀ T : StandardYoungTableau μ, P T.toRowStandard)
    (hstep : ∀ (t : RowStandardTableau μ) (i j : ℕ) (hc : (i + 1, j) ∈ μ),
      t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ →
      (∀ σ : Equiv.Perm (Fin μ.card),
        (∀ k ∉ t.toTableau.rowGarnirBelt i j, σ k = k) → σ • t ≠ t → P (σ • t)) → P t)
    (t : RowStandardTableau μ) : P t := by
  let r (s t : RowStandardTableau μ) :=
    toLex (rowIndex s.toTableau) < toLex (rowIndex t.toTableau)
  have : IsTrans (RowStandardTableau μ) r := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  induction t using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h t ih =>
    by_cases ht : ∃ T : StandardYoungTableau μ, T.toRowStandard = t
    · obtain ⟨T, rfl⟩ := ht
      exact hstd T
    · obtain ⟨i, j, hc, hinv⟩ := t.exists_adjacent_col_inversion ht
      exact hstep t i j hc hinv fun σ hfix hne =>
        ih (σ • t) (t.toLex_rowIndex_smul_lt hc hinv hfix hne)

end RowStandardTableau

end TauCeti
