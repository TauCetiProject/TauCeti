/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PiLex
public import TauCeti.Combinatorics.Young.RowStandardTableau
import Mathlib.Order.Interval.Finset.Nat

/-!
# Row Garnir belts and termination of tableau straightening

The row Garnir belt at `(i, j)` consists of the suffix of row `i` starting at column `j`
and the prefix of row `i + 1` ending at column `j`. For a row-standard tableau with a column
inversion there, every label in the lower part is smaller than every label in the upper part.
A permutation supported in this belt either preserves every row, or, after sorting the rows,
strictly decreases the row word in lexicographic order. The row word records the row of each
label, in increasing label order.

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

/-- The row Garnir belt: a suffix of row `i` and a prefix of row `i + 1`, both including
column `j`. -/
def rowGarnirBelt (t : YoungTableau μ) (i j : ℕ) : Finset (Fin μ.card) :=
  rowGarnirUpper t i j ∪ (Finset.univ.filter fun k =>
    rowIndex t k = i + 1 ∧ colIndex t k ≤ j)

@[simp]
theorem mem_rowGarnirUpper {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ t.rowGarnirUpper i j ↔ rowIndex t k = i ∧ j ≤ colIndex t k := by
  simp [rowGarnirUpper]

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
theorem mem_rowGarnirBelt_sdiff_upper {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ t.rowGarnirBelt i j \ t.rowGarnirUpper i j ↔
      rowIndex t k = i + 1 ∧ colIndex t k ≤ j := by
  simp only [Finset.mem_sdiff, mem_rowGarnirBelt, mem_rowGarnirUpper]
  omega

/-- The upper part contains the cells left over after the first `j` cells of row `i`. -/
@[simp]
theorem card_rowGarnirUpper (t : YoungTableau μ) (i j : ℕ) :
    (t.rowGarnirUpper i j).card = μ.rowLen i - j := by
  classical
  calc
    _ = (Finset.Ico j (μ.rowLen i)).card := by
      refine Finset.card_bij (fun k _ => colIndex t k) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hr, hj⟩ := mem_rowGarnirUpper.mp hk
        have hc := YoungDiagram.mem_iff_lt_rowLen.mp (rowIndex_colIndex_mem t k)
        exact Finset.mem_Ico.mpr ⟨hj, hr ▸ hc⟩
      · intro a ha b hb hab
        exact rowIndex_colIndex_injective t
          (Prod.ext ((mem_rowGarnirUpper.mp ha).1.trans (mem_rowGarnirUpper.mp hb).1.symm) hab)
      · intro k hk
        obtain ⟨hj, hk⟩ := Finset.mem_Ico.mp hk
        obtain ⟨a, hr, hcol⟩ := t.exists_rowIndex_colIndex (YoungDiagram.mem_iff_lt_rowLen.mpr hk)
        exact ⟨a, mem_rowGarnirUpper.mpr ⟨hr, hcol ▸ hj⟩, hcol⟩
    _ = _ := Nat.card_Ico _ _

/-- A row Garnir belt contains one more label than the length of its upper row. -/
theorem card_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ} (hc : (i + 1, j) ∈ μ) :
    (t.rowGarnirBelt i j).card = μ.rowLen i + 1 := by
  classical
  let B := Finset.univ.filter fun k : Fin μ.card => rowIndex t k = i + 1 ∧ colIndex t k ≤ j
  have hB : B.card = j + 1 := by
    calc
      _ = (Finset.range (j + 1)).card := by
        refine Finset.card_bij (fun k _ => colIndex t k) ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2.2)
        · intro a ha b hb hab
          exact rowIndex_colIndex_injective t
            (Prod.ext ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) hab)
        · intro k hk
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          obtain ⟨a, hr, hcol⟩ := t.exists_rowIndex_colIndex (μ.up_left_mem le_rfl hkj hc)
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hcol ▸ hkj⟩, hcol⟩
      _ = _ := Finset.card_range _
  have hdisj : Disjoint (t.rowGarnirUpper i j) B := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have := (mem_rowGarnirUpper.mp hk).1
    have := (Finset.mem_filter.mp hk').2.1
    omega
  have hupper : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl hc
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hupper
  rw [rowGarnirBelt, Finset.card_union_of_disjoint hdisj, card_rowGarnirUpper, hB]
  omega

/-- For a permutation supported in the belt, a belt label ends up in row `i` exactly when it
is in the image of the upper part. -/
private theorem rowIndex_relabel_eq_iff_mem_image_upper (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    {k : Fin μ.card} (hk : k ∈ t.rowGarnirBelt i j) :
    rowIndex (relabel σ t) k = i ↔ k ∈ (t.rowGarnirUpper i j).image σ := by
  have hpre : σ⁻¹ k ∈ t.rowGarnirBelt i j := by
    by_contra h
    have he := hfix (σ⁻¹ k) h
    have he' : k = σ⁻¹ k := by simpa using he
    exact h (he' ▸ hk)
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

/-- A permutation supported in a row belt permutes that belt. -/
theorem image_rowGarnirBelt (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k) :
    (t.rowGarnirBelt i j).image σ = t.rowGarnirBelt i j := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_
    (Finset.card_image_of_injective _ σ.injective).ge
  rintro k hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  by_contra h
  have he : a = σ a := σ.injective (hfix _ h).symm
  exact h (he ▸ ha)

/-- Changing the upper set of a separated belt strictly decreases the row word. The first
changed label belongs to the lower part and moves to the upper row. -/
private theorem rowIndex_lex_lt_of_image_upper_ne (t : YoungTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.rowGarnirBelt i j, σ k = k)
    (hne : (t.rowGarnirUpper i j).image σ ≠ t.rowGarnirUpper i j)
    (hsep : ∀ a ∈ t.rowGarnirUpper i j, ∀ b ∈ t.rowGarnirBelt i j \ t.rowGarnirUpper i j,
      b < a) :
    toLex (rowIndex (relabel σ t)) < toLex (rowIndex t) := by
  classical
  let A := t.rowGarnirUpper i j
  let X := t.rowGarnirBelt i j
  have himg : A.image σ ⊆ X := by
    dsimp only [X]
    rw [← image_rowGarnirBelt t hfix]
    exact Finset.image_subset_image (t.rowGarnirUpper_subset_rowGarnirBelt i j)
  have hnon : (A.image σ \ A).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
    hne (Finset.eq_of_subset_of_card_le h
      (Finset.card_image_of_injective A σ.injective).ge)
  let k := (A.image σ \ A).min' hnon
  have hk := (A.image σ \ A).min'_mem hnon
  have hkX : k ∈ X := himg (Finset.mem_sdiff.mp hk).1
  have hkB : k ∈ X \ A := Finset.mem_sdiff.mpr ⟨hkX, (Finset.mem_sdiff.mp hk).2⟩
  have hkrow := (mem_rowGarnirBelt_sdiff_upper.mp hkB).1
  have hknew := (rowIndex_relabel_eq_iff_mem_image_upper t hfix hkX).2
    (Finset.mem_sdiff.mp hk).1
  refine ⟨k, ?_, ?_⟩
  swap
  · simpa only [Pi.toLex_apply, hknew, hkrow] using Nat.lt_succ_self i
  intro l hl
  simp only [Pi.toLex_apply]
  by_cases hlX : l ∈ X
  · have hlA : l ∉ A := fun h => (hsep l h k hkB).not_gt hl
    have hlold := (mem_rowGarnirBelt_sdiff_upper.mp (Finset.mem_sdiff.mpr ⟨hlX, hlA⟩)).1
    have hlnew : rowIndex (relabel σ t) l ≠ i := by
      intro h
      have hlmem := (rowIndex_relabel_eq_iff_mem_image_upper t hfix hlX).1 h
      exact (not_le_of_gt hl) ((A.image σ \ A).min'_le l
        (Finset.mem_sdiff.mpr ⟨hlmem, hlA⟩))
    have hpre : σ⁻¹ l ∈ X := by
      by_contra h
      have he : l = σ⁻¹ l := by simpa using hfix (σ⁻¹ l) h
      exact h (he ▸ hlX)
    have hrows := mem_rowGarnirBelt.mp hpre
    rw [rowIndex_relabel] at hlnew
    rw [rowIndex_relabel, hlold]
    omega
  · have he : σ⁻¹ l = l := by
      apply σ.injective
      simpa using (hfix l hlX).symm
    simp [rowIndex_relabel, he]

end YoungTableau

namespace RowStandardTableau

open YoungTableau

variable {μ : YoungDiagram}

/-- The internal belt permutations are exactly those fixing the row-standard tableau. -/
theorem smul_eq_self_iff_image_rowGarnirUpper (t : RowStandardTableau μ) {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hfix : ∀ k ∉ t.toTableau.rowGarnirBelt i j, σ k = k) :
    σ • t = t ↔ (t.toTableau.rowGarnirUpper i j).image σ = t.toTableau.rowGarnirUpper i j := by
  classical
  have himg := t.toTableau.image_rowGarnirBelt hfix
  constructor
  · intro heq
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_image_of_injective _ σ.injective).ge
    rintro k hk
    have hkX : k ∈ t.toTableau.rowGarnirBelt i j := by
      rw [← himg]
      exact Finset.image_subset_image (t.toTableau.rowGarnirUpper_subset_rowGarnirBelt i j) hk
    have hrow := (rowIndex_relabel_eq_iff_mem_image_upper t.toTableau hfix hkX).2 hk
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
    · have hpre : σ⁻¹ k ∈ t.toTableau.rowGarnirBelt i j := by
        have hk' : σ (σ⁻¹ k) ∈ (t.toTableau.rowGarnirBelt i j).image σ := by
          simpa [himg] using hk
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hk'
        exact σ.injective he ▸ ha
      have hiff := rowIndex_relabel_eq_iff_mem_image_upper t.toTableau hfix hk
      rw [heq, mem_rowGarnirUpper, rowIndex_relabel] at hiff
      rcases mem_rowGarnirBelt.mp hk with h | h <;>
        rcases mem_rowGarnirBelt.mp hpre with h' | h' <;> simp_all
    · have he : σ⁻¹ k = k := by
        apply σ.injective
        simpa using (hfix k hk).symm
      rw [he]

/-- A column inversion in a row-standard tableau separates the two halves of its row Garnir
belt: every lower label is smaller than every upper label. -/
theorem lt_of_mem_rowGarnirBelt_sdiff_upper (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {a b : Fin μ.card} (ha : a ∈ t.toTableau.rowGarnirUpper i j)
    (hb : b ∈ t.toTableau.rowGarnirBelt i j \ t.toTableau.rowGarnirUpper i j) : b < a := by
  obtain ⟨har, haj⟩ := mem_rowGarnirUpper.mp ha
  obtain ⟨hbr, hbj⟩ := mem_rowGarnirBelt_sdiff_upper.mp hb
  have ha' : t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ ≤ a :=
    t.le_of_colIndex_le (by simpa only [← toTableau_apply, rowIndex_apply] using har.symm)
      (by simpa only [← toTableau_apply, colIndex_apply] using haj)
  have hb' : b ≤ t ⟨(i + 1, j), hc⟩ :=
    t.le_of_colIndex_le (by simpa only [← toTableau_apply, rowIndex_apply] using hbr)
      (by simpa only [← toTableau_apply, colIndex_apply] using hbj)
  exact hb'.trans_lt (hinv.trans_le ha')

/-- A noninternal permutation of an inverted row Garnir belt strictly decreases the row word,
even after the rows have been sorted again. -/
theorem rowIndex_lex_lt_smul (t : RowStandardTableau μ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ)
    (hinv : t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩)
    {σ : Equiv.Perm (Fin μ.card)}
    (hfix : ∀ k ∉ t.toTableau.rowGarnirBelt i j, σ k = k) (hne : σ • t ≠ t) :
    toLex (rowIndex (σ • t).toTableau) < toLex (rowIndex t.toTableau) := by
  have hrows : rowIndex (σ • t).toTableau = rowIndex (relabel σ t.toTableau) := by
    rw [smul_def, rowIndex_rowStandardize]
  rw [hrows]
  exact rowIndex_lex_lt_of_image_upper_ne t.toTableau hfix
    (mt (t.smul_eq_self_iff_image_rowGarnirUpper hfix).2 hne)
    (fun _ ha _ hb => t.lt_of_mem_rowGarnirBelt_sdiff_upper hc hinv ha hb)

/-- A row-standard tableau is standard exactly when its adjacent column entries increase. -/
theorem exists_standard_toRowStandard_iff (t : RowStandardTableau μ) :
    (∃ T : StandardYoungTableau μ, T.toRowStandard = t) ↔
      ∀ (i j : ℕ) (hc : (i + 1, j) ∈ μ),
        t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ < t ⟨(i + 1, j), hc⟩ := by
  constructor
  · rintro ⟨T, rfl⟩ i j hc
    simpa only [StandardYoungTableau.toRowStandard_apply] using
      T.col_strict (Nat.lt_succ_self i) hc
  · intro hadj
    refine ⟨⟨t.toTableau, t.row_strict', ?_⟩, ?_⟩
    · intro i₁ i₂ j h hc
      -- All the cells through row `i₂` exist, so adjacent comparisons give a strictly
      -- increasing function on `Fin (i₂ + 1)`.
      let f : Fin (i₂ + 1) → Fin μ.card := fun r =>
        t ⟨(r, j), μ.up_left_mem (by omega) le_rfl hc⟩
      have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun r =>
        hadj r j (μ.up_left_mem (by omega) le_rfl hc)
      exact hf (a := ⟨i₁, by omega⟩) (b := ⟨i₂, by omega⟩) h
    · apply rowIndex_injective
      dsimp only
      rw [StandardYoungTableau.toRowStandard_toTableau]

/-- Every nonstandard row-standard tableau has an inversion in two adjacent rows of a column.
The associated row Garnir belt is therefore available for straightening. -/
theorem exists_adjacent_col_inversion (t : RowStandardTableau μ)
    (h : ¬ ∃ T : StandardYoungTableau μ, T.toRowStandard = t) :
    ∃ (i j : ℕ) (hc : (i + 1, j) ∈ μ),
      t ⟨(i + 1, j), hc⟩ < t ⟨(i, j), μ.up_left_mem (by omega) le_rfl hc⟩ := by
  rw [exists_standard_toRowStandard_iff] at h
  push Not at h
  obtain ⟨i, j, hc, hle⟩ := h
  refine ⟨i, j, hc, lt_of_le_of_ne hle ?_⟩
  intro he
  have hc' := congrArg (fun c : ↥μ.cells => c.val.1) (t.injective he)
  simp only at hc'
  omega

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
        ih (σ • t) (t.rowIndex_lex_lt_smul hc hinv hfix hne)

end RowStandardTableau

end TauCeti
