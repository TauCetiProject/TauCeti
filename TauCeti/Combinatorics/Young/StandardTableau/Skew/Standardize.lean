/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Finite.Range

/-!
# The standardization of a skew tableau

The **standardization** of a semistandard tableau `T` of skew shape `outer / inner` with `n` cells
is the standard tableau of the same shape that numbers the cells `0, 1, …, n - 1` by increasing
entry of `T`, equal entries being numbered from left to right. Equal entries of `T` lie in distinct
columns, so this rule numbers all cells. For example, the tableau with rows `0 0 1` and `1 2` has
the standardization with rows `0 1 3` and `2 4`.

The standardization is the only standard tableau whose labels increase in this order
(`TauCeti.SkewSemistandardYoungTableau.standardize_eq_iff`), and a standard tableau is its own
standardization (`TauCeti.SkewStandardYoungTableau.standardize_toSemistandard`).

*Destandardization* recovers `T` from its standardization and its content: the entry of a cell is
less than `k` exactly when its label is less than the number of entries of `T` less than `k`
(`TauCeti.SkewSemistandardYoungTableau.standardize_lt_sum_content_iff`). So standardization is
injective on the tableaux of a given shape and content
(`TauCeti.SkewSemistandardYoungTableau.eq_of_standardize_eq_of_content_eq`). The content is needed:
the one-row tableaux `0 0` and `0 1` have the same standardization. Conversely, relabelling a
standard tableau along a monotone map `f`, under which labels with the same image increase from left
to right, gives a semistandard tableau
(`TauCeti.SkewStandardYoungTableau.destandardize`) whose standardization is the original one
(`TauCeti.SkewStandardYoungTableau.standardize_destandardize`).

The Knuth reading word of the standardization is the standardization of the Knuth reading word; this
is `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_toSemistandard_standardize`, in
`TauCeti.Combinatorics.Young.StandardTableau.Skew.KnuthReadingWord`.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.standardize`: the standardization of a semistandard skew
  tableau.
* `TauCeti.SkewStandardYoungTableau.destandardize`: the relabelling of a standard skew tableau
  along a monotone map, a semistandard tableau with that standardization.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Definition A1.3.5.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The definition follows
  `EnumerativeCombinatorics.SkewSemistandardYoungTableau.standardization` and its `stdKey`, in
  `EnumerativeCombinatorics/Definitions.lean`; there the label of a cell is the number of cells with
  a smaller key and the result is a semistandard tableau. Destandardization and injectivity
  correspond to `rowStart_le_standardization_and_lt` and `standardization_injOn`, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/Standardization.lean`, which are
  stated for contents that are partitions. That equal entries lie in distinct columns is
  `SkewSemistandardYoungTableau.eq_of_entry_eq_of_snd_eq` there, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/HorizontalStrip.lean`.
-/

public section

namespace TauCeti

open Function

variable {inner outer : YoungDiagram}

namespace SkewSemistandardYoungTableau

/-- The key by which standardization orders the cells: the entry, then the column. -/
private def stdKey (T : SkewSemistandardYoungTableau inner outer)
    (c : ↥(outer.cells \ inner.cells)) : ℕ ×ₗ ℕ :=
  toLex (T c.val.1 c.val.2, c.val.2)

private theorem stdKey_lt_stdKey_iff (T : SkewSemistandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} : T.stdKey a < T.stdKey b ↔
      T a.val.1 a.val.2 < T b.val.1 b.val.2 ∨
        T a.val.1 a.val.2 = T b.val.1 b.val.2 ∧ a.val.2 < b.val.2 :=
  Prod.Lex.toLex_lt_toLex

/-- Equal entries lie in distinct columns, so distinct cells have distinct keys. -/
private theorem stdKey_injective (T : SkewSemistandardYoungTableau inner outer) :
    Injective T.stdKey := by
  intro a b h
  obtain ⟨hT, hj⟩ := Prod.ext_iff.mp (toLex_inj.mp h)
  have ha := Finset.mem_sdiff.mp a.property
  have hb := Finset.mem_sdiff.mp b.property
  refine Subtype.ext (Prod.ext ?_ hj)
  rcases lt_trichotomy a.val.1 b.val.1 with hi | hi | hi
  · exact absurd hj (T.col_lt_of_apply_le hi ha.2 hb.1 hT.ge).ne'
  · exact hi
  · exact absurd hj (T.col_lt_of_apply_le hi hb.2 ha.1 hT.le).ne

/-- The numbering of the cells of a skew tableau by increasing key. -/
private noncomputable def stdLabeling (T : SkewSemistandardYoungTableau inner outer) :
    ↥(outer.cells \ inner.cells) ≃ Fin (outer.card - inner.card) :=
  (Equiv.ofInjective T.stdKey T.stdKey_injective).trans
    (Fintype.orderIsoFinOfCardEq (Set.range T.stdKey) <| by
      rw [Set.card_range_of_injective T.stdKey_injective, Fintype.card_coe,
        YoungDiagram.card_cells_sdiff T.le]).symm.toEquiv

private theorem stdLabeling_lt_stdLabeling_iff (T : SkewSemistandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} :
    T.stdLabeling a < T.stdLabeling b ↔ T.stdKey a < T.stdKey b := by
  simp [stdLabeling, ← Subtype.coe_lt_coe]

/-- The **standardization** of a semistandard skew tableau: the standard tableau of the same shape
that numbers the cells by increasing entry, equal entries being numbered from left to right. -/
noncomputable def standardize (T : SkewSemistandardYoungTableau inner outer) :
    SkewStandardYoungTableau inner outer where
  le := T.le
  labeling := T.stdLabeling
  row_strict' a b hi hj := by
    rw [stdLabeling_lt_stdLabeling_iff, stdKey_lt_stdKey_iff, hi]
    exact (T.row_weak hj (Finset.mem_sdiff.mp b.property).1).lt_or_eq.imp_right (⟨·, hj⟩)
  col_strict' a b hj hi := by
    rw [stdLabeling_lt_stdLabeling_iff, stdKey_lt_stdKey_iff, hj]
    exact .inl (T.col_strict hi (hj ▸ (Finset.mem_sdiff.mp a.property).2)
      (Finset.mem_sdiff.mp b.property).1)

/-- **The order of the labels of the standardization**: the label of `a` is less than that of `b`
exactly when the entry of `a` is less than that of `b`, or the entries are equal and `a` lies to the
left of `b`. -/
theorem standardize_lt_standardize_iff (T : SkewSemistandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} : T.standardize a < T.standardize b ↔
      T a.val.1 a.val.2 < T b.val.1 b.val.2 ∨
        T a.val.1 a.val.2 = T b.val.1 b.val.2 ∧ a.val.2 < b.val.2 :=
  T.stdLabeling_lt_stdLabeling_iff.trans T.stdKey_lt_stdKey_iff

/-- Standardization does not reverse the order of two entries. -/
theorem apply_le_apply_of_standardize_le (T : SkewSemistandardYoungTableau inner outer)
    {a b : ↥(outer.cells \ inner.cells)} (h : T.standardize a ≤ T.standardize b) :
    T a.val.1 a.val.2 ≤ T b.val.1 b.val.2 := by
  contrapose! h
  exact T.standardize_lt_standardize_iff.mpr (.inl h)

/-- **Standardization preserves the comparison of two cells unless the second lies strictly to the
left of the first and not above it**: if `b` lies in a higher row than `a`, or in a weakly larger
column, then the labels of `a` and `b` weakly increase exactly when the entries do. In particular
this holds when `b` comes after `a` in the Knuth reading order, which reads the rows from the bottom
up, each from left to right. -/
theorem standardize_le_standardize_iff_of_row_lt_or_col_le
    (T : SkewSemistandardYoungTableau inner outer) {a b : ↥(outer.cells \ inner.cells)}
    (hab : b.val.1 < a.val.1 ∨ a.val.2 ≤ b.val.2) :
    T.standardize a ≤ T.standardize b ↔ T a.val.1 a.val.2 ≤ T b.val.1 b.val.2 := by
  refine ⟨T.apply_le_apply_of_standardize_le, fun h => not_lt.mp fun hlt => ?_⟩
  obtain ⟨-, hj⟩ := (T.standardize_lt_standardize_iff.mp hlt).resolve_left h.not_gt
  exact hj.not_ge <| hab.elim (fun hi => (T.col_lt_of_apply_le hi (Finset.mem_sdiff.mp b.property).2
    (Finset.mem_sdiff.mp a.property).1 h).le) id

/-- **Characterization of the standardization**: a standard tableau `S` is the standardization of
`T` exactly when its labels increase only from smaller to larger entries of `T`, or from left to
right between equal entries. -/
theorem standardize_eq_iff {T : SkewSemistandardYoungTableau inner outer}
    {S : SkewStandardYoungTableau inner outer} : T.standardize = S ↔
      ∀ a b, S a < S b → T a.val.1 a.val.2 < T b.val.1 b.val.2 ∨
        T a.val.1 a.val.2 = T b.val.1 b.val.2 ∧ a.val.2 < b.val.2 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl a b
    exact T.standardize_lt_standardize_iff.mp
  · -- The relabelling from `S` to the standardization is an increasing permutation of the labels.
    have hmono : StrictMono (S.labeling.symm.trans T.standardize.labeling) := fun x y hxy => by
      simpa using T.standardize_lt_standardize_iff.mpr
        (h (S.labeling.symm x) (S.labeling.symm y) (by simpa using hxy))
    refine SkewStandardYoungTableau.ext fun c => ?_
    simpa using hmono.apply_eq (x := S c)

/-- **Destandardization**: the entry of a cell is less than `k` exactly when its label in the
standardization is less than the number of entries less than `k`. -/
theorem standardize_lt_sum_content_iff (T : SkewSemistandardYoungTableau inner outer)
    (c : ↥(outer.cells \ inner.cells)) (k : ℕ) :
    (T.standardize c : ℕ) < ∑ i ∈ Finset.range k, T.content i ↔ T c.val.1 c.val.2 < k := by
  -- Listed by increasing label, the entries increase weakly.
  have h := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := T.standardize c) (a := k)
    (f := fun x => T (T.standardize.labeling.symm x).val.1 (T.standardize.labeling.symm x).val.2)
    fun x y hxy => T.apply_le_apply_of_standardize_le (by simpa using hxy)
  rw [SkewStandardYoungTableau.labeling_symm_apply_apply] at h
  rw [← h, sum_content_eq_card_filter, Finset.card_equiv T.standardize.labeling.symm
      (t := (outer.cells \ inner.cells).attach.filter fun c => T c.val.1 c.val.2 < k) (by simp),
    Finset.filter_attach (fun c : ℕ × ℕ => T c.1 c.2 < k), Finset.card_map, Finset.card_attach]

/-- **Standardization is injective on the tableaux of a given shape and content.** -/
theorem eq_of_standardize_eq_of_content_eq {T U : SkewSemistandardYoungTableau inner outer}
    (h : T.standardize = U.standardize) (hc : T.content = U.content) : T = U := by
  refine ext_of_mem_sdiff fun i j hij => eq_of_forall_gt_iff fun k => ?_
  rw [← T.standardize_lt_sum_content_iff ⟨(i, j), hij⟩,
    ← U.standardize_lt_sum_content_iff ⟨(i, j), hij⟩, h, hc]

end SkewSemistandardYoungTableau

/-- A standard skew tableau is its own standardization. -/
@[simp]
theorem SkewStandardYoungTableau.standardize_toSemistandard
    (S : SkewStandardYoungTableau inner outer) : S.toSemistandard.standardize = S :=
  SkewSemistandardYoungTableau.standardize_eq_iff.mpr fun a b h => .inl <| by
    simpa only [toSemistandard_apply, Fin.val_fin_lt] using h

namespace SkewStandardYoungTableau

/-- The **destandardization** of a standard skew tableau `T` along a monotone relabelling `f` of
its labels: the semistandard tableau with the entry `f (T c)` in each cell `c` of the skew shape.
It is defined when any two labels with the same image under `f` increase from left to right, and
then its standardization is `T` (`TauCeti.SkewStandardYoungTableau.standardize_destandardize`). -/
def destandardize (T : SkewStandardYoungTableau inner outer) (f : ℕ → ℕ) (hf : Monotone f)
    (hT : ∀ a b, T a < T b → f (T a) = f (T b) → a.val.2 < b.val.2) :
    SkewSemistandardYoungTableau inner outer where
  entry i j := if h : (i, j) ∈ outer.cells \ inner.cells then f (T ⟨(i, j), h⟩) else 0
  le := T.le
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have ha : (i, j₁) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hj.le h₂, h₁⟩
    have hb : (i, j₂) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨h₂, fun h => h₁ (inner.up_left_mem le_rfl hj.le h)⟩
    simpa only [dite_eq_left ha, dite_eq_left hb] using
      hf (Fin.lt_def.mp (T.row_strict ⟨_, ha⟩ ⟨_, hb⟩ rfl hj)).le
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    have ha : (i₁, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hb : (i₂, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨h₂, fun h => h₁ (inner.up_left_mem hi.le le_rfl h)⟩
    have hlt := T.col_strict ⟨_, ha⟩ ⟨_, hb⟩ rfl hi
    rw [dite_eq_left ha, dite_eq_left hb]
    -- Two labels in one column cannot have the same image, as they do not increase to the right.
    exact (hf (Fin.lt_def.mp hlt).le).lt_of_ne fun h => (hT _ _ hlt h).false
  zeros_inner' h := dite_eq_right (fun hc => (Finset.mem_sdiff.mp hc).2 h)
  zeros' h := dite_eq_right (fun hc => h (Finset.mem_sdiff.mp hc).1)

variable {T : SkewStandardYoungTableau inner outer} {f : ℕ → ℕ} {hf : Monotone f}
  {hT : ∀ a b, T a < T b → f (T a) = f (T b) → a.val.2 < b.val.2}

/-- The entry of the destandardization of `T` along `f` in a cell `c` is `f (T c)`. -/
@[simp]
theorem destandardize_apply (c : ↥(outer.cells \ inner.cells)) :
    T.destandardize f hf hT c.val.1 c.val.2 = f (T c) := by
  rw [← SkewSemistandardYoungTableau.entry_eq_coe]
  exact dite_eq_left c.property

/-- **Destandardization is a right inverse of standardization**: the standardization of the
destandardization of `T` is `T`. -/
@[simp]
theorem standardize_destandardize : (T.destandardize f hf hT).standardize = T :=
  SkewSemistandardYoungTableau.standardize_eq_iff.mpr fun a b h => by
    rw [destandardize_apply, destandardize_apply]
    exact (hf (Fin.lt_def.mp h).le).lt_or_eq.imp_right fun he => ⟨he, hT a b h he⟩

end SkewStandardYoungTableau

end TauCeti
