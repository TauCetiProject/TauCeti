/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

/-!
# Skew tableaux as P-partitions

The cells of a skew shape `outer / inner`, the subtype `↥(outer.cells \ inner.cells)` of `ℕ × ℕ`,
form a finite poset under the componentwise order: `(i, j) ≤ (i', j')` when the second cell lies
weakly below and weakly to the right of the first. Label these cells by any `γ` that increases
from left to right along each row and decreases from top to bottom down each column. Then the
`(P, γ)`-partitions of this poset in the sense of `TauCeti.IsPPartition` are exactly the fillings
of the skew cells that are weakly increasing along rows and strictly increasing down columns,
that is, the semistandard skew tableaux:

* the entries of a semistandard skew tableau form a P-partition
  (`TauCeti.SkewSemistandardYoungTableau.isPPartition`);
* a P-partition with natural-number values is the filling of a semistandard skew tableau
  (`TauCeti.SkewSemistandardYoungTableau.ofPPartition`);
* so the semistandard skew tableaux with entries below `n` correspond to the P-partitions with
  values in `Fin n` (`TauCeti.BoundedSkewSSYT.pPartitionEquiv`).

The linear extensions of the same poset are the standard skew tableaux: a standard skew tableau
is strictly monotone for the componentwise order (`TauCeti.SkewStandardYoungTableau.strictMono`),
and inverting its labelling identifies the standard skew tableaux with the linear extensions
(`TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`).

Finally, the zero-indexed **descents** of a standard skew tableau are the entries `i` such that
`i + 1` lies in a row strictly below the row of `i`
(`TauCeti.SkewStandardYoungTableau.descents`).

With the fundamental theorem of P-partitions, these identifications give Gessel's expansion of a
skew Schur polynomial over the standard tableaux of its shape, in
`TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur`.

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.ofPPartition`: the semistandard skew tableau filled by a
  P-partition of the skew cells.
* `TauCeti.BoundedSkewSSYT.pPartitionEquiv`: bounded semistandard skew tableaux are P-partitions.
* `TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`: standard skew tableaux are linear
  extensions.
* `TauCeti.SkewStandardYoungTableau.descents`: the descent set of a standard skew tableau.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, the proof of Theorem 7.19.7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
-/

public section

namespace TauCeti

open Function

variable {inner outer : YoungDiagram}

/-- For skew cells `a ≤ b`, the cell in the row of `b` and the column of `a` is a skew cell. -/
private theorem mem_sdiff_of_le {a b : ℕ × ℕ} (ha : a ∈ outer.cells \ inner.cells)
    (hb : b ∈ outer.cells \ inner.cells) (hab : a ≤ b) :
    (b.1, a.2) ∈ outer.cells \ inner.cells := by
  rw [Finset.mem_sdiff] at ha hb ⊢
  exact ⟨outer.up_left_mem le_rfl hab.2 hb.1, fun h => ha.2 (inner.up_left_mem hab.1 le_rfl h)⟩

/-- Two cells `a < b` lie in the same row only if `a` is strictly to the left of `b`. -/
private theorem snd_lt_of_lt_of_fst_eq {a b : ℕ × ℕ} (hab : a < b) (h : a.1 = b.1) :
    a.2 < b.2 :=
  (hab.le.2).lt_of_ne fun h' => hab.ne (Prod.ext h h')

namespace SkewSemistandardYoungTableau

variable {L : Type*}

/-- Along two skew cells `a ≤ b`, the entries of a skew tableau weakly increase, and strictly when
`b` lies in a lower row than `a`. -/
private theorem apply_le_apply_of_le (T : SkewSemistandardYoungTableau inner outer)
    {a b : ℕ × ℕ} (ha : a ∈ outer.cells \ inner.cells) (hb : b ∈ outer.cells \ inner.cells)
    (hab : a ≤ b) :
    T a.1 a.2 ≤ T b.1 b.2 ∧ (a.1 < b.1 → T a.1 a.2 < T b.1 b.2) := by
  -- Pass through the cell in the row of `b` and the column of `a`.
  have hc := (Finset.mem_sdiff.mp (mem_sdiff_of_le ha hb hab)).1
  have hrow : T b.1 a.2 ≤ T b.1 b.2 := T.row_weak_of_le hab.2 (Finset.mem_sdiff.mp hb).1
  have hcol (h : a.1 < b.1) : T a.1 a.2 < T b.1 a.2 :=
    T.col_strict h (Finset.mem_sdiff.mp ha).2 hc
  refine ⟨?_, fun h => (hcol h).trans_le hrow⟩
  rcases hab.1.lt_or_eq with h | h
  · exact (hcol h).le.trans hrow
  · simpa only [h] using hrow

/-- **The entries of a semistandard skew tableau form a P-partition** of the skew cells, ordered
componentwise, for every labelling `γ` of the cells that increases along each row. -/
theorem isPPartition [Preorder L] {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (T : SkewSemistandardYoungTableau inner outer) :
    IsPPartition γ fun c : ↥(outer.cells \ inner.cells) => T c.val.1 c.val.2 where
  monotone a b hab := (T.apply_le_apply_of_le a.property b.property hab).1
  lt a b hab hγ := by
    refine (T.apply_le_apply_of_le a.property b.property hab.le).2 (hab.le.1.lt_of_ne fun h => ?_)
    exact (hγ.trans (hrow a b h (snd_lt_of_lt_of_fst_eq hab h))).false

/-- **The semistandard skew tableau filled by a P-partition**: for a labelling `γ` of the skew
cells that decreases down each column, a `(P, γ)`-partition `f` with natural-number values, on
the skew cells ordered componentwise, is weakly increasing along rows and strictly increasing down
columns. The tableau has entry `f c` on each skew cell `c` and `0` elsewhere. -/
def ofPPartition (hle : inner ≤ outer) [LT L] {γ : ↥(outer.cells \ inner.cells) → L}
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    {f : ↥(outer.cells \ inner.cells) → ℕ} (hf : IsPPartition γ f) :
    SkewSemistandardYoungTableau inner outer where
  entry i j := if h : (i, j) ∈ outer.cells \ inner.cells then f ⟨(i, j), h⟩ else 0
  le := hle
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have ha : (i, j₁) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hj.le h₂, h₁⟩
    have hb : (i, j₂) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨h₂, fun h => h₁ (inner.up_left_mem le_rfl hj.le h)⟩
    rw [dite_eq_left ha, dite_eq_left hb]
    exact hf.monotone (Subtype.mk_le_mk.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩))
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    have ha : (i₁, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hb : (i₂, j) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨h₂, fun h => h₁ (inner.up_left_mem hi.le le_rfl h)⟩
    rw [dite_eq_left ha, dite_eq_left hb]
    exact hf.lt (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_left.mpr hi))
      (hcol ⟨_, ha⟩ ⟨_, hb⟩ rfl hi)
  zeros_inner' h := dite_eq_right fun hc => (Finset.mem_sdiff.mp hc).2 h
  zeros' h := dite_eq_right fun hc => h (Finset.mem_sdiff.mp hc).1

/-- The tableau filled by a P-partition `f` has entry `f c` on each skew cell `c`. -/
@[simp]
theorem ofPPartition_apply (hle : inner ≤ outer) [LT L] {γ : ↥(outer.cells \ inner.cells) → L}
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    {f : ↥(outer.cells \ inner.cells) → ℕ} (hf : IsPPartition γ f)
    (c : ↥(outer.cells \ inner.cells)) : ofPPartition hle hcol hf c.val.1 c.val.2 = f c := by
  rw [← entry_eq_coe]
  exact dite_eq_left c.property

end SkewSemistandardYoungTableau

namespace BoundedSkewSSYT

variable {n : ℕ} {L : Type*}

/-- **Bounded semistandard skew tableaux are P-partitions**: for a labelling `γ` of the skew cells
of `outer / inner` that increases along each row and decreases down each column, the
semistandard skew tableaux with entries below `n` correspond to the `(P, γ)`-partitions of the
skew cells, ordered componentwise, with values in `Fin n`. A tableau goes to its entries on the
skew cells. -/
def pPartitionEquiv (hle : inner ≤ outer) [Preorder L] {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    BoundedSkewSSYT n inner outer ≃
      {f : ↥(outer.cells \ inner.cells) → Fin n // IsPPartition γ f} where
  toFun T := ⟨fun c => ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩,
    (isPPartition_comp_iff (Fin.valOrderEmb n)).mp (T.val.isPPartition hrow)⟩
  invFun f := ⟨SkewSemistandardYoungTableau.ofPPartition hle hcol
      ((isPPartition_comp_iff (Fin.valOrderEmb n)).mpr f.property),
    fun i j h => (SkewSemistandardYoungTableau.ofPPartition_apply hle hcol
      ((isPPartition_comp_iff (Fin.valOrderEmb n)).mpr f.property) ⟨(i, j), h⟩).trans_lt
        (f.val ⟨(i, j), h⟩).isLt⟩
  left_inv T := BoundedSkewSSYT.ext fun i j h =>
    SkewSemistandardYoungTableau.ofPPartition_apply hle hcol (T.val.isPPartition hrow) ⟨(i, j), h⟩
  right_inv f := Subtype.ext <| funext fun c => Fin.ext <|
    SkewSemistandardYoungTableau.ofPPartition_apply hle hcol
      ((isPPartition_comp_iff (Fin.valOrderEmb n)).mpr f.property) c

/-- The P-partition of a bounded skew tableau takes, on each skew cell, the entry of the tableau
there. -/
@[simp]
theorem coe_pPartitionEquiv_apply (hle : inner ≤ outer) [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    (T : BoundedSkewSSYT n inner outer) (c : ↥(outer.cells \ inner.cells)) :
    ((pPartitionEquiv hle hrow hcol T).val c : ℕ) = T.val c.val.1 c.val.2 := by
  rfl

/-- The bounded skew tableau of a P-partition `f` has entry `f c` on each skew cell `c`. -/
@[simp]
theorem pPartitionEquiv_symm_apply (hle : inner ≤ outer) [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    (f : {f : ↥(outer.cells \ inner.cells) → Fin n // IsPPartition γ f})
    (c : ↥(outer.cells \ inner.cells)) :
    ((pPartitionEquiv hle hrow hcol).symm f).val c.val.1 c.val.2 = f.val c :=
  SkewSemistandardYoungTableau.ofPPartition_apply hle hcol
    ((isPPartition_comp_iff (Fin.valOrderEmb n)).mpr f.property) c

end BoundedSkewSSYT

namespace SkewStandardYoungTableau

/-- **A standard skew tableau is strictly monotone** on the skew cells, ordered componentwise:
its labels increase from a cell to every cell weakly below and weakly to the right of it. -/
theorem strictMono (T : SkewStandardYoungTableau inner outer) : StrictMono T := by
  intro a b hab
  rcases hab.le.1.lt_or_eq with h | h
  · -- Pass through the cell `c` in the row of `b` and the column of `a`.
    let c : ↥(outer.cells \ inner.cells) :=
      ⟨(b.val.1, a.val.2), mem_sdiff_of_le a.property b.property hab.le⟩
    refine (T.col_strict a c rfl h).trans_le ?_
    rcases hab.le.2.lt_or_eq with h' | h'
    · exact (T.row_strict c b rfl h').le
    · exact (congrArg T (Subtype.ext (Prod.ext rfl h') : c = b)).le
  · exact T.row_strict a b h (snd_lt_of_lt_of_fst_eq hab h)

/-- **Standard skew tableaux are linear extensions**: for `inner ≤ outer`, inverting the labelling
identifies the standard tableaux of shape `outer / inner` with the linear extensions of the skew
cells ordered componentwise, that is, with the bijections `w : Fin (|outer| - |inner|) ≃ cells`
whose inverse `w.symm` is strictly monotone. -/
def linearExtensionEquiv (hle : inner ≤ outer) :
    SkewStandardYoungTableau inner outer ≃
      {w : Fin (outer.card - inner.card) ≃ ↥(outer.cells \ inner.cells) // StrictMono w.symm} where
  toFun T := ⟨T.labeling.symm, T.strictMono⟩
  invFun w :=
    { le := hle
      labeling := w.val.symm
      row_strict' := fun _ _ hi hj => w.property (Subtype.coe_lt_coe.mp
        (Prod.lt_iff.mpr (Or.inr ⟨hi.le, hj⟩)))
      col_strict' := fun _ _ hj hi => w.property (Subtype.coe_lt_coe.mp
        (Prod.lt_iff.mpr (Or.inl ⟨hi, hj.le⟩))) }
  left_inv _ := SkewStandardYoungTableau.ext fun _ => rfl
  right_inv w := Subtype.ext w.val.symm_symm

/-- The linear extension of a standard skew tableau is its inverse labelling. -/
@[simp]
theorem coe_linearExtensionEquiv_apply (hle : inner ≤ outer)
    (T : SkewStandardYoungTableau inner outer) :
    (linearExtensionEquiv hle T : Fin (outer.card - inner.card) ≃ ↥(outer.cells \ inner.cells)) =
      T.labeling.symm := by
  rfl

/-- The standard skew tableau of a linear extension `w` labels the cells by `w.symm`. -/
@[simp]
theorem labeling_linearExtensionEquiv_symm_apply (hle : inner ≤ outer)
    (w : {w : Fin (outer.card - inner.card) ≃ ↥(outer.cells \ inner.cells) // StrictMono w.symm}) :
    ((linearExtensionEquiv hle).symm w).labeling = w.val.symm := by
  rfl

/-- The zero-indexed **descents** of a standard skew tableau `T`: the labels `i` such that the
cell labelled `i + 1` lies in a row strictly below the row of the cell labelled `i`. -/
def descents (T : SkewStandardYoungTableau inner outer) : Finset ℕ :=
  (Finset.range (outer.card - inner.card)).filter fun i =>
    ∃ c c' : ↥(outer.cells \ inner.cells), (T c : ℕ) = i ∧ (T c' : ℕ) = i + 1 ∧ c.val.1 < c'.val.1

/-- `i` is a descent of `T` when the cell labelled `i + 1` lies in a row strictly below the row of
the cell labelled `i`. -/
@[simp]
theorem mem_descents (T : SkewStandardYoungTableau inner outer) {i : ℕ} :
    i ∈ T.descents ↔ ∃ c c' : ↥(outer.cells \ inner.cells),
      (T c : ℕ) = i ∧ (T c' : ℕ) = i + 1 ∧ c.val.1 < c'.val.1 := by
  rw [descents, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨c, -, rfl, -, -⟩
  exact (T c).isLt

/-- For consecutive labels `i` and `j = i + 1`, `i` is a descent of `T` exactly when the cell
labelled `j` lies in a row strictly below the row of the cell labelled `i`. -/
theorem mem_descents_iff_labeling_symm (T : SkewStandardYoungTableau inner outer)
    {i j : Fin (outer.card - inner.card)} (hij : (j : ℕ) = i + 1) :
    (i : ℕ) ∈ T.descents ↔ (T.labeling.symm i).val.1 < (T.labeling.symm j).val.1 := by
  rw [mem_descents]
  refine ⟨fun ⟨c, c', hc, hc', h⟩ => ?_, fun h => ⟨_, _,
    congrArg Fin.val (T.labeling.apply_symm_apply i),
    (congrArg Fin.val (T.labeling.apply_symm_apply j)).trans hij, h⟩⟩
  rwa [T.labeling.symm_apply_eq.mpr (Fin.ext hc.symm),
    T.labeling.symm_apply_eq.mpr (Fin.ext (hc'.trans hij.symm).symm)]

end SkewStandardYoungTableau

end TauCeti
