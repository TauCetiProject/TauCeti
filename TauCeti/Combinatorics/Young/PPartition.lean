/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Basic

/-!
# Skew tableaux as P-partitions

The cells of a skew shape `outer / inner`, the subtype `↥(outer.cells \ inner.cells)` of `ℕ × ℕ`,
form a finite poset under the componentwise order: `(i, j) ≤ (i', j')` when the second cell lies
weakly below and weakly to the right of the first. Label these cells by any `γ` that never decreases
from left to right along a row and decreases from top to bottom down each column. Then the
`(P, γ)`-partitions of this poset in the sense of `TauCeti.IsPPartition` are exactly the fillings
of the skew cells that are weakly increasing along rows and strictly increasing down columns,
that is, the semistandard skew tableaux:

* the entries of a semistandard skew tableau form a P-partition
  (`TauCeti.SkewSemistandardYoungTableau.isPPartition`);
* a filling of the skew cells by letters is semistandard exactly when it is a P-partition
  (`TauCeti.isSemistandardFilling_iff_isPPartition`);
* so, composing with `TauCeti.BoundedSkewSSYT.equivFilling`, the semistandard skew tableaux with
  entries below `n` correspond to the P-partitions with values in `Fin n`
  (`TauCeti.BoundedSkewSSYT.pPartitionEquiv`).

One such labelling reads the rows from the bottom up, each from left to right
(`YoungDiagram.bottomUpLabel`).

The linear extensions of the same poset are the standard skew tableaux: a standard skew tableau
is strictly monotone for the componentwise order (`TauCeti.SkewStandardYoungTableau.strictMono`),
and inverting its labelling identifies the standard skew tableaux with the linear extensions
(`TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`).

With the fundamental theorem of P-partitions, these identifications give Gessel's expansion of a
skew Schur polynomial over the standard tableaux of its shape, in
`TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur`.

## Main definitions

* `YoungDiagram.bottomUpLabel`: the labelling of the cells that reads the rows from the bottom up.
* `TauCeti.BoundedSkewSSYT.pPartitionEquiv`: bounded semistandard skew tableaux are P-partitions.
* `TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`: standard skew tableaux are linear
  extensions.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, the proof of Theorem 7.19.7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.

The labelling by rows from the bottom up is adapted from the skew-shape formalization by Jeremy Meza
in Tau Ceti pull request #56448.
-/

public section

open Function

namespace YoungDiagram

/-- The labelling of cells that **reads the rows from the bottom up**, each row from left to right:
the cell `(i, j)` has the label `(i, j)`, compared lexicographically for the reversed order of the
rows. -/
def bottomUpLabel (c : ℕ × ℕ) : ℕᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual c.1, c.2)

/-- The bottom-up label of the cell `(i, j)` is `(i, j)`, in the lexicographic order for the
reversed order of the rows. -/
theorem bottomUpLabel_def (c : ℕ × ℕ) : bottomUpLabel c = toLex (OrderDual.toDual c.1, c.2) := by
  rfl

/-- The bottom-up label of `c` is smaller than that of `d` exactly when `c` lies in a lower row, or
in the same row and further left. -/
@[simp]
theorem bottomUpLabel_lt_bottomUpLabel_iff {c d : ℕ × ℕ} :
    bottomUpLabel c < bottomUpLabel d ↔ d.1 < c.1 ∨ c.1 = d.1 ∧ c.2 < d.2 := by
  simp only [bottomUpLabel, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- The bottom-up label of `c` is at most that of `d` exactly when `c` lies in a lower row, or in
the same row and weakly further left. -/
@[simp]
theorem bottomUpLabel_le_bottomUpLabel_iff {c d : ℕ × ℕ} :
    bottomUpLabel c ≤ bottomUpLabel d ↔ d.1 < c.1 ∨ c.1 = d.1 ∧ c.2 ≤ d.2 := by
  simp only [bottomUpLabel, Prod.Lex.toLex_le_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- Distinct cells have distinct bottom-up labels. -/
theorem bottomUpLabel_injective : Injective bottomUpLabel := fun c d h => by
  simpa only [bottomUpLabel, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj, ← Prod.ext_iff] using h

/-- The bottom-up labels increase from left to right along each row. -/
theorem bottomUpLabel_lt_of_row {c d : ℕ × ℕ} (hrow : c.1 = d.1) (hcol : c.2 < d.2) :
    bottomUpLabel c < bottomUpLabel d :=
  bottomUpLabel_lt_bottomUpLabel_iff.mpr (.inr ⟨hrow, hcol⟩)

/-- The bottom-up labels decrease from top to bottom. -/
theorem bottomUpLabel_lt_of_lt {c d : ℕ × ℕ} (hrow : c.1 < d.1) :
    bottomUpLabel d < bottomUpLabel c :=
  bottomUpLabel_lt_bottomUpLabel_iff.mpr (.inl hrow)

end YoungDiagram

namespace TauCeti

variable {inner outer : YoungDiagram}

variable {L σ : Type*}

/-- A function on the skew cells that weakly increases along each row and strictly increases down
each column is a P-partition, for every labelling `γ` of the cells that never decreases from left to
right along a row. -/
theorem isPPartition_of_rows_cols [LT L] [Preorder σ]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    {g : ↥(outer.cells \ inner.cells) → σ}
    (hr : ∀ c d : ↥(outer.cells \ inner.cells), c.val.1 = d.val.1 → c.val.2 < d.val.2 →
      g c ≤ g d)
    (hc : ∀ c d : ↥(outer.cells \ inner.cells), c.val.2 = d.val.2 → c.val.1 < d.val.1 →
      g c < g d) :
    IsPPartition γ g where
  monotone _ _ hab := (YoungDiagram.apply_le_apply_and_lt_of_le hr hc hab).1
  lt a b hab hγ := by
    refine (YoungDiagram.apply_le_apply_and_lt_of_le hr hc hab.le).2
      (hab.le.1.lt_of_ne fun h => ?_)
    exact hrow a b h ((Prod.lt_iff.mp hab).resolve_left fun h' => h'.1.ne h).2 hγ

/-- **The entries of a semistandard skew tableau form a P-partition** of the skew cells, ordered
componentwise, for every labelling `γ` of the cells that never decreases from left to right along a
row. -/
theorem SkewSemistandardYoungTableau.isPPartition [LT L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    (T : SkewSemistandardYoungTableau inner outer) :
    IsPPartition γ fun c : ↥(outer.cells \ inner.cells) => T c.val.1 c.val.2 :=
  isPPartition_of_rows_cols hrow
    (fun ⟨(_, _), _⟩ ⟨(_, _), hd⟩ h hj => by
      subst h
      exact T.row_weak hj (Finset.mem_sdiff.mp hd).1)
    fun ⟨(_, _), hc⟩ ⟨(_, _), hd⟩ h hi => by
      subst h
      exact T.col_strict hi (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp hd).1

/-- **Semistandard fillings are P-partitions**: for a labelling `γ` of the skew cells of
`outer / inner` that never decreases from left to right along a row and decreases down each column,
a filling of the skew cells by letters is semistandard exactly when it is a `(P, γ)`-partition of
the skew cells, ordered componentwise. -/
theorem isSemistandardFilling_iff_isPPartition {n : ℕ} [LT L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    {f : ↥(outer.cells \ inner.cells) → Fin n} :
    IsSemistandardFilling _ f ↔ IsPPartition γ f := by
  rw [isSemistandardFilling_iff]
  exact ⟨fun hf => isPPartition_of_rows_cols hrow (fun c d => (hf c d).1) fun c d => (hf c d).2,
    fun hf c d => ⟨fun h hj => hf.monotone (Prod.mk_le_mk.mpr ⟨h.le, hj.le⟩),
      fun h hi => hf.lt (Subtype.coe_lt_coe.mp (Prod.lt_iff.mpr (Or.inl ⟨hi, h.le⟩)))
        (hcol c d h hi)⟩⟩

namespace BoundedSkewSSYT

variable {n : ℕ}

/-- **Bounded semistandard skew tableaux are P-partitions**: for a labelling `γ` of the skew cells
of `outer / inner` that never decreases from left to right along a row and decreases down each
column, the semistandard skew tableaux with entries below `n` correspond to the `(P, γ)`-partitions
of the skew cells, ordered componentwise, with values in `Fin n`. A tableau goes to its filling of
the skew cells, as in `TauCeti.BoundedSkewSSYT.equivFilling`. -/
def pPartitionEquiv (hle : inner ≤ outer) [LT L] {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    BoundedSkewSSYT n inner outer ≃
      {f : ↥(outer.cells \ inner.cells) → Fin n // IsPPartition γ f} :=
  (equivFilling hle).trans
    (Equiv.subtypeEquivRight fun _ => isSemistandardFilling_iff_isPPartition hrow hcol)

/-- The P-partition of a bounded skew tableau is its filling of the skew cells. -/
@[simp]
theorem coe_pPartitionEquiv_apply (hle : inner ≤ outer) [LT L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    (T : BoundedSkewSSYT n inner outer) :
    (pPartitionEquiv hle hrow hcol T : ↥(outer.cells \ inner.cells) → Fin n) = toFilling T := by
  rw [pPartitionEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    coe_equivFilling_apply]

/-- The bounded skew tableau of a P-partition is the tableau of the same filling under
`TauCeti.BoundedSkewSSYT.equivFilling`. -/
@[simp]
theorem pPartitionEquiv_symm_apply (hle : inner ≤ outer) [LT L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      ¬ γ b < γ a)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    (f : {f : ↥(outer.cells \ inner.cells) → Fin n // IsPPartition γ f}) :
    (pPartitionEquiv hle hrow hcol).symm f =
      (equivFilling hle).symm ⟨f.val, (isSemistandardFilling_iff_isPPartition hrow hcol).mpr
        f.property⟩ :=
  (rfl)

end BoundedSkewSSYT

namespace SkewStandardYoungTableau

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

end SkewStandardYoungTableau

end TauCeti
