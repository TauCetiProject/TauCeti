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
* a filling of the skew cells by letters is semistandard exactly when it is a P-partition
  (`TauCeti.isSemistandardFilling_iff_isPPartition`);
* so, composing with `TauCeti.BoundedSkewSSYT.equivFilling`, the semistandard skew tableaux with
  entries below `n` correspond to the P-partitions with values in `Fin n`
  (`TauCeti.BoundedSkewSSYT.pPartitionEquiv`).

The linear extensions of the same poset are the standard skew tableaux: a standard skew tableau
is strictly monotone for the componentwise order (`TauCeti.SkewStandardYoungTableau.strictMono`),
and inverting its labelling identifies the standard skew tableaux with the linear extensions
(`TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`).

With the fundamental theorem of P-partitions, these identifications give Gessel's expansion of a
skew Schur polynomial over the standard tableaux of its shape, in
`TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur`.

## Main definitions

* `TauCeti.BoundedSkewSSYT.pPartitionEquiv`: bounded semistandard skew tableaux are P-partitions.
* `TauCeti.SkewStandardYoungTableau.linearExtensionEquiv`: standard skew tableaux are linear
  extensions.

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

variable {L σ : Type*}

/-- Along two skew cells `a ≤ b`, a function on the skew cells that weakly increases along each
row and strictly increases down each column weakly increases, and strictly when `b` lies in a
lower row than `a`. -/
private theorem le_and_lt_of_le [Preorder σ] {g : ↥(outer.cells \ inner.cells) → σ}
    (hr : ∀ c d : ↥(outer.cells \ inner.cells), c.val.1 = d.val.1 → c.val.2 < d.val.2 →
      g c ≤ g d)
    (hc : ∀ c d : ↥(outer.cells \ inner.cells), c.val.2 = d.val.2 → c.val.1 < d.val.1 →
      g c < g d)
    {a b : ↥(outer.cells \ inner.cells)} (hab : a ≤ b) :
    g a ≤ g b ∧ (a.val.1 < b.val.1 → g a < g b) := by
  -- Pass through the cell in the row of `b` and the column of `a`.
  let c : ↥(outer.cells \ inner.cells) :=
    ⟨(b.val.1, a.val.2), YoungDiagram.mk_mem_cells_sdiff_of_le a.property b.property hab⟩
  have hrow : g c ≤ g b := by
    rcases hab.2.lt_or_eq with h | h
    · exact hr c b rfl h
    · exact (congrArg g (Subtype.ext (Prod.ext rfl h) : c = b)).le
  have hcol (h : a.val.1 < b.val.1) : g a < g c := hc a c rfl h
  refine ⟨?_, fun h => (hcol h).trans_le hrow⟩
  rcases hab.1.lt_or_eq with h | h
  · exact (hcol h).le.trans hrow
  · exact (congrArg g (Subtype.ext (Prod.ext h rfl) : a = c)).le.trans hrow

/-- A function on the skew cells that weakly increases along each row and strictly increases down
each column is a P-partition, for every labelling `γ` of the cells that increases along each
row. -/
private theorem isPPartition_of_rows_cols [Preorder L] [Preorder σ]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    {g : ↥(outer.cells \ inner.cells) → σ}
    (hr : ∀ c d : ↥(outer.cells \ inner.cells), c.val.1 = d.val.1 → c.val.2 < d.val.2 →
      g c ≤ g d)
    (hc : ∀ c d : ↥(outer.cells \ inner.cells), c.val.2 = d.val.2 → c.val.1 < d.val.1 →
      g c < g d) :
    IsPPartition γ g where
  monotone _ _ hab := (le_and_lt_of_le hr hc hab).1
  lt a b hab hγ := by
    refine (le_and_lt_of_le hr hc hab.le).2 (hab.le.1.lt_of_ne fun h => ?_)
    exact (hγ.trans (hrow a b h ((Prod.lt_iff.mp hab).resolve_left fun h' => h'.1.ne h).2)).false

/-- **The entries of a semistandard skew tableau form a P-partition** of the skew cells, ordered
componentwise, for every labelling `γ` of the cells that increases along each row. -/
theorem SkewSemistandardYoungTableau.isPPartition [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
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
`outer / inner` that increases along each row and decreases down each column, a filling of the
skew cells by letters is semistandard exactly when it is a `(P, γ)`-partition of the skew cells,
ordered componentwise. -/
theorem isSemistandardFilling_iff_isPPartition {n : ℕ} [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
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
of `outer / inner` that increases along each row and decreases down each column, the
semistandard skew tableaux with entries below `n` correspond to the `(P, γ)`-partitions of the
skew cells, ordered componentwise, with values in `Fin n`. A tableau goes to its filling of the
skew cells, as in `TauCeti.BoundedSkewSSYT.equivFilling`. -/
def pPartitionEquiv (hle : inner ≤ outer) [Preorder L] {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a) :
    BoundedSkewSSYT n inner outer ≃
      {f : ↥(outer.cells \ inner.cells) → Fin n // IsPPartition γ f} :=
  (equivFilling hle).trans
    (Equiv.subtypeEquivRight fun _ => isSemistandardFilling_iff_isPPartition hrow hcol)

/-- The P-partition of a bounded skew tableau is its filling of the skew cells. -/
@[simp]
theorem coe_pPartitionEquiv_apply (hle : inner ≤ outer) [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
    (hcol : ∀ a b : ↥(outer.cells \ inner.cells), a.val.2 = b.val.2 → a.val.1 < b.val.1 →
      γ b < γ a)
    (T : BoundedSkewSSYT n inner outer) :
    (pPartitionEquiv hle hrow hcol T : ↥(outer.cells \ inner.cells) → Fin n) = toFilling T := by
  rw [pPartitionEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    coe_equivFilling_apply]

/-- The bounded skew tableau of a P-partition is the tableau of the same filling under
`TauCeti.BoundedSkewSSYT.equivFilling`. -/
@[simp]
theorem pPartitionEquiv_symm_apply (hle : inner ≤ outer) [Preorder L]
    {γ : ↥(outer.cells \ inner.cells) → L}
    (hrow : ∀ a b : ↥(outer.cells \ inner.cells), a.val.1 = b.val.1 → a.val.2 < b.val.2 →
      γ a < γ b)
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
