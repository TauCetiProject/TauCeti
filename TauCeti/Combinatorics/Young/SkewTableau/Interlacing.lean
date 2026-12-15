/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.SkewTableau.Basic
import TauCeti.Combinatorics.Young.Sublevel

/-!
# Erasing the largest letter of a skew tableau

Erasing the largest letter is the skew form of the branching of tableaux. In a skew tableau of
shape `ν / λ` in the letters `{0, …, n}`, the cells of `λ` together with the cells carrying a letter
below `n` form a diagram `κ` with `λ ≤ κ` and `ν / κ` a horizontal strip
(`TauCeti.BoundedSkewSSYT.interlacedBy_restrictShape`), and what remains is a skew tableau of shape
`κ / λ` in the letters `{0, …, n - 1}`. Conversely, filling a horizontal strip with the letter `n`
extends such a tableau (`TauCeti.BoundedSkewSSYT.fiberEquiv`). This follows the straight-shape
branching bijection `TauCeti.BoundedSSYT.fiberEquiv`, whose sub-shape now also contains `λ`.

## Main definitions

* `TauCeti.BoundedSkewSSYT.restrictShape`, `TauCeti.BoundedSkewSSYT.restrict`,
  `TauCeti.BoundedSkewSSYT.extend`: erasing the largest letter of a bounded skew tableau, and
  putting it back on a horizontal strip.

## Main results

* `TauCeti.BoundedSkewSSYT.fiberEquiv`, `TauCeti.BoundedSkewSSYT.sum_eq_sum_interlacingShapes`:
  the skew tableaux in the letters `{0, …, n}` are the skew tableaux in `{0, …, n - 1}` on the
  shapes interlacing the outer diagram.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 5.1 and 5.2.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.10.
-/

public section

namespace TauCeti

namespace BoundedSkewSSYT

variable {n : ℕ} {inner outer : YoungDiagram}

/-- **The sub-shape of small entries** of a skew tableau in the letters `{0, …, n}`: the cells of
`outer` that lie in `inner` or carry a letter smaller than the top letter `n`. It is a Young
diagram because the entries increase weakly to the right and downwards. -/
def restrictShape (T : BoundedSkewSSYT (n + 1) inner outer) : YoungDiagram :=
  outer.strictSublevel (fun c => if c.val ∈ inner then 0 else T.val c.val.1 c.val.2 + 1)
    (fun c d hcd => by
      dsimp only
      by_cases hc : c.val ∈ inner
      · rw [ite_eq_left hc]
        exact Nat.zero_le _
      · have hd : d.val ∉ inner := fun hd => hc (inner.isLowerSet hcd hd)
        rw [ite_eq_right hc, ite_eq_right hd]
        exact Nat.succ_le_succ
          (T.val.entry_le_of_le hcd.1 hcd.2 d.property))
    (n + 1)

@[simp]
theorem mem_restrictShape {T : BoundedSkewSSYT (n + 1) inner outer} {i j : ℕ} :
    (i, j) ∈ restrictShape T ↔ (i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ T.val i j < n) := by
  refine (_root_.YoungDiagram.mem_strictSublevel (hf := _)).trans ?_
  dsimp only
  constructor
  · rintro ⟨hc, hlt⟩
    refine ⟨hc, ?_⟩
    by_cases hi : (i, j) ∈ inner
    · exact Or.inl hi
    · rw [ite_eq_right hi] at hlt
      exact Or.inr (by omega)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    by_cases hi : (i, j) ∈ inner
    · rw [ite_eq_left hi]
      exact Nat.succ_pos n
    · rw [ite_eq_right hi]
      have := h.resolve_left hi
      omega

/-- Reading the defining property of `TauCeti.BoundedSkewSSYT.restrictShape` off an equation
naming it. -/
theorem mem_iff_of_restrictShape_eq {T : BoundedSkewSSYT (n + 1) inner outer} {ν : YoungDiagram}
    (hν : restrictShape T = ν) {i j : ℕ} :
    (i, j) ∈ ν ↔ (i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ T.val i j < n) := by
  subst hν
  exact mem_restrictShape

/-- The sub-shape of small entries contains the inner diagram. -/
theorem le_restrictShape (T : BoundedSkewSSYT (n + 1) inner outer) : inner ≤ restrictShape T := by
  rintro ⟨i, j⟩ hc
  exact mem_restrictShape.mpr ⟨T.val.le hc, Or.inl hc⟩

/-- The sub-shape of small entries is contained in the outer diagram. -/
theorem restrictShape_le (T : BoundedSkewSSYT (n + 1) inner outer) : restrictShape T ≤ outer := by
  rintro ⟨i, j⟩ hc
  exact (mem_restrictShape.mp hc).1

/-- **The sub-shape of small entries interlaces the outer diagram.** A cell of `outer` in row
`i + 1` outside `inner` carries a letter at most `n`, so by column strictness the cell above it
carries a letter smaller than `n`; this is the inequality `outerᵢ₊₁ ≤ νᵢ`. -/
theorem interlacedBy_restrictShape (T : BoundedSkewSSYT (n + 1) inner outer) :
    YoungDiagram.InterlacedBy outer (restrictShape T) :=
  YoungDiagram.interlacedBy_iff.mpr fun i =>
    ⟨_root_.YoungDiagram.le_rowLen_iff_forall_mem.mpr fun j hj => by
      have hc : (i + 1, j) ∈ outer := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj
      have hc' : (i, j) ∈ outer := outer.up_left_mem (Nat.le_succ i) le_rfl hc
      refine mem_restrictShape.mpr ⟨hc', ?_⟩
      by_cases hi : (i, j) ∈ inner
      · exact Or.inl hi
      · have hi' : (i + 1, j) ∉ inner := fun h => hi (inner.up_left_mem (Nat.le_succ i) le_rfl h)
        have hlt : T.val i j < T.val (i + 1) j := T.val.col_strict (Nat.lt_succ_self i) hi hc
        have hbound : T.val (i + 1) j < n + 1 := T.entry_lt (by simp [hc, hi'])
        exact Or.inr (by omega),
    _root_.YoungDiagram.rowLen_le_of_le (restrictShape_le T) i⟩

/-- The sub-shape of small entries is one of the shapes interlacing the outer diagram. -/
theorem restrictShape_mem_interlacingShapes (T : BoundedSkewSSYT (n + 1) inner outer) :
    restrictShape T ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer :=
  YoungDiagram.mem_interlacingShapes.mpr ⟨interlacedBy_restrictShape T,
    _root_.YoungDiagram.colLen_le_of_le (restrictShape_le T) 0⟩

/-- **Erasing the top letter, as a filling**: keep the entries on the sub-shape `ν` of small
entries and drop the rest. Only the bounded form `TauCeti.BoundedSkewSSYT.restrict` is part of the
interface. -/
private def restrictTableau (T : BoundedSkewSSYT (n + 1) inner outer) (ν : YoungDiagram)
    (hν : restrictShape T = ν) : SkewSemistandardYoungTableau inner ν where
  entry := fun i j => if (i, j) ∈ ν then T.val i j else 0
  le := hν ▸ le_restrictShape T
  row_weak' := fun {i j₁ j₂} hj _ hc => by
    have hc₁ : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le hc
    rw [ite_eq_left hc₁, ite_eq_left hc]
    exact T.val.row_weak hj ((mem_iff_of_restrictShape_eq hν).mp hc).1
  col_strict' := fun {i₁ i₂ j} hi hn hc => by
    have hc₁ : (i₁, j) ∈ ν := ν.up_left_mem hi.le le_rfl hc
    rw [ite_eq_left hc₁, ite_eq_left hc]
    exact T.val.col_strict hi hn ((mem_iff_of_restrictShape_eq hν).mp hc).1
  zeros_inner' := fun {i j} hc => by
    split_ifs
    · exact T.val.zeros_of_mem_inner hc
    · rfl
  zeros' := fun {_ _} hc => ite_eq_right hc

/-- The entries of the filling underlying `TauCeti.BoundedSkewSSYT.restrict`. -/
private theorem restrictTableau_apply (T : BoundedSkewSSYT (n + 1) inner outer)
    (ν : YoungDiagram) (hν : restrictShape T = ν) (i j : ℕ) :
    restrictTableau T ν hν i j = if (i, j) ∈ ν then T.val i j else 0 :=
  (rfl)

/-- **Erasing the top letter**: a skew tableau of shape `outer / inner` in the letters
`{0, …, n}` restricts to a skew tableau of shape `ν / inner` in the letters `{0, …, n - 1}`, where
`ν` is its sub-shape of small entries. The shape is passed as a parameter, together with the
equation identifying it, so that the result lives in a type that does not depend on `T`. -/
def restrict (T : BoundedSkewSSYT (n + 1) inner outer) (ν : YoungDiagram)
    (hν : restrictShape T = ν) : BoundedSkewSSYT n inner ν :=
  ⟨restrictTableau T ν hν, fun i j hc => by
    obtain ⟨hcν, hci⟩ := Finset.mem_sdiff.mp hc
    rw [_root_.YoungDiagram.mem_cells] at hcν hci
    rw [restrictTableau_apply, ite_eq_left hcν]
    exact ((mem_iff_of_restrictShape_eq hν).mp hcν).2.resolve_left hci⟩

/-- The entries of a restricted skew tableau. -/
@[simp]
theorem restrict_apply (T : BoundedSkewSSYT (n + 1) inner outer) (ν : YoungDiagram)
    (hν : restrictShape T = ν) (i j : ℕ) :
    (restrict T ν hν).val i j = if (i, j) ∈ ν then T.val i j else 0 :=
  restrictTableau_apply T ν hν i j

/-- **Restoring the top letter, as a filling**: keep the entries of `T` on `ν` and write the letter
`n` on every cell of `outer / ν`. Columns stay strict because `ν` interlaces `outer`, so that no
column of `outer / ν` holds two cells. Only the bounded form `TauCeti.BoundedSkewSSYT.extend` is
part of the interface. -/
private def extendTableau {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) : SkewSemistandardYoungTableau inner outer where
  entry := fun i j => if (i, j) ∈ ν then T.val i j else if (i, j) ∈ outer then n else 0
  le := T.val.le.trans h.le
  row_weak' := fun {i j₁ j₂} hj hn hc => by
    by_cases hc₂ : (i, j₂) ∈ ν
    · have hc₁ : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le hc₂
      rw [ite_eq_left hc₁, ite_eq_left hc₂]
      exact T.val.row_weak hj hc₂
    · rw [ite_eq_right hc₂, ite_eq_left hc]
      by_cases hc₁ : (i, j₁) ∈ ν
      · rw [ite_eq_left hc₁]
        exact (T.entry_lt (by simp [hc₁, hn])).le
      · rw [ite_eq_right hc₁, ite_eq_left (outer.up_left_mem le_rfl hj.le hc)]
  col_strict' := fun {i₁ i₂ j} hi hn hc => by
    have hc₁ : (i₁, j) ∈ ν := h.mem_of_lt hi hc
    rw [ite_eq_left hc₁]
    by_cases hc₂ : (i₂, j) ∈ ν
    · rw [ite_eq_left hc₂]
      exact T.val.col_strict hi hn hc₂
    · rw [ite_eq_right hc₂, ite_eq_left hc]
      exact T.entry_lt (by simp [hc₁, hn])
  zeros_inner' := fun {i j} hc => by
    rw [ite_eq_left (T.val.le hc)]
    exact T.val.zeros_of_mem_inner hc
  zeros' := fun {i j} hc => by
    rw [ite_eq_right fun hν => hc (h.le hν), ite_eq_right hc]

/-- The entries of the filling underlying `TauCeti.BoundedSkewSSYT.extend`. -/
private theorem extendTableau_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) (i j : ℕ) :
    extendTableau h T i j = if (i, j) ∈ ν then T.val i j else if (i, j) ∈ outer then n else 0 :=
  (rfl)

/-- **Restoring the top letter**: filling every cell of `outer / ν` with the letter `n` turns a
skew tableau of shape `ν / inner` in `n` letters into a skew tableau of shape `outer / inner` in
`n + 1` letters. -/
def extend {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) : BoundedSkewSSYT (n + 1) inner outer :=
  ⟨extendTableau h T, fun i j hc => by
    obtain ⟨hco, hci⟩ := Finset.mem_sdiff.mp hc
    rw [_root_.YoungDiagram.mem_cells] at hco hci
    rw [extendTableau_apply]
    by_cases hcν : (i, j) ∈ ν
    · rw [ite_eq_left hcν]
      exact Nat.lt_succ_of_lt (T.entry_lt (by simp [hcν, hci]))
    · rw [ite_eq_right hcν, ite_eq_left hco]
      exact Nat.lt_succ_self n⟩

/-- The entries of an extended skew tableau. -/
@[simp]
theorem extend_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) (i j : ℕ) :
    (extend h T).val i j = if (i, j) ∈ ν then T.val i j else if (i, j) ∈ outer then n else 0 :=
  extendTableau_apply h T i j

/-- Restoring the top letter on the cells of `outer / ν` gives back `ν` as the sub-shape of small
entries. -/
@[simp]
theorem restrictShape_extend {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) : restrictShape (extend h T) = ν := by
  ext ⟨i, j⟩
  rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_cells, mem_restrictShape, extend_apply]
  by_cases hcν : (i, j) ∈ ν
  · rw [ite_eq_left hcν]
    refine iff_of_true ⟨h.le hcν, ?_⟩ hcν
    by_cases hci : (i, j) ∈ inner
    · exact Or.inl hci
    · exact Or.inr (T.entry_lt (by simp [hcν, hci]))
  · rw [ite_eq_right hcν]
    refine iff_of_false ?_ hcν
    rintro ⟨hco, hci | hlt⟩
    · exact hcν (T.val.le hci)
    · rw [ite_eq_left hco] at hlt
      exact lt_irrefl n hlt

/-- **The skew branching bijection, fibrewise.** The skew tableaux of shape `outer / inner` in the
letters `{0, …, n}` whose sub-shape of small entries is a given `ν` are exactly the skew tableaux
of shape `ν / inner` in the letters `{0, …, n - 1}`: erasing and restoring the top letter are
mutually inverse. -/
def fiberEquiv {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν) :
    {T : BoundedSkewSSYT (n + 1) inner outer // restrictShape T = ν} ≃
      BoundedSkewSSYT n inner ν where
  toFun T := restrict T.val ν T.property
  invFun T := ⟨extend h T, restrictShape_extend h T⟩
  left_inv := by
    rintro ⟨T, hT⟩
    refine Subtype.ext (ext fun i j hc => ?_)
    rw [extend_apply, restrict_apply]
    by_cases hν : (i, j) ∈ ν
    · rw [ite_eq_left hν, ite_eq_left hν]
    · rw [ite_eq_right hν]
      by_cases hμ : (i, j) ∈ outer
      · rw [ite_eq_left hμ]
        obtain ⟨-, hci⟩ := Finset.mem_sdiff.mp hc
        rw [_root_.YoungDiagram.mem_cells] at hci
        have hnot : ¬ T.val i j < n := fun hlt =>
          hν ((mem_iff_of_restrictShape_eq hT).mpr ⟨hμ, Or.inr hlt⟩)
        have hlt := T.entry_lt (i := i) (j := j) (by simp [hμ, hci])
        exact (show T.val i j = n by omega).symm
      · rw [ite_eq_right hμ]
        exact (T.val.zeros hμ).symm
  right_inv := by
    intro T
    refine ext fun i j hc => ?_
    rw [restrict_apply, extend_apply]
    obtain ⟨hcν, -⟩ := Finset.mem_sdiff.mp hc
    rw [_root_.YoungDiagram.mem_cells] at hcν
    rw [ite_eq_left hcν, ite_eq_left hcν]

/-- The skew branching bijection erases the top letter. -/
@[simp]
theorem fiberEquiv_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : {T : BoundedSkewSSYT (n + 1) inner outer // restrictShape T = ν}) :
    fiberEquiv h T = restrict T.val ν T.property :=
  (rfl)

/-- The inverse of the skew branching bijection restores the top letter. -/
@[simp]
theorem fiberEquiv_symm_apply {ν : YoungDiagram} (h : YoungDiagram.InterlacedBy outer ν)
    (T : BoundedSkewSSYT n inner ν) :
    (fiberEquiv h).symm T = ⟨extend h T, restrictShape_extend h T⟩ :=
  (rfl)

/-- **The skew branching decomposition of a sum over tableaux**: summing over the skew tableaux of
shape `outer / inner` in the letters `{0, …, n}` is summing, over the shapes `ν` interlacing
`outer`, over the skew tableaux of shape `ν / inner` in the letters `{0, …, n - 1}`. -/
theorem sum_eq_sum_interlacingShapes {M : Type*} [AddCommMonoid M] (n : ℕ)
    (inner outer : YoungDiagram) (f : ∀ ν : YoungDiagram, BoundedSkewSSYT n inner ν → M) :
    ∑ T : BoundedSkewSSYT (n + 1) inner outer, f (restrictShape T) (restrict T _ rfl) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer,
        ∑ T : BoundedSkewSSYT n inner ν, f ν T := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun T _ => restrictShape_mem_interlacingShapes T)
    (fun T => f (restrictShape T) (restrict T (restrictShape T) rfl))]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.sum_subtype (p := fun T : BoundedSkewSSYT (n + 1) inner outer => restrictShape T = ν)
    _ (fun T => by simp)]
  refine Fintype.sum_equiv (fiberEquiv (YoungDiagram.mem_interlacingShapes.mp hν).1) _ _
    fun T => ?_
  obtain ⟨T, hT⟩ := T
  subst hT
  rfl

end BoundedSkewSSYT

end TauCeti
