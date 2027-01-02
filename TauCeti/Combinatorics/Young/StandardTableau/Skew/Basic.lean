/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

/-!
# Standard skew Young tableaux

A standard tableau of skew shape `outer / inner` labels its cells bijectively by
`Fin (outer.card - inner.card)`, increasingly along rows and columns. These are the
standard tableaux used in standardisation and jeu de taquin. The containment of diagrams
is part of the data; no comparisons are imposed across cells removed by the inner shape.

This file supplies the finite carrier, its embedding into semistandard skew tableaux,
transposition, and the entry-preserving equivalence with `StandardYoungTableau` when the
inner diagram is empty. Transposition preserves the numeric labels and exchanges the
row and column conditions.

A standard skew tableau is strictly monotone for the componentwise order on the skew cells
(`TauCeti.SkewStandardYoungTableau.strictMono`).

Relabelling a standard skew tableau along a monotone map, under which labels with the same image
increase from left to right, gives a semistandard skew tableau
(`TauCeti.SkewStandardYoungTableau.destandardize`). The embedding into semistandard skew tableaux
is the case of the identity map (`TauCeti.SkewStandardYoungTableau.toSemistandard`).

The embedding into semistandard skew tableaux identifies the standard tableaux with the
semistandard ones of *standard content*, using each of the letters `0, …, |outer| - |inner| - 1`
once and no other letter (`TauCeti.SkewStandardYoungTableau.toSemistandardEquiv`): such a
tableau labels the skew cells bijectively, and a row in which no letter repeats increases
strictly. For a straight shape `μ` with `n` cells this says that the Kostka number
`K_{μ (1ⁿ)}` is the number of standard tableaux of shape `μ` (`TauCeti.kostkaNumber_ones`).

A semistandard skew tableau with the same content as a standard one, possibly of another shape, has
standard content (`TauCeti.SkewStandardYoungTableau.coe_content_eq_of_content_eq`). So an operation
that preserves the content takes standard tableaux to standard tableaux.

## References

* W. Fulton, *Young Tableaux*, Sections 1.1 and 2.1.
-/

public section

namespace TauCeti

/-- A standard tableau of skew shape `outer / inner`: a bijective labeling of the skew
cells by consecutive labels starting at zero, strictly increasing in rows and columns. -/
structure SkewStandardYoungTableau (inner outer : YoungDiagram) where
  /-- The inner diagram is contained in the outer diagram. -/
  le : inner ≤ outer
  /-- The bijective labeling of the skew cells. -/
  labeling : ↥(outer.cells \ inner.cells) ≃ Fin (outer.card - inner.card)
  /-- Labels increase along rows of the skew shape. -/
  row_strict' : ∀ (a b : ↥(outer.cells \ inner.cells)),
    a.val.1 = b.val.1 → a.val.2 < b.val.2 → labeling a < labeling b
  /-- Labels increase down columns of the skew shape. -/
  col_strict' : ∀ (a b : ↥(outer.cells \ inner.cells)),
    a.val.2 = b.val.2 → a.val.1 < b.val.1 → labeling a < labeling b

namespace SkewStandardYoungTableau

variable {inner outer : YoungDiagram}

instance : FunLike (SkewStandardYoungTableau inner outer)
    ↥(outer.cells \ inner.cells) (Fin (outer.card - inner.card)) where
  coe T := T.labeling
  coe_injective T U h := by
    cases T
    cases U
    congr
    exact Equiv.ext (congrFun h)

/-- Evaluating the underlying labeling agrees with evaluating the tableau. -/
@[simp]
theorem labeling_apply (T : SkewStandardYoungTableau inner outer)
    (c : ↥(outer.cells \ inner.cells)) : T.labeling c = T c :=
  (rfl)

/-- The cell with the label `k` has the label `k`. -/
@[simp]
theorem apply_labeling_symm (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card)) : T (T.labeling.symm k) = k :=
  T.labeling.apply_symm_apply k

/-- The cell with the label of `c` is `c`. -/
@[simp]
theorem labeling_symm_apply_apply (T : SkewStandardYoungTableau inner outer)
    (c : ↥(outer.cells \ inner.cells)) : T.labeling.symm (T c) = c :=
  T.labeling.symm_apply_apply c

/-- Standard skew tableaux are determined by their labels on the skew cells. -/
@[ext]
theorem ext {T U : SkewStandardYoungTableau inner outer} (h : ∀ c, T c = U c) : T = U :=
  DFunLike.ext T U h

/-- Each label occurs exactly once. -/
theorem bijective (T : SkewStandardYoungTableau inner outer) : Function.Bijective T :=
  T.labeling.bijective

/-- Labels increase along rows. -/
theorem row_strict (T : SkewStandardYoungTableau inner outer)
    (a b : ↥(outer.cells \ inner.cells)) (hi : a.val.1 = b.val.1) (hj : a.val.2 < b.val.2) :
    T a < T b :=
  T.row_strict' a b hi hj

/-- Labels increase down columns. -/
theorem col_strict (T : SkewStandardYoungTableau inner outer)
    (a b : ↥(outer.cells \ inner.cells)) (hj : a.val.2 = b.val.2) (hi : a.val.1 < b.val.1) :
    T a < T b :=
  T.col_strict' a b hj hi

/-- **A standard skew tableau is strictly monotone** on the skew cells, ordered componentwise:
its labels increase from a cell to every cell weakly below and weakly to the right of it. -/
theorem strictMono (T : SkewStandardYoungTableau inner outer) : StrictMono T := by
  intro a b hab
  rcases hab.le.1.lt_or_eq with h | h
  · exact (YoungDiagram.apply_le_apply_and_lt_of_le (fun c d hi hj => (T.row_strict c d hi hj).le)
      T.col_strict hab.le).2 h
  · exact T.row_strict a b h ((Prod.lt_iff.mp hab).resolve_left fun h' => h'.1.ne h).2

/-- There are finitely many standard tableaux of a fixed skew shape. -/
noncomputable instance : Fintype (SkewStandardYoungTableau inner outer) :=
  FunLike.fintype _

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

/-- The entry of the destandardization of `T` along `f` in a cell `c` is `f (T c)`. -/
@[simp]
theorem destandardize_apply {T : SkewStandardYoungTableau inner outer} {f : ℕ → ℕ}
    {hf : Monotone f} {hT : ∀ a b, T a < T b → f (T a) = f (T b) → a.val.2 < b.val.2}
    (c : ↥(outer.cells \ inner.cells)) :
    T.destandardize f hf hT c.val.1 c.val.2 = f (T c) := by
  rw [← SkewSemistandardYoungTableau.entry_eq_coe]
  exact dite_eq_left c.property

/-- Forget standardness, retaining the numeric labels and filling all other cells by zero. -/
def toSemistandard (T : SkewStandardYoungTableau inner outer) :
    SkewSemistandardYoungTableau inner outer :=
  T.destandardize id monotone_id fun _ _ h he => absurd (Fin.ext he) h.ne

/-- Forgetting standardness preserves the entry on each skew cell. -/
@[simp]
theorem toSemistandard_apply (T : SkewStandardYoungTableau inner outer)
    (c : ↥(outer.cells \ inner.cells)) : T.toSemistandard c.val.1 c.val.2 = (T c).val :=
  destandardize_apply c

/-- Forgetting standardness loses no information. -/
theorem toSemistandard_injective :
    Function.Injective (toSemistandard (inner := inner) (outer := outer)) := by
  intro T U h
  apply ext
  intro c
  apply Fin.ext
  simpa only [toSemistandard_apply] using congrArg (fun S => S c.val.1 c.val.2) h

/-- Each label below the size of the skew shape occurs once, and no other label occurs. -/
@[simp]
theorem content_toSemistandard (T : SkewStandardYoungTableau inner outer) (k : ℕ) :
    T.toSemistandard.content k = if k < outer.card - inner.card then 1 else 0 := by
  rw [SkewSemistandardYoungTableau.content_apply]
  by_cases hk : k < outer.card - inner.card
  · rw [ite_eq_left hk, Finset.card_eq_one]
    refine ⟨(T.labeling.symm ⟨k, hk⟩).val, ?_⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, h⟩
      have he : T ⟨c, hc⟩ = ⟨k, hk⟩ := Fin.ext ((toSemistandard_apply T ⟨c, hc⟩).symm.trans h)
      rw [← he, labeling_symm_apply_apply]
    · rintro rfl
      exact ⟨(T.labeling.symm ⟨k, hk⟩).property, by
        rw [toSemistandard_apply, apply_labeling_symm]⟩
  · rw [ite_eq_right hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc h
    have he := toSemistandard_apply T ⟨c, hc⟩
    exact hk (h ▸ he ▸ (T ⟨c, hc⟩).isLt)

/-- A semistandard skew tableau with the content of a standard one, of any shape, has standard
content: it uses each letter below its number of cells once, and no other letter. -/
theorem coe_content_eq_of_content_eq {inner' outer' : YoungDiagram}
    (T : SkewStandardYoungTableau inner outer) {S : SkewSemistandardYoungTableau inner' outer'}
    (h : S.content = T.toSemistandard.content) :
    ⇑S.content = fun k => if k < outer'.card - inner'.card then 1 else 0 := by
  rw [← S.sum_content, h, SkewSemistandardYoungTableau.sum_content]
  exact funext T.content_toSemistandard

section OfSemistandard

/-- A skew tableau using each letter below the number of skew cells once, and no other letter,
labels its skew cells by those letters. -/
private theorem apply_lt_of_content_eq {T : SkewSemistandardYoungTableau inner outer}
    (hT : ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0)
    (c : ↥(outer.cells \ inner.cells)) : T c.val.1 c.val.2 < outer.card - inner.card := by
  by_contra h
  have hc := congrFun hT (T c.val.1 c.val.2)
  rw [ite_eq_right h, SkewSemistandardYoungTableau.content_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at hc
  exact hc c.property rfl

/-- A skew tableau using each letter below the number of skew cells once, and no other letter,
labels distinct skew cells by distinct letters. -/
private theorem injective_of_content_eq {T : SkewSemistandardYoungTableau inner outer}
    (hT : ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0) :
    Function.Injective fun c : ↥(outer.cells \ inner.cells) => T c.val.1 c.val.2 := by
  intro a b hab
  have ha := congrFun hT (T a.val.1 a.val.2)
  rw [ite_eq_left (apply_lt_of_content_eq hT a), SkewSemistandardYoungTableau.content_apply] at ha
  exact Subtype.ext (Finset.card_le_one.mp ha.le _ (Finset.mem_filter.mpr ⟨a.property, rfl⟩) _
    (Finset.mem_filter.mpr ⟨b.property, hab.symm⟩))

/-- **A semistandard skew tableau of standard content is standard**: a skew tableau using each of
the letters `0, …, |outer| - |inner| - 1` once, and no other letter, labels the skew cells
bijectively by these letters, strictly increasing along rows as well as down columns. -/
noncomputable def ofSemistandard (T : SkewSemistandardYoungTableau inner outer)
    (hT : ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0) :
    SkewStandardYoungTableau inner outer where
  le := T.le
  labeling := Equiv.ofBijective (fun c => ⟨T c.val.1 c.val.2, apply_lt_of_content_eq hT c⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab => injective_of_content_eq hT (Fin.ext_iff.mp hab), by
        rw [Fintype.card_coe, Fintype.card_fin, YoungDiagram.card_cells_sdiff T.le]⟩
  row_strict' a b hi hj := by
    have hle : T a.val.1 a.val.2 ≤ T b.val.1 b.val.2 := by
      rw [hi]
      exact T.row_weak hj (Finset.mem_sdiff.mp b.property).1
    have hne : T a.val.1 a.val.2 ≠ T b.val.1 b.val.2 := fun h =>
      hj.ne (by rw [injective_of_content_eq hT h])
    exact Fin.lt_def.mpr (lt_of_le_of_ne hle hne)
  col_strict' a b hj hi := by
    have h₂ : (b.val.1, a.val.2) ∈ outer := hj ▸ (Finset.mem_sdiff.mp b.property).1
    have h := T.col_strict hi (Finset.mem_sdiff.mp a.property).2 h₂
    exact Fin.lt_def.mpr (h.trans_eq (congrArg (T b.val.1) hj))

/-- The standard tableau of a semistandard skew tableau of standard content keeps its entries. -/
@[simp]
theorem ofSemistandard_apply (T : SkewSemistandardYoungTableau inner outer)
    (hT : ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0)
    (c : ↥(outer.cells \ inner.cells)) : (ofSemistandard T hT c).val = T c.val.1 c.val.2 :=
  (rfl)

/-- Forgetting that the standard tableau of a semistandard skew tableau `T` of standard content is
standard gives `T` back. -/
@[simp]
theorem toSemistandard_ofSemistandard (T : SkewSemistandardYoungTableau inner outer)
    (hT : ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0) :
    (ofSemistandard T hT).toSemistandard = T :=
  SkewSemistandardYoungTableau.ext_of_mem_sdiff fun i j h =>
    (toSemistandard_apply _ ⟨(i, j), h⟩).trans (ofSemistandard_apply _ _ _)

/-- The standard tableau of the semistandard tableau of a standard skew tableau `T` is `T`. -/
@[simp]
theorem ofSemistandard_toSemistandard (T : SkewStandardYoungTableau inner outer) :
    ofSemistandard T.toSemistandard (funext T.content_toSemistandard) = T :=
  ext fun c => Fin.ext (by rw [ofSemistandard_apply, toSemistandard_apply])

end OfSemistandard

variable (inner outer) in
/-- **The standard skew tableaux are the semistandard skew tableaux of standard content**: those
using each of the letters `0, …, |outer| - |inner| - 1` once, and no other letter. -/
noncomputable def toSemistandardEquiv : SkewStandardYoungTableau inner outer ≃
    {T : SkewSemistandardYoungTableau inner outer //
      ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0} where
  toFun T := ⟨T.toSemistandard, funext T.content_toSemistandard⟩
  invFun T := ofSemistandard T.val T.property
  left_inv T := T.ofSemistandard_toSemistandard
  right_inv T := Subtype.ext (toSemistandard_ofSemistandard T.val T.property)

/-- The equivalence with semistandard skew tableaux of standard content forgets standardness. -/
@[simp]
theorem coe_toSemistandardEquiv_apply (T : SkewStandardYoungTableau inner outer) :
    (toSemistandardEquiv inner outer T : SkewSemistandardYoungTableau inner outer) =
      T.toSemistandard :=
  (rfl)

/-- Forgetting that the standard skew tableau with given semistandard tableau is standard gives this
semistandard tableau. -/
@[simp]
theorem toSemistandard_toSemistandardEquiv_symm_apply
    (T : {T : SkewSemistandardYoungTableau inner outer //
      ⇑T.content = fun k => if k < outer.card - inner.card then 1 else 0}) :
    ((toSemistandardEquiv inner outer).symm T).toSemistandard = T := by
  rw [← coe_toSemistandardEquiv_apply, Equiv.apply_symm_apply]

private def transposeCells (inner outer : YoungDiagram) :
    ↥(outer.transpose.cells \ inner.transpose.cells) ≃ ↥(outer.cells \ inner.cells) :=
  (Equiv.prodComm ℕ ℕ).subtypeEquiv fun c => by
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    rfl

@[simp]
private theorem transposeCells_apply (c : ↥(outer.transpose.cells \ inner.transpose.cells)) :
    (transposeCells inner outer c).val = c.val.swap := (rfl)

@[simp]
private theorem transposeCells_symm_apply (c : ↥(outer.cells \ inner.cells)) :
    ((transposeCells inner outer).symm c).val = c.val.swap := (rfl)

/-- Transposition exchanges rows and columns and retains the numeric labels. -/
def transpose (T : SkewStandardYoungTableau inner outer) :
    SkewStandardYoungTableau inner.transpose outer.transpose where
  le := YoungDiagram.transpose_mono T.le
  labeling := (transposeCells inner outer).trans (T.labeling.trans
    (finCongr (by rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose])))
  row_strict' a b hi hj := by
    simpa only [Equiv.trans_apply, Fin.lt_def, finCongr_apply_coe, labeling_apply] using
      T.col_strict (transposeCells inner outer a) (transposeCells inner outer b) hi hj
  col_strict' a b hj hi := by
    simpa only [Equiv.trans_apply, Fin.lt_def, finCongr_apply_coe, labeling_apply] using
      T.row_strict (transposeCells inner outer a) (transposeCells inner outer b) hj hi

/-- Transposition keeps the label of the corresponding cell. -/
@[simp]
theorem transpose_apply_val (T : SkewStandardYoungTableau inner outer)
    (c : ↥(outer.transpose.cells \ inner.transpose.cells)) :
    (T.transpose c).val = (T ⟨c.val.swap, by
      simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_transpose] using c.property⟩).val :=
  (rfl)

/-- The cell of a label in the transpose of a standard skew tableau is the reflection of the cell of
that label. -/
@[simp]
theorem coe_labeling_symm_transpose (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.transpose.card - inner.transpose.card)) :
    (T.transpose.labeling.symm k).val =
      (T.labeling.symm (k.cast (by simp only [YoungDiagram.card_transpose]))).val.swap :=
  (rfl)

private def untranspose (T : SkewStandardYoungTableau inner.transpose outer.transpose) :
    SkewStandardYoungTableau inner outer where
  le := YoungDiagram.transpose_le_iff.mp T.le
  labeling := (transposeCells inner outer).symm.trans (T.labeling.trans
    (finCongr (by rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose])))
  row_strict' a b hi hj := by
    simpa only [Equiv.trans_apply, Fin.lt_def, finCongr_apply_coe, labeling_apply] using
      T.col_strict ((transposeCells inner outer).symm a)
        ((transposeCells inner outer).symm b) hi hj
  col_strict' a b hj hi := by
    simpa only [Equiv.trans_apply, Fin.lt_def, finCongr_apply_coe, labeling_apply] using
      T.row_strict ((transposeCells inner outer).symm a)
        ((transposeCells inner outer).symm b) hj hi

/-- Transposition is an equivalence between standard tableaux of transposed skew shapes. -/
def transposeEquiv (inner outer : YoungDiagram) :
    SkewStandardYoungTableau inner outer ≃
      SkewStandardYoungTableau inner.transpose outer.transpose where
  toFun := transpose
  invFun := untranspose
  left_inv T := by
    apply ext
    intro c
    apply Fin.ext
    simp [transpose, untranspose, ← labeling_apply]
  right_inv T := by
    apply ext
    intro c
    apply Fin.ext
    simp [transpose, untranspose, ← labeling_apply]

/-- The forward transpose equivalence is transposition. -/
@[simp]
theorem transposeEquiv_apply (T : SkewStandardYoungTableau inner outer) :
    transposeEquiv inner outer T = T.transpose :=
  (rfl)

/-- Applying the inverse transpose equivalence to a transposed tableau recovers it. -/
@[simp]
theorem transposeEquiv_symm_transpose (T : SkewStandardYoungTableau inner outer) :
    (transposeEquiv inner outer).symm T.transpose = T :=
  (transposeEquiv inner outer).symm_apply_apply T

/-- Transposing the inverse transpose comparison recovers the original tableau. -/
@[simp]
theorem transpose_transposeEquiv_symm
    (T : SkewStandardYoungTableau inner.transpose outer.transpose) :
    ((transposeEquiv inner outer).symm T).transpose = T :=
  (transposeEquiv inner outer).apply_symm_apply T

/-- The inverse transpose equivalence swaps the coordinates and retains the labels. -/
@[simp]
theorem transposeEquiv_symm_apply_val
    (T : SkewStandardYoungTableau inner.transpose outer.transpose)
    (c : ↥(outer.cells \ inner.cells)) :
    (((transposeEquiv inner outer).symm T) c).val = (T ⟨c.val.swap, by
      simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells,
        YoungDiagram.mem_transpose, Prod.swap_swap] using c.property⟩).val :=
  (rfl)

/-- Standard skew tableaux with empty inner diagram are exactly standard straight tableaux. -/
def botEquiv (outer : YoungDiagram) :
    SkewStandardYoungTableau ⊥ outer ≃ StandardYoungTableau outer where
  toFun T :=
    { toTableau := outer.sdiffBotCellsEquiv.symm.trans
        (T.labeling.trans (finCongr (by simp [YoungDiagram.card])))
      row_strict' h hc := by
        simp only [Equiv.trans_apply, YoungDiagram.sdiffBotCellsEquiv_symm_apply, finCongr_apply,
          Fin.cast_lt_cast]
        exact T.row_strict _ _ rfl h
      col_strict' h hc := by
        simp only [Equiv.trans_apply, YoungDiagram.sdiffBotCellsEquiv_symm_apply, finCongr_apply,
          Fin.cast_lt_cast]
        exact T.col_strict _ _ rfl h }
  invFun T :=
    { le := bot_le
      labeling := outer.sdiffBotCellsEquiv.trans
        (T.toTableau.trans (finCongr (by simp [YoungDiagram.card])))
      row_strict' a b hi hj := by
        obtain ⟨⟨i, j₁⟩, ha⟩ := a
        obtain ⟨⟨i', j₂⟩, hb⟩ := b
        dsimp at hi hj
        subst i'
        simp only [Equiv.trans_apply, YoungDiagram.sdiffBotCellsEquiv_apply, finCongr_apply,
          Fin.cast_lt_cast]
        exact T.row_strict hj (Finset.mem_sdiff.mp hb).1
      col_strict' a b hj hi := by
        obtain ⟨⟨i₁, j⟩, ha⟩ := a
        obtain ⟨⟨i₂, j'⟩, hb⟩ := b
        dsimp at hi hj
        subst j'
        simp only [Equiv.trans_apply, YoungDiagram.sdiffBotCellsEquiv_apply, finCongr_apply,
          Fin.cast_lt_cast]
        exact T.col_strict hi (Finset.mem_sdiff.mp hb).1 }
  left_inv T := by
    ext c
    -- By definition the label of `c` is that of its image under the round trip on cells.
    exact congrArg (fun d => (T d).val) (outer.sdiffBotCellsEquiv.symm_apply_apply c)
  right_inv T := by
    ext c
    -- As above, for the round trip in the other order.
    exact congrArg (fun d => (T d).val) (outer.sdiffBotCellsEquiv.apply_symm_apply c)

/-- The straight-shape comparison preserves each numeric label. -/
@[simp]
theorem botEquiv_apply_val (T : SkewStandardYoungTableau ⊥ outer) (c : ↥outer.cells) :
    (botEquiv outer T c).val = (T ⟨c.val, by simp [c.property]⟩).val :=
  -- By definition `botEquiv` relabels along `sdiffBotCellsEquiv`, and the cast keeps the value.
  congrArg (fun d => (T d).val) (outer.sdiffBotCellsEquiv_symm_apply c)

/-- The inverse straight-shape comparison preserves each numeric label. -/
theorem botEquiv_symm_apply_val (T : StandardYoungTableau outer)
    (c : ↥(outer.cells \ (⊥ : YoungDiagram).cells)) :
    ((botEquiv outer).symm T c).val = (T ⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩).val :=
  -- By definition the inverse of `botEquiv` relabels along `sdiffBotCellsEquiv` in the same way.
  congrArg (fun d => (T d).val) (outer.sdiffBotCellsEquiv_apply c)

/-- The inverse straight-shape comparison preserves the cell of each label. -/
theorem coe_labeling_symm_botEquiv_symm (T : StandardYoungTableau outer)
    (k : Fin (outer.card - (⊥ : YoungDiagram).card)) :
    (((botEquiv outer).symm T).labeling.symm k : ℕ × ℕ) =
      T.toTableau.symm (k.cast (by simp [YoungDiagram.card])) :=
  -- By definition the cell labelled `k` is carried back along `sdiffBotCellsEquiv`.
  congrArg Subtype.val (outer.sdiffBotCellsEquiv_symm_apply _)

/-- The semistandard tableau underlying the inverse straight-shape comparison has the
original numeric labels. -/
@[simp]
theorem toSemistandard_botEquiv_symm_apply (T : StandardYoungTableau outer)
    (c : ↥outer.cells) :
    ((botEquiv outer).symm T).toSemistandard c.val.1 c.val.2 = (T c).val := by
  rw [toSemistandard_apply _ ⟨c.val, by simp [c.property]⟩, botEquiv_symm_apply_val]

/-- The unique tableau on an empty skew shape has no labels. -/
def empty (μ : YoungDiagram) : SkewStandardYoungTableau μ μ where
  le := le_rfl
  labeling :=
    haveI : IsEmpty ↥(μ.cells \ μ.cells) := ⟨fun c => by simpa using c.property⟩
    (Equiv.equivOfIsEmpty _ (Fin 0)).trans (finCongr (Nat.sub_self μ.card).symm)
  row_strict' a := False.elim (by simpa using a.property)
  col_strict' a := False.elim (by simpa using a.property)

/-- An empty skew shape has only one standard tableau. -/
instance (μ : YoungDiagram) : Unique (SkewStandardYoungTableau μ μ) where
  default := empty μ
  uniq T := by
    apply ext
    intro c
    exact False.elim (by simpa using c.property)

end SkewStandardYoungTableau

/-- **The Kostka number of standard content counts the standard tableaux**: the semistandard
tableaux of shape `μ` using each of the letters `0, …, |μ| - 1` once, and no other letter, are the
standard tableaux of shape `μ`. -/
theorem diagramKostkaNumber_eq_standardCount (μ : YoungDiagram) :
    diagramKostkaNumber μ (fun k => if k < μ.card then 1 else 0) = standardCount μ := by
  have hcard : μ.card - (⊥ : YoungDiagram).card = μ.card := by
    simp [YoungDiagram.card, YoungDiagram.cells_bot]
  rw [diagramKostkaNumber_def, standardCount_def, ← Nat.card_eq_fintype_card]
  -- Straight semistandard tableaux are skew ones of shape `μ / ⊥`, with the same content.
  have e : {T : SkewSemistandardYoungTableau ⊥ μ //
        ⇑T.content = fun k => if k < μ.card - (⊥ : YoungDiagram).card then 1 else 0} ≃
      {T : SemistandardYoungTableau μ //
        ⇑(SemistandardYoungTableau.content T) = fun k => if k < μ.card then 1 else 0} :=
    (SkewSemistandardYoungTableau.botEquiv μ).subtypeEquiv fun T => by
      rw [SkewSemistandardYoungTableau.content_botEquiv, hcard]
  exact Nat.card_congr <|
    (e.symm.trans (SkewStandardYoungTableau.toSemistandardEquiv ⊥ μ).symm).trans
      (SkewStandardYoungTableau.botEquiv μ)

/-- **The Kostka number at the partition `(1ⁿ)` counts the standard tableaux**: `K_{μ (1ⁿ)}` is the
number of standard Young tableaux of the shape of `μ`. -/
@[simp]
theorem kostkaNumber_ones {n : ℕ} (μ : n.Partition) :
    kostkaNumber μ (Nat.Partition.ones n) = standardCount (YoungDiagram.ofPartition μ) := by
  have h : (YoungDiagram.ofPartition (Nat.Partition.ones n)).rowLen =
      fun k => if k < (YoungDiagram.ofPartition μ).card then 1 else 0 := by
    ext k
    rw [YoungDiagram.rowLen_ofPartition_ones, YoungDiagram.card_ofPartition]
  rw [kostkaNumber_def, h, diagramKostkaNumber_eq_standardCount]

end TauCeti
