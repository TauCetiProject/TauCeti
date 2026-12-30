/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.PowersetCard
public import TauCeti.Combinatorics.Young.SemistandardTableau
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Data.Finset.Sort

/-!
# Column-strict fillings of a Young diagram

A *column-strict filling* of a Young diagram `μ` by the letters `0, …, N - 1`
(`TauCeti.ColumnStrictFilling N μ`) is a filling whose entries increase strictly down each column.
It is recorded by its columns: the set `S j` of the `μ.colLen j` letters of each column `j`, listed
in increasing order down the column. No condition links different columns. These fillings index the
basis tensors of the tensor product over the columns `j` of the exterior powers
`⋀^{μ.colLen j} R^N`.

## Main definitions

* `TauCeti.ColumnStrictFilling N μ`: the column-strict fillings of `μ` in `N` letters.
* `TauCeti.ColumnStrictFilling.filling`: the filling itself, cell by cell.
* `TauCeti.ColumnStrictFilling.ofFilling`: the column-strict filling with given cell values.
* `TauCeti.ColumnStrictFilling.ofBoundedSSYT`: the column-strict filling of a semistandard
  tableau.
* `TauCeti.ColumnStrictFilling.leadingWedge`: prepending the leading letters `0, …, q - 1`
  (truncated to `0, …, μ.colLen j - 1` in columns of height `< q`) to a column-strict filling of
  `μ.dropRows q`.
* `TauCeti.ColumnStrictFilling.complEquiv`: the equivalence taking complementary row sets
  along a matching of columns with complementary heights.
* `TauCeti.ColumnStrictFilling.sign`: the product of the column shuffle signs.

## Main results

* `TauCeti.ColumnStrictFilling.filling_col_strict` and
  `TauCeti.ColumnStrictFilling.le_val_filling`: the entries increase strictly down each column,
  so the entry in row `i` is at least `i`.
* `TauCeti.ColumnStrictFilling.filling_ofFilling` and
  `TauCeti.ColumnStrictFilling.ofFilling_filling`: `ofFilling` has the given cell values, and
  rebuilds a column-strict filling from its cells.
* `TauCeti.ColumnStrictFilling.colLen_le`: every column has at most as many cells as there are
  available letters.
* `TauCeti.ColumnStrictFilling.ext`: column-strict fillings with the same cell values are equal.
* `TauCeti.ColumnStrictFilling.leadingWedge_injective` and
  `TauCeti.ColumnStrictFilling.mem_range_leadingWedge_iff`: injectivity and image characterization
  of `leadingWedge`.
* `TauCeti.ColumnStrictFilling.prod_le_prod_pow_rowLen`: for a non-negative antitone tuple `ρ`,
  the product of `ρ` over all entries of a column-strict filling `S` is at most
  `∏ i : Fin N, ρ i ^ μ.rowLen i`.

The leading-row lift `leadingWedge` and its properties are adapted from `New.leadingWedge` in
`src/Lib/GLn/SchurModule/LeadingRows.lean` of `grh-lean` (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC, revision `72fead1`).
-/

public section

open Set.powersetCard

namespace TauCeti

/-- A **column-strict filling** of the Young diagram `μ` by the letters `0, …, N - 1`, recorded by
its columns: the set `S j` of the `μ.colLen j` letters of each column `j` of `μ`. Listed in
increasing order down each column, they give a filling whose columns increase strictly
(`TauCeti.ColumnStrictFilling.filling`). -/
abbrev ColumnStrictFilling (N : ℕ) (μ : YoungDiagram) : Type :=
  ∀ j : Fin (μ.rowLen 0), Set.powersetCard (Fin N) (μ.colLen j)

namespace ColumnStrictFilling

variable {N : ℕ} {μ : YoungDiagram}

/-- Complement the row set in each column, reordering columns according to `e`. The heights
of corresponding columns must add to the number of available rows. -/
noncomputable def complEquiv {ν : YoungDiagram} (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0))
    (h : ∀ j, ν.colLen (e j) + μ.colLen j = N) :
    ColumnStrictFilling N μ ≃ ColumnStrictFilling N ν :=
  e.piCongr fun j ↦ Set.powersetCard.compl (by simpa using h j)

/-- At the corresponding column, the new row set is the complement of the original set. -/
@[simp] theorem complEquiv_apply_apply {ν : YoungDiagram} (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0))
    (h : ∀ j, ν.colLen (e j) + μ.colLen j = N) (S : ColumnStrictFilling N μ)
    (j : Fin (μ.rowLen 0)) :
    complEquiv e h S (e j) = Set.powersetCard.compl (by simpa using h j) (S j) :=
  Equiv.piCongr_apply_apply e _ S j

/-- A row is in a target column exactly when it is absent from the source column. -/
@[simp] theorem mem_complEquiv_apply_iff {ν : YoungDiagram}
    (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0)) (h : ∀ j, ν.colLen (e j) + μ.colLen j = N)
    (S : ColumnStrictFilling N μ) (j' : Fin (ν.rowLen 0)) (x : Fin N) :
    x ∈ complEquiv e h S j' ↔ x ∉ S (e.symm j') := by
  obtain ⟨j, rfl⟩ := e.surjective j'
  simpa only [complEquiv_apply_apply, Set.powersetCard.mem_compl] using
    Iff.of_eq (congrArg (fun k ↦ x ∉ S k) (e.symm_apply_apply j).symm)

/-- Inverting the column complement equivalence complements along the inverse matching. -/
@[simp] theorem complEquiv_symm {ν : YoungDiagram} (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0))
    (h : ∀ j, ν.colLen (e j) + μ.colLen j = N) :
    (complEquiv e h).symm = complEquiv e.symm (fun j' ↦ by
      simpa [Nat.add_comm] using h (e.symm j')) := by
  refine Equiv.ext fun T ↦ funext fun j ↦ SetLike.ext fun x ↦ ?_
  rw [mem_complEquiv_apply_iff, complEquiv]
  simp only [Equiv.piCongr_symm_apply, Set.powersetCard.compl_symm, Set.powersetCard.mem_compl,
    Equiv.symm_symm]

/-- The product of the shuffle signs of the columns, each listing the chosen rows before
its complement. -/
noncomputable def sign (S : ColumnStrictFilling N μ) : ℤˣ :=
  ∏ j, Set.powersetCard.sign (S j)

/-- The shuffle sign of a filling is the product of its individual column signs. -/
theorem sign_eq_prod (S : ColumnStrictFilling N μ) :
    S.sign = ∏ j, Set.powersetCard.sign (S j) := (rfl)

/-- The filling of `μ` by letters of a column-strict filling: the cell `(i, j)` holds the `i`-th
smallest letter of the column set `S j`. -/
def filling (S : ColumnStrictFilling N μ) (i j : ℕ) (h : (i, j) ∈ μ) : Fin N :=
  ofFinEmbEquiv.symm
    (S ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))⟩)
    ⟨i, YoungDiagram.mem_iff_lt_colLen.mp h⟩

@[simp]
theorem filling_apply (S : ColumnStrictFilling N μ) (j : Fin (μ.rowLen 0))
    (a : Fin (μ.colLen j)) (h : ((a : ℕ), (j : ℕ)) ∈ μ) :
    S.filling a j h = ofFinEmbEquiv.symm (S j) a :=
  (rfl)

/-- **Column-strict fillings are determined by their cell values.** -/
theorem ext {S T : ColumnStrictFilling N μ}
    (h : ∀ i j (hij : (i, j) ∈ μ), S.filling i j hij = T.filling i j hij) : S = T := by
  funext j
  refine ofFinEmbEquiv.symm.injective (DFunLike.ext _ _ fun a ↦ ?_)
  have hj := h a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt)
  rwa [filling_apply, filling_apply] at hj

/-- **The entries of a column-strict filling increase strictly down each column.** -/
theorem filling_col_strict (S : ColumnStrictFilling N μ) {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ)
    (h₂ : (i₂, j) ∈ μ) (hlt : i₁ < i₂) : S.filling i₁ j h₁ < S.filling i₂ j h₂ := by
  rw [filling, filling]
  exact (ofFinEmbEquiv.symm _).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hlt)

/-- Each column in a column-strict filling has at most as many cells as available letters. -/
theorem colLen_le (S : ColumnStrictFilling N μ) (j : ℕ) : μ.colLen j ≤ N := by
  by_cases hj : j < μ.rowLen 0
  · have hcard : (S ⟨j, hj⟩ : Finset (Fin N)).card = μ.colLen j := (S ⟨j, hj⟩).property
    rw [← hcard]
    exact card_finset_fin_le (S ⟨j, hj⟩ : Finset (Fin N))
  · rw [YoungDiagram.colLen_eq_zero_iff.mpr (Nat.le_of_not_gt hj)]
    exact Nat.zero_le _

/-- The cell values `f`, read down a column `j`, increase strictly when they do in every column. -/
private theorem strictMono_column (f : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (hf : ∀ {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ), i₁ < i₂ →
      f i₁ j h₁ < f i₂ j h₂) (j : Fin (μ.rowLen 0)) :
    StrictMono fun a : Fin (μ.colLen j) ↦ f a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt) :=
  fun _ _ hab ↦ hf _ _ hab

/-- The column-strict filling with the cell values `f`, whose columns increase strictly. -/
def ofFilling (f : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (hf : ∀ {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ), i₁ < i₂ →
      f i₁ j h₁ < f i₂ j h₂) :
    ColumnStrictFilling N μ := fun j ↦
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun a : Fin (μ.colLen j) ↦ f a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
    (strictMono_column f hf j))

/-- The column-strict filling with the cell values `f` has the cell values `f`. -/
@[simp]
theorem filling_ofFilling (f : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (hf : ∀ {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ), i₁ < i₂ →
      f i₁ j h₁ < f i₂ j h₂) (i j : ℕ) (h : (i, j) ∈ μ) :
    (ofFilling f hf).filling i j h = f i j h := by
  rw [filling, ofFilling, Equiv.symm_apply_apply, OrderEmbedding.coe_ofStrictMono]

/-- A column-strict filling is the column-strict filling with its own cell values. -/
@[simp]
theorem ofFilling_filling (S : ColumnStrictFilling N μ) :
    ofFilling S.filling S.filling_col_strict = S :=
  ext (filling_ofFilling _ _)

/-- The column-strict filling of a semistandard tableau, whose columns increase strictly. -/
def ofBoundedSSYT (U : BoundedSSYT N μ) : ColumnStrictFilling N μ :=
  ofFilling (fun i j h ↦ ⟨U.val i j, U.entry_lt h⟩)
    fun _ h₂ hlt ↦ Fin.mk_lt_mk.mpr (U.val.col_strict hlt h₂)

/-- The column-strict filling of a semistandard tableau has the entries of the tableau.

This is not a `simp` lemma: the `simp` normal form of `(ofBoundedSSYT U).filling` is
`TauCeti.DualWeylModule.ssytFilling U`, given by `TauCeti.DualWeylModule.filling_ofBoundedSSYT`. -/
theorem filling_ofBoundedSSYT_apply (U : BoundedSSYT N μ) (i j : ℕ) (h : (i, j) ∈ μ) :
    (ofBoundedSSYT U).filling i j h = ⟨U.val i j, U.entry_lt h⟩ := by
  -- `filling_ofFilling` leaves the column strictness of the tableau entries as a side goal.
  rw [ofBoundedSSYT, filling_ofFilling]
  exact fun _ h₂ hlt ↦ Fin.mk_lt_mk.mpr (U.val.col_strict hlt h₂)

/-- Because the entries of a column-strict filling increase strictly down each column, the entry
at cell `(i, j)` is at least `i`. -/
theorem le_val_filling (S : ColumnStrictFilling N μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    i ≤ (S.filling i j h).val := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : (k, j) ∈ μ := μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ k, le_rfl⟩) h
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt (ih hk) (S.filling_col_strict hk h (Nat.lt_succ_self k)))

private def leadingWedgeFn {q M : ℕ} (T₀ : ColumnStrictFilling M (μ.dropRows q))
    (i j : ℕ) (hij : (i, j) ∈ μ) : Fin (q + M) :=
  if hi : i < q then Fin.castAdd M ⟨i, hi⟩
  else Fin.natAdd q (T₀.filling (i - q) j (YoungDiagram.mem_dropRows_sub hij (Nat.le_of_not_lt hi)))

private theorem leadingWedge_strict {q M : ℕ} (T₀ : ColumnStrictFilling M (μ.dropRows q))
    {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ) (hlt : i₁ < i₂) :
    leadingWedgeFn T₀ i₁ j h₁ < leadingWedgeFn T₀ i₂ j h₂ := by
  unfold leadingWedgeFn
  by_cases hi₁ : i₁ < q <;> by_cases hi₂ : i₂ < q
  · simp [hi₁, hi₂, Fin.lt_def, hlt]
  · simp only [hi₁, ↓reduceDIte, hi₂, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  · omega
  · simp only [hi₁, ↓reduceDIte, hi₂, Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
    exact T₀.filling_col_strict _ _ (by omega)

/-- Prepending the leading letters `0, …, q - 1` (truncated to `0, …, μ.colLen j - 1` in columns
of height `< q`) to a column-strict filling `T₀` of `μ.dropRows q` in `M` letters, and shifting
the entries of `T₀` by `q`, gives a column-strict filling of `μ` in `q + M` letters. -/
def leadingWedge {M : ℕ} (q : ℕ) (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    ColumnStrictFilling (q + M) μ :=
  ofFilling (leadingWedgeFn T₀) (leadingWedge_strict T₀)

theorem filling_leadingWedge {q M : ℕ} (T₀ : ColumnStrictFilling M (μ.dropRows q)) {i j : ℕ}
    (hij : (i, j) ∈ μ) :
    (leadingWedge q T₀).filling i j hij =
      if hi : i < q then Fin.castAdd M ⟨i, hi⟩
      else Fin.natAdd q
        (T₀.filling (i - q) j (YoungDiagram.mem_dropRows_sub hij (Nat.le_of_not_lt hi))) :=
  filling_ofFilling (leadingWedgeFn T₀) (leadingWedge_strict T₀) i j hij

@[simp]
theorem filling_leadingWedge_of_lt {q M : ℕ} (T₀ : ColumnStrictFilling M (μ.dropRows q)) {i j : ℕ}
    (hij : (i, j) ∈ μ) (hi : i < q) :
    (leadingWedge q T₀).filling i j hij = Fin.castAdd M ⟨i, hi⟩ := by
  rw [filling_leadingWedge]
  simp [hi]

@[simp]
theorem filling_leadingWedge_add {q M : ℕ} (T₀ : ColumnStrictFilling M (μ.dropRows q)) {i j : ℕ}
    (hij : (i, j) ∈ μ.dropRows q) :
    (leadingWedge q T₀).filling (q + i) j (YoungDiagram.mem_dropRows.mp hij) =
      Fin.natAdd q (T₀.filling i j hij) := by
  have hnot : ¬ q + i < q := by omega
  rw [filling_leadingWedge]
  simp [hnot]

/-- `leadingWedge q` is injective on column-strict fillings. -/
theorem leadingWedge_injective {q M : ℕ} :
    Function.Injective (leadingWedge (M := M) (μ := μ) q) := by
  intro T₁ T₂ h
  refine ext fun i j hij ↦ ?_
  have hcell := congrArg (fun S : ColumnStrictFilling (q + M) μ ↦
    S.filling (q + i) j (YoungDiagram.mem_dropRows.mp hij)) h
  rw [filling_leadingWedge_add T₁ hij, filling_leadingWedge_add T₂ hij] at hcell
  exact Fin.natAdd_injective _ _ hcell

private def dropLeadingFn {q M : ℕ} (S : ColumnStrictFilling (q + M) μ)
    (i j : ℕ) (hij : (i, j) ∈ μ.dropRows q) : Fin M :=
  ⟨(S.filling (q + i) j (YoungDiagram.mem_dropRows.mp hij)).val - q, by
    have := (S.filling (q + i) j (YoungDiagram.mem_dropRows.mp hij)).isLt
    have := S.le_val_filling (YoungDiagram.mem_dropRows.mp hij); omega⟩

private theorem dropLeading_strict {q M : ℕ} (S : ColumnStrictFilling (q + M) μ)
    {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ.dropRows q) (h₂ : (i₂, j) ∈ μ.dropRows q) (hlt : i₁ < i₂) :
    dropLeadingFn S i₁ j h₁ < dropLeadingFn S i₂ j h₂ := by
  have := S.le_val_filling (YoungDiagram.mem_dropRows.mp h₁)
  have := S.le_val_filling (YoungDiagram.mem_dropRows.mp h₂)
  have hs : (S.filling (q + i₁) j (YoungDiagram.mem_dropRows.mp h₁)).val <
      (S.filling (q + i₂) j (YoungDiagram.mem_dropRows.mp h₂)).val :=
    S.filling_col_strict _ _ (by omega)
  exact Fin.mk_lt_mk.mpr (by omega)

/-- Removing the first `q` rows from a column-strict filling `S` of `μ` in `q + M` letters and
shifting its remaining entries down by `q` yields a column-strict filling of `μ.dropRows q` in
`M` letters. -/
private def dropLeading {M : ℕ} (q : ℕ) (S : ColumnStrictFilling (q + M) μ) :
    ColumnStrictFilling M (μ.dropRows q) :=
  ofFilling (dropLeadingFn S) (dropLeading_strict S)

private theorem filling_dropLeading {q M : ℕ} (S : ColumnStrictFilling (q + M) μ) {i j : ℕ}
    (hij : (i, j) ∈ μ.dropRows q) :
    (dropLeading q S).filling i j hij = dropLeadingFn S i j hij :=
  filling_ofFilling (dropLeadingFn S) (dropLeading_strict S) i j hij

private theorem leadingWedge_dropLeading {q M : ℕ} {S : ColumnStrictFilling (q + M) μ}
    (hall : ∀ (i j : ℕ) (hij : (i, j) ∈ μ), i < q → (S.filling i j hij).val = i) :
    leadingWedge q (dropLeading q S) = S := by
  refine ext fun i j hij ↦ ?_
  by_cases hi : i < q
  · rw [filling_leadingWedge_of_lt _ _ hi]
    exact Fin.ext (hall i j hij hi).symm
  · have hsub : (i - q, j) ∈ μ.dropRows q := YoungDiagram.mem_dropRows_sub hij (Nat.le_of_not_lt hi)
    have heq : q + (i - q) = i := Nat.add_sub_of_le (Nat.le_of_not_lt hi)
    have h1 := filling_leadingWedge_add (dropLeading q S) hsub
    simp only [heq] at h1
    rw [h1, filling_dropLeading]
    have := S.le_val_filling hij
    exact Fin.ext (by simp only [Fin.val_natAdd, dropLeadingFn, heq]; omega)

/-- A column-strict filling `S` of `μ` in `q + M` letters lies in the range of `leadingWedge q`
if and only if every cell in the first `q` rows holds its own row index. -/
theorem mem_range_leadingWedge_iff {q M : ℕ} {S : ColumnStrictFilling (q + M) μ} :
    S ∈ Set.range (leadingWedge (M := M) (μ := μ) q) ↔
      ∀ (i j : ℕ) (hij : (i, j) ∈ μ), i < q → (S.filling i j hij).val = i := by
  refine ⟨?_, fun hall ↦ ⟨dropLeading q S, leadingWedge_dropLeading hall⟩⟩
  rintro ⟨T₀, rfl⟩ i j hij hi
  simp [filling_leadingWedge_of_lt T₀ hij hi]

/-- For a non-negative antitone tuple `ρ : Fin N → R` and any column-strict filling `S` of `μ`,
the product of `ρ` over all entries of `S` is at most `∏ i : Fin N, ρ i ^ μ.rowLen i`. -/
theorem prod_le_prod_pow_rowLen {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {ρ : Fin N → R} (hρ_nn : ∀ i, 0 ≤ ρ i) (hρ_anti : Antitone ρ) (S : ColumnStrictFilling N μ) :
    ∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin N)), ρ i ≤
      ∏ i : Fin N, ρ i ^ μ.rowLen i := by
  have hcol (j : Fin (μ.rowLen 0)) :
      ∏ i ∈ (S j : Finset (Fin N)), ρ i ≤
        ∏ i : Fin N, if (i : ℕ) < μ.colLen j then ρ i else 1 := by
    have hcard : (S j : Finset (Fin N)).card = μ.colLen j := (S j).property
    have hle : μ.colLen j ≤ N := S.colLen_le j
    let e := (S j : Finset (Fin N)).orderEmbOfFin hcard
    calc ∏ i ∈ (S j : Finset (Fin N)), ρ i
        = ∏ k : Fin (μ.colLen j), ρ (e k) := by
          conv_lhs => rw [← Finset.map_orderEmbOfFin_univ (S j : Finset (Fin N)) hcard]
          simp only [Finset.prod_map, RelEmbedding.coe_toEmbedding, e]
      _ ≤ ∏ k : Fin (μ.colLen j), ρ (Fin.castLE hle k) :=
          Finset.prod_le_prod₀ (fun k _ ↦ hρ_nn _) fun k _ ↦
            hρ_anti (Fin.le_def.mpr ((S j : Finset (Fin N)).val_le_val_orderEmbOfFin hcard k))
      _ = ∏ i : Fin N, if (i : ℕ) < μ.colLen j then ρ i else 1 :=
          (Fin.prod_ite_lt_eq_prod_castLE hle ρ).symm
  calc ∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin N)), ρ i
      ≤ ∏ j : Fin (μ.rowLen 0), ∏ i : Fin N, if (i : ℕ) < μ.colLen j then ρ i else 1 :=
        Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hρ_nn i) fun j _ ↦ hcol j
    _ = ∏ i : Fin N, ∏ j : Fin (μ.rowLen 0), if (i : ℕ) < μ.colLen j then ρ i else 1 :=
        Finset.prod_comm
    _ = ∏ i : Fin N, ρ i ^ μ.rowLen i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_univ_eq_prod_range (fun j ↦ if (i : ℕ) < μ.colLen j then ρ i else 1),
          ← Finset.prod_filter, μ.filter_range_lt_colLen le_rfl i,
          Finset.prod_const, Finset.card_range]

end ColumnStrictFilling

end TauCeti
