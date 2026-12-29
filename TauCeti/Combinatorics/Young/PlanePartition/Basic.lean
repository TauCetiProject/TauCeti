/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.Durfee
import TauCeti.Data.Finsupp.Weight

/-!
# Plane partitions

A plane partition is an array `π (i, j)` of natural numbers, indexed by the cells `(i, j)` of
`ℕ × ℕ` (row `i`, column `j`, both numbered from zero), with finitely many nonzero entries,
weakly decreasing along every row and down every column. This file defines plane partitions with
no bound on their numbers of rows and columns or on their entries, their basic statistics and
their transposition. The plane partitions in a fixed box correspond to the
antitone maps `TauCeti.BoxPlanePartition`.

There are finitely many plane partitions of each size, so they can be counted by the
coefficients of a formal power series.

## Main definitions

* `TauCeti.PlanePartition`: the plane partitions, with their coercion to functions `ℕ × ℕ → ℕ`.
* `TauCeti.PlanePartition.size`, `TauCeti.PlanePartition.trace`: the sum of all entries and the
  sum of the diagonal entries.
* `TauCeti.PlanePartition.shape`: the Young diagram of the cells with a nonzero entry.
* `TauCeti.PlanePartition.numRows`, `TauCeti.PlanePartition.numCols`,
  `TauCeti.PlanePartition.maxPart`: the numbers of nonzero rows and columns and the largest entry.
* `TauCeti.PlanePartition.transpose`, `TauCeti.PlanePartition.IsSymmetric`: the exchange of rows
  and columns, and the plane partitions it fixes.
* `TauCeti.PlanePartition.ofYoungDiagram`: the plane partition with entry one on the cells of a
  Young diagram.
* `TauCeti.PlanePartition.shapeEquiv`: the plane partitions with entries at most one are the
  Young diagrams, through their shape.

## Main results

* `TauCeti.PlanePartition.numRows_le_iff`, `TauCeti.PlanePartition.numCols_le_iff`: a plane
  partition has at most `r` rows (columns) if and only if it vanishes from row (column) `r` on.
* `TauCeti.PlanePartition.trace_eq_sum_range`: the trace as a sum over an initial segment of the
  diagonal.
* `TauCeti.PlanePartition.finite_size_eq`: there are finitely many plane partitions of each size.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.20.
* G. E. Andrews, *The Theory of Partitions*, Section 11.2.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The definitions of plane partitions and
  of their size, trace, shape, numbers of rows and columns and largest part follow
  `PlanePartition` and the declarations `size`, `trace`, `shape`, `numRows`, `numCols` and
  `maxPart` of its namespace, in `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/PlanePartition/Basic.lean`. Its `IsSymmetric`, in the first of these
  files, is the entrywise form `TauCeti.PlanePartition.isSymmetric_iff` of the definition here.
  The bounds of the trace, of the numbers of rows and columns and of the number of cells of the
  shape by the size correspond to its `trace_le_size`, `numRows_le_size`, `numCols_le_size` and
  `card_le_size_of_subset_support`, in
  `EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean`.
-/

public section

open Finset

namespace TauCeti

/-- A **plane partition**: a finitely supported array of natural numbers indexed by the cells
`(i, j)` of `ℕ × ℕ`, weakly decreasing along rows and down columns, that is, antitone for the
componentwise order. -/
structure PlanePartition where
  /-- The entry at `(i, j)`, in row `i` and column `j`. -/
  entries : ℕ × ℕ →₀ ℕ
  /-- The entries weakly decrease along rows and down columns. -/
  antitone_entries : Antitone entries

namespace PlanePartition

variable {π ρ : PlanePartition} {r : ℕ}

instance : FunLike PlanePartition (ℕ × ℕ) ℕ where
  coe π := π.entries
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem coe_entries (π : PlanePartition) : ⇑π.entries = π := rfl

@[simp]
theorem coe_mk (f : ℕ × ℕ →₀ ℕ) (hf : Antitone f) : ⇑(mk f hf) = f := rfl

/-- Two plane partitions with the same entries are equal. -/
@[ext]
theorem ext (h : ∀ i j, π (i, j) = ρ (i, j)) : π = ρ :=
  DFunLike.ext _ _ fun c => h c.1 c.2

/-- The entries weakly decrease along rows and down columns. -/
theorem antitone (π : PlanePartition) : Antitone π := π.antitone_entries

/-- The empty plane partition, with every entry zero. -/
instance : Zero PlanePartition := ⟨⟨0, fun _ _ _ => le_rfl⟩⟩

@[simp]
theorem zero_apply (c : ℕ × ℕ) : (0 : PlanePartition) c = 0 := rfl

/-! ### The shape -/

/-- The shape of a plane partition: the Young diagram of the cells with a nonzero entry. -/
def shape (π : PlanePartition) : YoungDiagram where
  cells := π.entries.support
  isLowerSet a b hba ha := by
    simp only [mem_coe, Finsupp.mem_support_iff, coe_entries] at ha ⊢
    exact ((Nat.pos_of_ne_zero ha).trans_le (π.antitone hba)).ne'

@[simp]
theorem mem_shape {c : ℕ × ℕ} : c ∈ π.shape ↔ π c ≠ 0 := Finsupp.mem_support_iff

@[simp]
theorem shape_eq_bot : π.shape = ⊥ ↔ π = 0 := by
  simp [SetLike.ext_iff, PlanePartition.ext_iff]

@[simp]
theorem shape_zero : (0 : PlanePartition).shape = ⊥ := shape_eq_bot.2 rfl

/-- The number of nonzero rows of a plane partition. -/
def numRows (π : PlanePartition) : ℕ := π.shape.colLen 0

/-- The number of nonzero columns of a plane partition. -/
def numCols (π : PlanePartition) : ℕ := π.shape.rowLen 0

/-- The number of rows is the length of the first column of the shape. -/
@[simp]
theorem colLen_zero_shape (π : PlanePartition) : π.shape.colLen 0 = π.numRows := (rfl)

/-- The number of columns is the length of the first row of the shape. -/
@[simp]
theorem rowLen_zero_shape (π : PlanePartition) : π.shape.rowLen 0 = π.numCols := (rfl)

/-- Row `r` is one of the `π.numRows` nonzero rows if and only if its first entry is nonzero. -/
theorem lt_numRows_iff : r < π.numRows ↔ π (r, 0) ≠ 0 := by
  rw [← colLen_zero_shape, ← YoungDiagram.mem_iff_lt_colLen, mem_shape]

/-- Column `r` is one of the `π.numCols` nonzero columns if and only if its first entry is
nonzero. -/
theorem lt_numCols_iff : r < π.numCols ↔ π (0, r) ≠ 0 := by
  rw [← rowLen_zero_shape, ← YoungDiagram.mem_iff_lt_rowLen, mem_shape]

/-- A plane partition has at most `r` rows if and only if it vanishes from row `r` on. -/
theorem numRows_le_iff : π.numRows ≤ r ↔ ∀ i j, r ≤ i → π (i, j) = 0 := by
  rw [← not_lt, lt_numRows_iff, not_not]
  exact ⟨fun h i j hi => Nat.eq_zero_of_le_zero (h ▸ π.antitone ⟨hi, j.zero_le⟩),
    fun h => h r 0 le_rfl⟩

/-- A plane partition has at most `r` columns if and only if it vanishes from column `r` on. -/
theorem numCols_le_iff : π.numCols ≤ r ↔ ∀ i j, r ≤ j → π (i, j) = 0 := by
  rw [← not_lt, lt_numCols_iff, not_not]
  exact ⟨fun h i j hj => Nat.eq_zero_of_le_zero (h ▸ π.antitone ⟨i.zero_le, hj⟩),
    fun h => h 0 r le_rfl⟩

/-! ### The largest part -/

/-- The largest part of a plane partition, its entry at `(0, 0)`. It is zero for the empty plane
partition. -/
def maxPart (π : PlanePartition) : ℕ := π (0, 0)

@[simp]
theorem apply_zero_zero (π : PlanePartition) : π (0, 0) = π.maxPart := (rfl)

@[simp]
theorem maxPart_mk (f : ℕ × ℕ →₀ ℕ) (hf : Antitone f) : (mk f hf).maxPart = f (0, 0) := (rfl)

/-- Every entry is at most the largest part. -/
theorem apply_le_maxPart (π : PlanePartition) (c : ℕ × ℕ) : π c ≤ π.maxPart :=
  π.antitone ⟨c.1.zero_le, c.2.zero_le⟩

/-- The largest part is at most `m` if and only if every entry is. -/
theorem maxPart_le_iff {m : ℕ} : π.maxPart ≤ m ↔ ∀ i j, π (i, j) ≤ m :=
  ⟨fun h i j => (π.apply_le_maxPart (i, j)).trans h, fun h => h 0 0⟩

@[simp]
theorem maxPart_eq_zero : π.maxPart = 0 ↔ π = 0 :=
  ⟨fun h => ext fun i j => Nat.eq_zero_of_le_zero (h ▸ π.apply_le_maxPart (i, j)),
    fun h => by rw [h, ← apply_zero_zero, zero_apply]⟩

@[simp]
theorem maxPart_zero : (0 : PlanePartition).maxPart = 0 := maxPart_eq_zero.2 rfl

@[simp]
theorem numRows_eq_zero : π.numRows = 0 ↔ π = 0 := by
  rw [← Nat.le_zero, ← not_lt, lt_numRows_iff, not_not, apply_zero_zero, maxPart_eq_zero]

@[simp]
theorem numCols_eq_zero : π.numCols = 0 ↔ π = 0 := by
  rw [← Nat.le_zero, ← not_lt, lt_numCols_iff, not_not, apply_zero_zero, maxPart_eq_zero]

@[simp]
theorem numRows_zero : (0 : PlanePartition).numRows = 0 := numRows_eq_zero.2 rfl

@[simp]
theorem numCols_zero : (0 : PlanePartition).numCols = 0 := numCols_eq_zero.2 rfl

/-! ### The size and the trace -/

/-- The size `|π|` of a plane partition, the sum of its entries. -/
noncomputable def size (π : PlanePartition) : ℕ := π.entries.degree

/-- The size is the degree of the finitely supported function of entries. -/
theorem size_def (π : PlanePartition) : π.size = π.entries.degree := (rfl)

/-- The size is the sum of the entries over the cells of the shape. -/
theorem size_eq_sum_shape (π : PlanePartition) : π.size = ∑ c ∈ π.shape.cells, π c :=
  Finsupp.degree_apply π.entries

/-- The size is the sum of the entries over any finite set of cells outside which they vanish. -/
theorem size_eq_sum {s : Finset (ℕ × ℕ)} (h : ∀ c ∉ s, π c = 0) : π.size = ∑ c ∈ s, π c :=
  π.entries.sum_of_support_subset (mod_cast Finsupp.support_subset_iff.2 h) (fun _ n => n)
    fun _ _ => rfl

theorem apply_le_size (π : PlanePartition) (c : ℕ × ℕ) : π c ≤ π.size :=
  Finsupp.le_degree c π.entries

theorem maxPart_le_size (π : PlanePartition) : π.maxPart ≤ π.size := π.apply_le_size (0, 0)

/-- The shape of a plane partition has at most as many cells as the size. -/
theorem card_shape_le_size (π : PlanePartition) : π.shape.card ≤ π.size :=
  π.entries.card_support_le_degree

/-- For entries at most one the size is the number of cells of the shape. -/
theorem size_eq_card_shape (h : π.maxPart ≤ 1) : π.size = π.shape.card := by
  refine le_antisymm ?_ π.card_shape_le_size
  simpa [size_eq_sum_shape] using sum_le_card_nsmul π.shape.cells π 1 fun c _ =>
    (π.apply_le_maxPart c).trans h

theorem numRows_le_size (π : PlanePartition) : π.numRows ≤ π.size :=
  (π.shape.colLen_le_card 0).trans π.card_shape_le_size

theorem numCols_le_size (π : PlanePartition) : π.numCols ≤ π.size :=
  (π.shape.rowLen_le_card 0).trans π.card_shape_le_size

/-- Only the empty plane partition has size zero. -/
@[simp]
theorem size_eq_zero : π.size = 0 ↔ π = 0 :=
  (Finsupp.degree_eq_zero_iff π.entries).trans <| by simp [DFunLike.ext_iff]

@[simp]
theorem size_zero : (0 : PlanePartition).size = 0 := size_eq_zero.2 rfl

/-- The trace of a plane partition, the sum of its diagonal entries `π (i, i)`. -/
def trace (π : PlanePartition) : ℕ := ∑ c ∈ π.shape.cells with c.1 = c.2, π c

/-- The trace is the sum of the entries over the diagonal cells of the shape. -/
theorem trace_eq_sum_shape (π : PlanePartition) :
    π.trace = ∑ c ∈ π.shape.cells with c.1 = c.2, π c := (rfl)

/-- The trace is the sum of the first `r` diagonal entries as soon as the next one is zero. -/
theorem trace_eq_sum_range (h : π (r, r) = 0) : π.trace = ∑ i ∈ range r, π (i, i) := by
  have hdiag {i : ℕ} (hi : π (i, i) ≠ 0) : i < r := by
    contrapose! hi
    exact Nat.eq_zero_of_le_zero (h ▸ π.antitone ⟨hi, hi⟩)
  rw [trace_eq_sum_shape, ← sum_diag (range r) π]
  refine sum_subset (fun c hc => ?_) ?_ <;> grind [mem_shape, YoungDiagram.mem_cells]

/-- The trace is the sum of the diagonal entries in the nonzero rows. -/
theorem trace_eq_sum_range_numRows (π : PlanePartition) :
    π.trace = ∑ i ∈ range π.numRows, π (i, i) :=
  trace_eq_sum_range (numRows_le_iff.1 le_rfl _ _ le_rfl)

/-- The trace is at most the size. -/
theorem trace_le_size (π : PlanePartition) : π.trace ≤ π.size :=
  (sum_le_sum_of_subset (filter_subset _ _)).trans_eq π.size_eq_sum_shape.symm

theorem maxPart_le_trace (π : PlanePartition) : π.maxPart ≤ π.trace := by
  rcases Nat.eq_zero_or_pos π.numRows with h | h
  · simp [numRows_eq_zero.1 h]
  · rw [trace_eq_sum_range_numRows]
    exact single_le_sum (f := fun i => π (i, i)) (fun _ _ => Nat.zero_le _) (mem_range.2 h)

/-- Only the empty plane partition has trace zero. -/
@[simp]
theorem trace_eq_zero : π.trace = 0 ↔ π = 0 :=
  ⟨fun h => maxPart_eq_zero.1 (Nat.eq_zero_of_le_zero (h ▸ π.maxPart_le_trace)),
    fun h => Nat.eq_zero_of_le_zero ((trace_le_size π).trans_eq (size_eq_zero.2 h))⟩

@[simp]
theorem trace_zero : (0 : PlanePartition).trace = 0 := trace_eq_zero.2 rfl

/-- There are finitely many plane partitions of each size. -/
instance finite_size_eq (n : ℕ) : Finite {π : PlanePartition // π.size = n} := by
  refine Finite.of_injective (β := (range n ×ˢ range n).finsuppAntidiag n)
    (fun π => ⟨π.val.entries, ?_⟩) fun π ρ h => Subtype.ext (ext fun i j => ?_)
  · -- the first `n` rows and the first `n` columns contain the shape
    refine mem_finsuppAntidiag_iff_degree.2 ⟨π.property, fun c hc => ?_⟩
    have hc : c ∈ π.val.shape := mem_shape.2 (Finsupp.mem_support_iff.1 hc)
    exact mem_product.2
      ⟨mem_range.2 <| (YoungDiagram.lt_colLen_zero_of_mem hc).trans_le <|
          π.val.numRows_le_size.trans_eq π.property,
        mem_range.2 <| YoungDiagram.snd_lt_of_rowLen_zero_le_of_mem
          (π.val.numCols_le_size.trans_eq π.property) hc⟩
  · exact DFunLike.congr_fun (congrArg Subtype.val h) (i, j)

/-! ### Transposition -/

/-- The transpose of a plane partition, with rows and columns exchanged. -/
def transpose (π : PlanePartition) : PlanePartition where
  entries := Finsupp.equivMapDomain (Equiv.prodComm ℕ ℕ) π.entries
  antitone_entries _ _ h := π.antitone (Prod.swap_le_swap.2 h)

@[simp]
theorem transpose_apply (π : PlanePartition) (c : ℕ × ℕ) : π.transpose c = π c.swap := (rfl)

@[simp]
theorem transpose_transpose (π : PlanePartition) : π.transpose.transpose = π := by ext; simp

@[simp]
theorem transpose_inj : π.transpose = ρ.transpose ↔ π = ρ :=
  (Function.Involutive.injective transpose_transpose).eq_iff

@[simp]
theorem transpose_zero : (0 : PlanePartition).transpose = 0 := by ext; simp

@[simp]
theorem shape_transpose (π : PlanePartition) : π.transpose.shape = π.shape.transpose := by
  ext c
  simp

@[simp]
theorem numRows_transpose (π : PlanePartition) : π.transpose.numRows = π.numCols := by
  simp [← colLen_zero_shape]

@[simp]
theorem numCols_transpose (π : PlanePartition) : π.transpose.numCols = π.numRows := by
  simp [← rowLen_zero_shape]

@[simp]
theorem maxPart_transpose (π : PlanePartition) : π.transpose.maxPart = π.maxPart := by
  simp [← apply_zero_zero]

@[simp]
theorem size_transpose (π : PlanePartition) : π.transpose.size = π.size := by
  simp [size_eq_sum_shape]

@[simp]
theorem trace_transpose (π : PlanePartition) : π.transpose.trace = π.trace := by
  rw [π.trace_eq_sum_range_numRows, trace_eq_sum_range (r := π.numRows)]
  · simp
  · simpa using numRows_le_iff.1 le_rfl π.numRows π.numRows le_rfl

/-- A plane partition is **symmetric** when it equals its transpose. -/
def IsSymmetric (π : PlanePartition) : Prop := π.transpose = π

theorem isSymmetric_def : π.IsSymmetric ↔ π.transpose = π := (Iff.rfl)

/-- A plane partition is symmetric if and only if its entries at `(i, j)` and `(j, i)` agree. -/
theorem isSymmetric_iff : π.IsSymmetric ↔ ∀ i j, π (i, j) = π (j, i) := by
  simp [isSymmetric_def, PlanePartition.ext_iff, eq_comm]

theorem IsSymmetric.transpose_eq (h : π.IsSymmetric) : π.transpose = π := h

@[simp]
theorem isSymmetric_zero : (0 : PlanePartition).IsSymmetric := transpose_zero

theorem IsSymmetric.numRows_eq_numCols (h : π.IsSymmetric) : π.numRows = π.numCols := by
  rw [← numCols_transpose, h.transpose_eq]

/-! ### Plane partitions with entries at most one -/

/-- The plane partition with entry one on every cell of a Young diagram and zero elsewhere. -/
noncomputable def ofYoungDiagram (μ : YoungDiagram) : PlanePartition where
  entries := Finsupp.indicator μ.cells fun _ _ => 1
  antitone_entries a b h := by
    have : b ∈ μ → a ∈ μ := μ.up_left_mem h.1 h.2
    simp only [Finsupp.indicator_apply, YoungDiagram.mem_cells]
    grind

@[simp]
theorem ofYoungDiagram_apply (μ : YoungDiagram) (c : ℕ × ℕ) :
    ofYoungDiagram μ c = if c ∈ μ then 1 else 0 :=
  (congrFun (coe_mk _ _) c).trans (by simp [Finsupp.indicator_apply])

@[simp]
theorem shape_ofYoungDiagram (μ : YoungDiagram) : (ofYoungDiagram μ).shape = μ := by
  ext
  simp

@[simp]
theorem ofYoungDiagram_inj {μ ν : YoungDiagram} :
    ofYoungDiagram μ = ofYoungDiagram ν ↔ μ = ν :=
  (Function.LeftInverse.injective shape_ofYoungDiagram).eq_iff

/-- The largest part of the plane partition of a Young diagram is one, unless the diagram is
empty. -/
@[simp]
theorem maxPart_ofYoungDiagram (μ : YoungDiagram) :
    (ofYoungDiagram μ).maxPart = if (0, 0) ∈ μ then 1 else 0 := by
  rw [← apply_zero_zero, ofYoungDiagram_apply]

theorem maxPart_ofYoungDiagram_le_one (μ : YoungDiagram) : (ofYoungDiagram μ).maxPart ≤ 1 := by
  rw [maxPart_ofYoungDiagram]
  split <;> simp

/-- The size of the plane partition of a Young diagram is the number of cells. -/
@[simp]
theorem size_ofYoungDiagram (μ : YoungDiagram) : (ofYoungDiagram μ).size = μ.card := by
  rw [size_eq_card_shape (maxPart_ofYoungDiagram_le_one μ), shape_ofYoungDiagram]

/-- The trace of the plane partition of a Young diagram is the Durfee size, the number of diagonal
cells. -/
@[simp]
theorem trace_ofYoungDiagram (μ : YoungDiagram) : (ofYoungDiagram μ).trace = μ.durfeeSize := by
  rw [trace_eq_sum_shape, shape_ofYoungDiagram, μ.durfeeSize_eq_card_filter_fst_eq_snd,
    card_eq_sum_ones]
  exact sum_congr rfl fun c hc => by simp_all

@[simp]
theorem numRows_ofYoungDiagram (μ : YoungDiagram) : (ofYoungDiagram μ).numRows = μ.colLen 0 := by
  rw [← colLen_zero_shape, shape_ofYoungDiagram]

@[simp]
theorem numCols_ofYoungDiagram (μ : YoungDiagram) : (ofYoungDiagram μ).numCols = μ.rowLen 0 := by
  rw [← rowLen_zero_shape, shape_ofYoungDiagram]

@[simp]
theorem transpose_ofYoungDiagram (μ : YoungDiagram) :
    (ofYoungDiagram μ).transpose = ofYoungDiagram μ.transpose := by
  ext i j
  simp

/-- The plane partition of a Young diagram is symmetric if and only if the diagram is. -/
@[simp]
theorem isSymmetric_ofYoungDiagram {μ : YoungDiagram} :
    (ofYoungDiagram μ).IsSymmetric ↔ μ.transpose = μ := by
  rw [isSymmetric_def, transpose_ofYoungDiagram, ofYoungDiagram_inj]

@[simp]
theorem ofYoungDiagram_bot : ofYoungDiagram ⊥ = 0 := by
  rw [← shape_eq_bot, shape_ofYoungDiagram]

/-- A plane partition with entries at most one is recovered from its shape. -/
theorem ofYoungDiagram_shape (h : π.maxPart ≤ 1) : ofYoungDiagram π.shape = π := by
  ext i j
  have := (π.apply_le_maxPart (i, j)).trans h
  simp only [ofYoungDiagram_apply, mem_shape]
  grind

/-- **Plane partitions with entries at most one are Young diagrams**, through their shape. -/
noncomputable def shapeEquiv : {π : PlanePartition // π.maxPart ≤ 1} ≃ YoungDiagram where
  toFun π := π.val.shape
  invFun μ := ⟨ofYoungDiagram μ, maxPart_ofYoungDiagram_le_one μ⟩
  left_inv π := Subtype.ext (ofYoungDiagram_shape π.property)
  right_inv := shape_ofYoungDiagram

@[simp]
theorem shapeEquiv_apply (π : {π : PlanePartition // π.maxPart ≤ 1}) :
    shapeEquiv π = π.val.shape := (rfl)

@[simp]
theorem val_shapeEquiv_symm_apply (μ : YoungDiagram) :
    (shapeEquiv.symm μ).val = ofYoungDiagram μ := (rfl)

end PlanePartition

end TauCeti
