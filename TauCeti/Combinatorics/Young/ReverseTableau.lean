/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.SemistandardTableau
import TauCeti.Data.Fin.StrictAnti

/-!
# Reverse semistandard Young tableaux

A reverse semistandard tableau of shape `μ` fills the cells of the Young diagram `μ` with natural
numbers that decrease weakly along the rows and strictly down the columns. It is the
order-reversed form of a semistandard tableau, also called a column-strict plane partition of
shape `μ`. Pairs of reverse semistandard tableaux of a common shape encode plane partitions, the
columns of the two tableaux being read as Frobenius coordinates.

Entries start at `0`; the reverse semistandard tableaux of the literature often have positive
entries, and are those of this file with every entry increased by one.

In a finite alphabet `{0, …, N - 1}` the complementation `e ↦ N - 1 - e` of the letters exchanges
reverse semistandard tableaux and semistandard tableaux.

## Main definitions

* `TauCeti.ReverseSSYT μ`: the reverse semistandard tableaux of shape `μ`, functions
  `ℕ → ℕ → ℕ` that vanish off `μ`, like Mathlib's `SemistandardYoungTableau μ`.
* `TauCeti.ReverseSSYT.size`: the sum of the entries.
* `TauCeti.BoundedReverseSSYT N μ`: those with entries smaller than `N`, a finite type.
* `TauCeti.BoundedReverseSSYT.complEquiv N μ`: complementation, an equivalence with
  `TauCeti.BoundedSSYT N μ`.

## Main results

* `TauCeti.ReverseSSYT.entry_le_entry_zero_zero`: the entry at `(0, 0)` is the largest, so for
  a nonempty shape it alone decides whether all entries are smaller than a given bound
  (`TauCeti.ReverseSSYT.forall_entry_lt_iff`).
* `TauCeti.ReverseSSYT.legLength_le_entry`: the entry at a cell is at least the leg length of the
  cell, the number of cells below it in its column.
* `TauCeti.BoundedReverseSSYT.size_add_sum_complEquiv`: the entries of a tableau and of its
  complement add up to `(N - 1) |μ|`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.10, p. 314, for reverse
  semistandard tableaux, and Section 7.20, pp. 366–368, for plane partitions as pairs of them.
* The representation follows Mathlib's `SemistandardYoungTableau`. The complementation follows
  C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0),
  `EnumerativeCombinatorics/PlanePartition/RowColumnBound.lean`: `ssytComplOfReverse`,
  `reverseComplOfSsyt` and `reverseComplOfSsyt_ssytComplOfReverse`. That file also has the bound
  `SkewReverseTableau.entry_le_entry_zero_zero`. The structure `SkewReverseTableau` of
  `EnumerativeCombinatorics/Definitions.lean` treats skew shapes, and `BoundedReverseTableau` of
  `EnumerativeCombinatorics/PlanePartition/HookContent.lean` is its bounded form for a straight
  shape.
-/

public section

namespace TauCeti

/-- A **reverse semistandard tableau** of shape `μ`: a filling of the cells of the Young diagram
`μ` by natural numbers, weakly decreasing along the rows and strictly decreasing down the columns,
extended by zero off `μ`. -/
structure ReverseSSYT (μ : YoungDiagram) where
  /-- The entry at row `i` and column `j`, both numbered from zero. -/
  entry : ℕ → ℕ → ℕ
  /-- Entries decrease weakly along the rows. -/
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ μ → entry i j₂ ≤ entry i j₁
  /-- Entries decrease strictly down the columns. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ μ → entry i₂ j < entry i₁ j
  /-- Entries vanish off the shape. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0

namespace ReverseSSYT

variable {μ : YoungDiagram} {i i₁ i₂ j j₁ j₂ : ℕ}

instance : FunLike (ReverseSSYT μ) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective := by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; congr

@[simp]
theorem entry_eq_coe (T : ReverseSSYT μ) : T.entry = ⇑T := rfl

@[simp]
theorem mk_apply (f : ℕ → ℕ → ℕ) (hr hc hz) : (mk (μ := μ) f hr hc hz) i j = f i j := rfl

/-- The entries of a reverse semistandard tableau decrease weakly along a row. -/
theorem row_weak (T : ReverseSSYT μ) (hj : j₁ ≤ j₂) (h : (i, j₂) ∈ μ) : T i j₂ ≤ T i j₁ := by
  obtain rfl | hj := hj.eq_or_lt
  · exact le_rfl
  · exact T.row_weak' hj h

/-- The entries of a reverse semistandard tableau decrease strictly down a column. -/
theorem col_strict (T : ReverseSSYT μ) (hi : i₁ < i₂) (h : (i₂, j) ∈ μ) : T i₂ j < T i₁ j :=
  T.col_strict' hi h

/-- A reverse semistandard tableau vanishes off its shape. -/
@[simp]
theorem zeros (T : ReverseSSYT μ) (h : (i, j) ∉ μ) : T i j = 0 :=
  T.zeros' h

/-- Two reverse semistandard tableaux that agree on the cells of their shape are equal. -/
@[ext]
theorem ext {T T' : ReverseSSYT μ} (h : ∀ i j, (i, j) ∈ μ → T i j = T' i j) : T = T' := by
  refine DFunLike.ext T T' fun i => funext fun j => ?_
  by_cases hc : (i, j) ∈ μ
  · exact h i j hc
  · rw [T.zeros hc, T'.zeros hc]

/-- The entries of a reverse semistandard tableau decrease strictly down a column and weakly along
a row, so from a cell to one weakly below and to the right of it they decrease by at least the
number of rows descended. -/
theorem entry_add_sub_le_entry (T : ReverseSSYT μ) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (h : (i₂, j₂) ∈ μ) : T i₂ j₂ + (i₂ - i₁) ≤ T i₁ j₁ := by
  have h₂ := YoungDiagram.mem_iff_lt_colLen.mp h
  have hanti : StrictAnti fun r : Fin (μ.colLen j₂) => T r j₂ := fun _ r hr =>
    T.col_strict hr (YoungDiagram.mem_iff_lt_colLen.mpr r.isLt)
  exact (hanti.add_sub_le_nat (i := ⟨i₁, hi.trans_lt h₂⟩) (j := ⟨i₂, h₂⟩) hi).trans
    (T.row_weak hj (μ.up_left_mem hi le_rfl h))

/-- The entries of a reverse semistandard tableau decrease weakly to the right and downwards. -/
theorem entry_le_of_le (T : ReverseSSYT μ) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : (i₂, j₂) ∈ μ) :
    T i₂ j₂ ≤ T i₁ j₁ :=
  (Nat.le_add_right _ _).trans (T.entry_add_sub_le_entry hi hj h)

/-- **The entry at `(0, 0)` is the largest entry** of a reverse semistandard tableau. -/
theorem entry_le_entry_zero_zero (T : ReverseSSYT μ) (i j : ℕ) : T i j ≤ T 0 0 := by
  by_cases h : (i, j) ∈ μ
  · exact T.entry_le_of_le i.zero_le j.zero_le h
  · simp [h]

/-- All entries of a reverse semistandard tableau of nonempty shape are smaller than `N` if and only
if the entry at `(0, 0)` is. -/
theorem forall_entry_lt_iff (T : ReverseSSYT μ) (h : (0, 0) ∈ μ) {N : ℕ} :
    (∀ i j, (i, j) ∈ μ → T i j < N) ↔ T 0 0 < N :=
  ⟨fun hT => hT 0 0 h, fun hT i j _ => (T.entry_le_entry_zero_zero i j).trans_lt hT⟩

/-- The entry of a reverse semistandard tableau at `(i, j)` is at least the leg length of `(i, j)`,
the number of cells below it in its column. Off the shape both are zero. -/
theorem legLength_le_entry (T : ReverseSSYT μ) (i j : ℕ) : μ.legLength (i, j) ≤ T i j := by
  rw [YoungDiagram.legLength_def]
  obtain h | h := le_or_gt (μ.colLen j) i
  · simp [h]
  · have h₁ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_one_lt_of_lt h)
    have h₂ := T.entry_add_sub_le_entry (Nat.le_sub_one_of_lt h) le_rfl h₁
    dsimp only
    omega

/-- The filling of each cell of `μ` by its leg length, which is the smallest reverse semistandard
tableau of shape `μ` (`TauCeti.ReverseSSYT.legLength_le_entry`). -/
instance : Inhabited (ReverseSSYT μ) where
  default :=
    { entry i j := μ.legLength (i, j)
      row_weak' {i _ _} hj _ := by
        have := μ.colLen_anti _ _ hj.le
        simp only [YoungDiagram.legLength_def]
        omega
      col_strict' hi h := by
        have := YoungDiagram.mem_iff_lt_colLen.mp h
        simp only [YoungDiagram.legLength_def]
        omega
      zeros' h := by
        have := YoungDiagram.mem_iff_lt_colLen.not.mp h
        simp only [YoungDiagram.legLength_def]
        omega }

/-- The entries of the smallest reverse semistandard tableau of shape `μ` are the leg lengths. -/
@[simp]
theorem default_apply (i j : ℕ) : (default : ReverseSSYT μ) i j = μ.legLength (i, j) :=
  (rfl)

/-- The **size** of a reverse semistandard tableau, the sum of its entries over the cells of its
shape. -/
def size (T : ReverseSSYT μ) : ℕ := ∑ c ∈ μ.cells, T c.1 c.2

theorem size_eq_sum (T : ReverseSSYT μ) : T.size = ∑ c ∈ μ.cells, T c.1 c.2 := (rfl)

end ReverseSSYT

/-- The reverse semistandard tableaux of shape `μ` written in the alphabet `{0, …, N - 1}`, that
is, those all of whose entries are smaller than `N`. -/
abbrev BoundedReverseSSYT (N : ℕ) (μ : YoungDiagram) : Type :=
  {T : ReverseSSYT μ // ∀ i j : ℕ, (i, j) ∈ μ → T i j < N}

namespace BoundedReverseSSYT

variable {N : ℕ} {μ : YoungDiagram} {i j : ℕ}

/-- The entries of a reverse semistandard tableau written in the alphabet `{0, …, N - 1}` all use
letters of that alphabet. -/
theorem entry_lt (T : BoundedReverseSSYT N μ) (h : (i, j) ∈ μ) : T.val i j < N :=
  T.property i j h

/-- The complement of a reverse semistandard tableau. -/
private def toBoundedSSYT (T : BoundedReverseSSYT N μ) : BoundedSSYT N μ :=
  ⟨{ entry i j := if (i, j) ∈ μ then N - 1 - T.val i j else 0
     row_weak' hj h := by
      rw [ite_eq_left h, ite_eq_left (μ.up_left_mem le_rfl hj.le h)]
      exact Nat.sub_le_sub_left (T.val.row_weak hj.le h) _
     col_strict' hi h := by
      have h₁ := μ.up_left_mem hi.le le_rfl h
      have h₂ := T.val.col_strict hi h
      have h₃ := T.entry_lt h₁
      rw [ite_eq_left h, ite_eq_left h₁]
      omega
     zeros' h := ite_eq_right h },
    fun i j h => by
      have := T.entry_lt h
      rw [← SemistandardYoungTableau.entry_eq_coe]
      simp only [h, ite_true]
      omega⟩

private theorem toBoundedSSYT_entry (T : BoundedReverseSSYT N μ) (i j : ℕ) :
    (toBoundedSSYT T).val i j = if (i, j) ∈ μ then N - 1 - T.val i j else 0 :=
  (rfl)

/-- The complement of a semistandard tableau. -/
private def ofBoundedSSYT (T : BoundedSSYT N μ) : BoundedReverseSSYT N μ :=
  ⟨{ entry i j := if (i, j) ∈ μ then N - 1 - T.val i j else 0
     row_weak' hj h := by
      rw [ite_eq_left h, ite_eq_left (μ.up_left_mem le_rfl hj.le h)]
      exact Nat.sub_le_sub_left (T.val.row_weak hj h) _
     col_strict' hi h := by
      have h₁ := T.val.col_strict hi h
      have h₂ := T.entry_lt h
      rw [ite_eq_left h, ite_eq_left (μ.up_left_mem hi.le le_rfl h)]
      omega
     zeros' h := ite_eq_right h },
    fun i j h => by
      have := T.entry_lt h
      rw [ReverseSSYT.mk_apply, ite_eq_left h]
      omega⟩

private theorem ofBoundedSSYT_entry (T : BoundedSSYT N μ) (i j : ℕ) :
    (ofBoundedSSYT T).val i j = if (i, j) ∈ μ then N - 1 - T.val i j else 0 :=
  (rfl)

/-- **Complementation of tableaux.** Replacing every entry `e` by `N - 1 - e` turns the reverse
semistandard tableaux of shape `μ` in the alphabet `{0, …, N - 1}` into the semistandard tableaux
of shape `μ` in the same alphabet, bijectively; the inverse is given by the same rule. -/
def complEquiv (N : ℕ) (μ : YoungDiagram) : BoundedReverseSSYT N μ ≃ BoundedSSYT N μ where
  toFun := toBoundedSSYT
  invFun := ofBoundedSSYT
  left_inv T := by
    refine Subtype.ext (ReverseSSYT.ext fun i j h => ?_)
    have := T.entry_lt h
    rw [ofBoundedSSYT_entry, ite_eq_left h, toBoundedSSYT_entry, ite_eq_left h]
    omega
  right_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    rw [toBoundedSSYT_entry]
    split_ifs with h
    · have := T.entry_lt h
      rw [ofBoundedSSYT_entry, ite_eq_left h]
      omega
    · exact (T.val.zeros h).symm

/-- The entry of the complement of a reverse semistandard tableau `T` at a cell of its shape is
`N - 1` minus the entry of `T`. -/
@[simp]
theorem complEquiv_apply_entry (T : BoundedReverseSSYT N μ) (h : (i, j) ∈ μ) :
    (complEquiv N μ T).val i j = N - 1 - T.val i j :=
  (toBoundedSSYT_entry T i j).trans (ite_eq_left h)

/-- The entry of the complement of a semistandard tableau `T` at a cell of its shape is `N - 1`
minus the entry of `T`. -/
@[simp]
theorem complEquiv_symm_apply_entry (T : BoundedSSYT N μ) (h : (i, j) ∈ μ) :
    ((complEquiv N μ).symm T).val i j = N - 1 - T.val i j :=
  (ofBoundedSSYT_entry T i j).trans (ite_eq_left h)

/-- **A shape taller than its alphabet admits no reverse semistandard tableau**: entries decrease
strictly down a column, so a column of more than `N` cells cannot be filled from an `N`-letter
alphabet. -/
theorem isEmpty_of_lt_colLen (h : N < μ.colLen 0) : IsEmpty (BoundedReverseSSYT N μ) :=
  (complEquiv N μ).isEmpty_congr.mpr (BoundedSSYT.isEmpty_of_lt_colLen h)

/-- There are finitely many reverse semistandard tableaux of a given shape in a finite
alphabet. -/
noncomputable instance (N : ℕ) (μ : YoungDiagram) : Fintype (BoundedReverseSSYT N μ) :=
  .ofEquiv _ (complEquiv N μ).symm

/-- **The sizes of complementary tableaux**: the entries of a reverse semistandard tableau of shape
`μ` in the alphabet `{0, …, N - 1}` and those of its complement add up to `(N - 1) |μ|`. -/
theorem size_add_sum_complEquiv (T : BoundedReverseSSYT N μ) :
    T.val.size + ∑ c ∈ μ.cells, (complEquiv N μ T).val c.1 c.2 = (N - 1) * μ.card := by
  rw [ReverseSSYT.size_eq_sum, ← Finset.sum_add_distrib, mul_comm]
  refine Finset.sum_const_nat fun c hc => ?_
  have hc := (YoungDiagram.mem_cells c).mp hc
  rw [complEquiv_apply_entry T hc]
  have := T.entry_lt hc
  omega

/-- The entries of a semistandard tableau of shape `μ` in the alphabet `{0, …, N - 1}` and those of
its complement add up to `(N - 1) |μ|`. -/
theorem size_complEquiv_symm_add_sum (T : BoundedSSYT N μ) :
    ((complEquiv N μ).symm T).val.size + ∑ c ∈ μ.cells, T.val c.1 c.2 = (N - 1) * μ.card := by
  simpa only [Equiv.apply_symm_apply] using size_add_sum_complEquiv ((complEquiv N μ).symm T)

end BoundedReverseSSYT

end TauCeti
