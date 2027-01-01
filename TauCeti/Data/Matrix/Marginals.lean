/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Finsupp.EmbDomain
import TauCeti.Data.Finsupp.Prod
import TauCeti.Data.Matrix.DiagonalBlocks

/-!
# Prescribed matrix marginals

`Matrix.HasMarginals` records the row and column sums used in matrix scaling and transportation.
`Matrix.transportPolytope` consists of the nonnegative matrices with those sums.
The two families of sums have the same total (`Matrix.HasMarginals.sum_eq`). They are constant with
the same value exactly when every row sum is equal to every column sum
(`Matrix.exists_hasMarginals_const_iff`). For given row and column sums with the same total, the
entries outside one row and one column can be prescribed (`Matrix.exists_hasMarginals_forall_eq`),
and they determine the matrix (`Matrix.HasMarginals.eq_of_forall_ne`).
These sums bound the entries of a nonnegative matrix and determine its cost whenever each
entry's unit cost splits into a row price and a column price.

Transposing a matrix exchanges its marginals (`Matrix.hasMarginals_transpose`), and relabelling the
rows and columns relabels them (`Matrix.hasMarginals_submatrix_equiv`). The marginals of a block
diagonal matrix are those of its blocks (`Matrix.hasMarginals_blockDiagonal'`). The marginals of a
sum of matrices are the sums of their marginals (`Matrix.HasMarginals.add`), so adding a constant to
every entry shifts them (`Matrix.hasMarginals_add_const_iff`). The column sums of a symmetric matrix
are its row sums (`Matrix.IsSymm.hasMarginals_iff`). The matrix of a bijection has unit marginals
(`Equiv.hasMarginals_toMatrix_toPEquiv`). The marginals of a finitely supported function on a
product, read as a matrix, are its push-forwards along the two projections
(`Matrix.hasMarginals_of_iff_mapDomain`).

Over a monoid such as `ℕ`, in which nonzero elements do not add up to zero, a finitely supported
function on `α × β`, for arbitrary types `α` and `β`, vanishes outside the rows and columns whose
sum is nonzero. So counting the finitely supported matrices with prescribed row and column sums
reduces to finite matrices (`Finsupp.marginsEquivMatrix`).

Read as a vector indexed by the cells `ι × κ`, a table is sent to its row sums and its column sums
by one matrix, `TauCeti.tableMarginMatrix ι κ R`, so having marginals `r` and `s` is the linear
system `TauCeti.tableMarginMatrix_mulVec_eq_sumElim_iff`.

## References

* `Finsupp.marginsEquivMatrix` plays the role of `ncard_supportedNatMatrices_of_subset` in
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/KernelProduct.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`), which counts the matrices of natural
  numbers with given row and column sums by those supported on a finite set of positions in `ℕ × ℕ`.
* `Matrix.hasMarginals_blockDiagonal'` is the line sum computation in
  `exists_mem_lineSumMatrices_forall_block_eq` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean` of the same repository, for
  any row and column sums.
* `Matrix.hasMarginals_add_const_iff` generalizes the step with the all-ones matrix in
  `posMagicCount_eq` of `EnumerativeCombinatorics/Polyhedral/MagicSquare.lean` there.
* `Matrix.HasMarginals.eq_of_forall_ne` generalizes
  `eq_zero_of_mem_zeroLineSumSubmodule_of_castSucc` of
  `EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean` there, which treats real square
  matrices with zero line sums and their last row and column.
-/

public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ]

/-- `P` has row sums `a` and column sums `b`, that is `(∑ j, P i j) = a i` and
`(∑ i, P i j) = b j` for all `i` and `j`.

This is the two sum equalities only. The nonnegativity of a matrix with these marginals is a
separate hypothesis, as it is in the results below. -/
def HasMarginals [AddCommMonoid R] (P : Matrix ι κ R) (a : ι → R) (b : κ → R) : Prop :=
  (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j)

@[simp] theorem hasMarginals_def [AddCommMonoid R] (P : Matrix ι κ R) (a : ι → R) (b : κ → R) :
    HasMarginals P a b ↔ (∀ i, (∑ j, P i j) = a i) ∧ (∀ j, (∑ i, P i j) = b j) := Iff.rfl

/-- The row sums and the column sums of a matrix have the same total. -/
theorem HasMarginals.sum_eq [AddCommMonoid R] {P : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hP : HasMarginals P a b) : ∑ i, a i = ∑ j, b j := by
  simp only [← hP.1, ← hP.2]
  exact Finset.sum_comm

/-- The row and column sums of a matrix are all equal to one value exactly when every row sum is
equal to every column sum. -/
theorem exists_hasMarginals_const_iff [AddCommMonoid R] {P : Matrix ι κ R} :
    (∃ r, P.HasMarginals (fun _ => r) fun _ => r) ↔ ∀ i j, ∑ l, P i l = ∑ k, P k j := by
  refine ⟨fun ⟨r, hr, hc⟩ i j => (hr i).trans (hc j).symm, fun h => ?_⟩
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp⟩
  cases isEmpty_or_nonempty κ
  · exact ⟨0, by simp⟩
  let i₀ := Classical.arbitrary ι
  let j₀ := Classical.arbitrary κ
  exact ⟨∑ l, P i₀ l, fun i => (h i j₀).trans (h i₀ j₀).symm, fun j => (h i₀ j).symm⟩

/-- Two matrices with the same row and column sums are equal if they agree outside one row and one
column. -/
theorem HasMarginals.eq_of_forall_ne [AddCancelCommMonoid R] {P Q : Matrix ι κ R} {a : ι → R}
    {b : κ → R} (hP : P.HasMarginals a b) (hQ : Q.HasMarginals a b) {i₀ : ι} {j₀ : κ}
    (h : ∀ i ≠ i₀, ∀ j ≠ j₀, P i j = Q i j) : P = Q := by
  have hrow (i : ι) (hi : i ≠ i₀) (j : κ) : P i j = Q i j := by
    obtain rfl | hj := eq_or_ne j j₀
    · exact (Finset.sum_eq_sum_iff_single (Finset.mem_univ j) fun l _ hl => h i hi l hl).1
        ((hP.1 i).trans (hQ.1 i).symm)
    · exact h i hi j hj
  ext i j
  obtain rfl | hi := eq_or_ne i i₀
  · exact (Finset.sum_eq_sum_iff_single (Finset.mem_univ i) fun k _ hk => hrow k hk j).1
      ((hP.2 j).trans (hQ.2 j).symm)
  · exact hrow i hi j

/-- The entries outside one row and one column of a matrix with given row sums `a` and column sums
`b` can be prescribed, provided that `a` and `b` have the same total. By
`Matrix.HasMarginals.sum_eq` this condition is necessary. -/
theorem exists_hasMarginals_forall_eq [AddCommGroup R] (P : Matrix ι κ R) {a : ι → R} {b : κ → R}
    (hab : ∑ i, a i = ∑ j, b j) (i₀ : ι) (j₀ : κ) :
    ∃ Q : Matrix ι κ R, Q.HasMarginals a b ∧ ∀ i ≠ i₀, ∀ j ≠ j₀, Q i j = P i j := by
  classical
  -- Correct the row sums of `P` in the column `j₀`, and then the column sums in the row `i₀`.
  refine ⟨of fun i j => P i j + (if j = j₀ then a i - ∑ l, P i l else 0) +
    if i = i₀ then b j - ∑ k, P k j - (if j = j₀ then ∑ k, a k - ∑ k, ∑ l, P k l else 0) else 0,
    (hasMarginals_def _ _ _).2 ⟨fun i => ?_, fun j => ?_⟩, fun i hi j hj => by simp [hi, hj]⟩
  · by_cases hi : i = i₀ <;>
      simp [hi, hab, Finset.sum_add_distrib, Finset.sum_comm (f := fun j k => P k j)]
  · by_cases hj : j = j₀ <;> simp [hj, Finset.sum_add_distrib]

/-- If all row and column sums of a matrix are nonzero, then every row and every column has a
nonzero entry. -/
theorem HasMarginals.biTotal_ne_zero [AddCommMonoid R] {P : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hP : HasMarginals P a b) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    Relator.BiTotal fun i j ↦ P i j ≠ 0 :=
  ⟨fun i ↦ by simpa using Finset.exists_ne_zero_of_sum_ne_zero ((hP.1 i).trans_ne (ha i)),
    fun j ↦ by simpa using Finset.exists_ne_zero_of_sum_ne_zero ((hP.2 j).trans_ne (hb j))⟩

/-- Transposing a matrix exchanges its row and column sums. -/
theorem hasMarginals_transpose [AddCommMonoid R] {P : Matrix ι κ R} {a : ι → R} {b : κ → R} :
    Pᵀ.HasMarginals b a ↔ P.HasMarginals a b := by
  simp [and_comm]

/-- An entry of a matrix is its row sum minus the sum of the other entries in its row. -/
theorem HasMarginals.apply_eq_sub_sum_row [AddCommGroup R] [DecidableEq κ] {P : Matrix ι κ R}
    {a : ι → R} {b : κ → R} (hP : P.HasMarginals a b) (i : ι) (j₀ : κ) :
    P i j₀ = a i - ∑ j : {j // j ≠ j₀}, P i j := by
  rw [← hP.1 i, Fintype.sum_eq_add_sum_subtype_ne _ j₀, add_sub_cancel_right]

/-- An entry of a matrix is its column sum minus the sum of the other entries in its column. -/
theorem HasMarginals.apply_eq_sub_sum_col [AddCommGroup R] [DecidableEq ι] {P : Matrix ι κ R}
    {a : ι → R} {b : κ → R} (hP : P.HasMarginals a b) (i₀ : ι) (j : κ) :
    P i₀ j = b j - ∑ i : {i // i ≠ i₀}, P i j :=
  (hasMarginals_transpose.2 hP).apply_eq_sub_sum_row j i₀

/-- Relabelling the rows and the columns of a matrix relabels its row and column sums. -/
theorem hasMarginals_submatrix_equiv [AddCommMonoid R] {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e : ι' ≃ ι) (f : κ' ≃ κ) {P : Matrix ι κ R} {a : ι → R} {b : κ → R} :
    (P.submatrix e f).HasMarginals (a ∘ e) (b ∘ f) ↔ P.HasMarginals a b := by
  simp only [hasMarginals_def, submatrix_apply, Function.comp_apply]
  exact and_congr (e.forall_congr fun i => by rw [Equiv.sum_comp f (P (e i))])
    (f.forall_congr fun j => by rw [Equiv.sum_comp e (P · (f j))])

/-- A block diagonal matrix has row sums `a` and column sums `b` exactly when each of its diagonal
blocks has the row and column sums that `a` and `b` prescribe for it. -/
theorem hasMarginals_blockDiagonal' [AddCommMonoid R] {o : Type*} [Fintype o] [DecidableEq o]
    {m n : o → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] {P : ∀ k, Matrix (m k) (n k) R}
    {a : (Σ k, m k) → R} {b : (Σ k, n k) → R} :
    (blockDiagonal' P).HasMarginals a b ↔
      ∀ k, (P k).HasMarginals (fun i => a ⟨k, i⟩) fun j => b ⟨k, j⟩ := by
  simp only [hasMarginals_def, Sigma.forall, sum_blockDiagonal'_row, sum_blockDiagonal'_col,
    forall_and]

/-- The row and column sums of a sum of two matrices are the sums of their row and column sums. -/
theorem HasMarginals.add [AddCommMonoid R] {P Q : Matrix ι κ R} {a a' : ι → R} {b b' : κ → R}
    (hP : HasMarginals P a b) (hQ : HasMarginals Q a' b') :
    HasMarginals (P + Q) (a + a') (b + b') :=
  ⟨fun i => by simp [Finset.sum_add_distrib, hP.1 i, hQ.1 i],
    fun j => by simp [Finset.sum_add_distrib, hP.2 j, hQ.2 j]⟩

/-- If `Q` has row sums `a'` and column sums `b'`, then `P + Q` has row sums `a + a'` and column
sums `b + b'` exactly when `P` has row sums `a` and column sums `b`. -/
theorem HasMarginals.add_iff_left [AddCommMonoid R] [IsRightCancelAdd R] {P Q : Matrix ι κ R}
    {a a' : ι → R} {b b' : κ → R} (hQ : HasMarginals Q a' b') :
    HasMarginals (P + Q) (a + a') (b + b') ↔ HasMarginals P a b := by
  refine ⟨fun h => ⟨fun i => ?_, fun j => ?_⟩, fun hP => hP.add hQ⟩
  · simpa [Finset.sum_add_distrib, hQ.1 i] using h.1 i
  · simpa [Finset.sum_add_distrib, hQ.2 j] using h.2 j

/-- If `P` has row sums `a` and column sums `b`, then `P + Q` has row sums `a + a'` and column sums
`b + b'` exactly when `Q` has row sums `a'` and column sums `b'`. -/
theorem HasMarginals.add_iff_right [AddCommMonoid R] [IsLeftCancelAdd R] {P Q : Matrix ι κ R}
    {a a' : ι → R} {b b' : κ → R} (hP : HasMarginals P a b) :
    HasMarginals (P + Q) (a + a') (b + b') ↔ HasMarginals Q a' b' := by
  have := AddCommMagma.IsLeftCancelAdd.toIsRightCancelAdd R
  rw [add_comm P, add_comm a, add_comm b, hP.add_iff_left]

/-- Adding a constant `c` to every entry of a matrix adds to each row sum as many copies of `c` as
there are columns, and to each column sum as many as there are rows. -/
theorem hasMarginals_add_const_iff [AddCommMonoid R] [IsRightCancelAdd R] {P : Matrix ι κ R}
    {a : ι → R} {b : κ → R} (c : R) :
    (P + of fun _ _ => c).HasMarginals (fun i => a i + Fintype.card κ • c)
      (fun j => b j + Fintype.card ι • c) ↔ P.HasMarginals a b :=
  HasMarginals.add_iff_left (Q := of fun _ _ => c) (by simp)

/-- The column sums of a symmetric matrix are its row sums, so it has row and column sums `a` as
soon as it has row sums `a`. -/
theorem IsSymm.hasMarginals_iff [AddCommMonoid R] {P : Matrix ι ι R} (hP : P.IsSymm)
    {a : ι → R} : P.HasMarginals a a ↔ ∀ i, ∑ j, P i j = a i := by
  simp only [hasMarginals_def, hP.apply, and_self]

/-- A function on `ι × κ`, as a matrix, has row sums `a` and column sums `b` exactly when these are
its push-forwards along the two projections. -/
theorem hasMarginals_of_iff_mapDomain [AddCommMonoid R] {P : ι × κ →₀ R} {a : ι → R} {b : κ → R} :
    (Matrix.of fun i j => P (i, j)).HasMarginals a b ↔
      ⇑(P.mapDomain Prod.fst) = a ∧ ⇑(P.mapDomain Prod.snd) = b := by
  simp [funext_iff, Finsupp.mapDomain_fst_apply, Finsupp.mapDomain_snd_apply]

/-- The matrix of a bijection has unit marginals. -/
@[simp↓]
theorem _root_.Equiv.hasMarginals_toMatrix_toPEquiv [DecidableEq κ] [AddCommMonoid R] [One R]
    (σ : ι ≃ κ) : (σ.toPEquiv.toMatrix : Matrix ι κ R).HasMarginals 1 1 := by
  refine (hasMarginals_def _ _ _).2 ⟨by simp, fun j ↦ ?_⟩
  rw [← σ.symm.sum_comp]
  simp

/-- The transport polytope of `a` and `b` consists of the nonnegative matrices with row sums
`a` and column sums `b`. For real probability marginals, `TauCeti.RealPlans μ ν` describes
the same set with plans written as functions on `ι × κ`. -/
def transportPolytope [AddCommMonoid R] [LE R] (a : ι → R) (b : κ → R) : Set (Matrix ι κ R) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b}

@[simp] theorem mem_transportPolytope [AddCommMonoid R] [LE R]
    {P : Matrix ι κ R} {a : ι → R} {b : κ → R} :
    P ∈ transportPolytope a b ↔ (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b :=
  Iff.rfl

/-- Every entry of a nonnegative matrix is at most its row sum and its column sum. -/
theorem HasMarginals.apply_le [AddCommMonoid R] [Preorder R] [AddLeftMono R]
    {P : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hP : HasMarginals P a b) (h0 : ∀ i j, 0 ≤ P i j) (i : ι) (j : κ) :
    P i j ≤ a i ∧ P i j ≤ b j :=
  ⟨hP.1 i ▸ Finset.single_le_sum (fun j' _ ↦ h0 i j') (Finset.mem_univ j),
    hP.2 j ▸ Finset.single_le_sum (fun i' _ ↦ h0 i' j) (Finset.mem_univ i)⟩

/-- Summed against a matrix with row sums `a` and column sums `b`, a function `f i + g j` of the
row plus a function of the column gives `∑ i, a i * f i + ∑ j, b j * g j`: only the marginals of
the matrix enter. -/
theorem HasMarginals.sum_sum_mul_add [NonUnitalNonAssocSemiring R]
    {Q : Matrix ι κ R} {a : ι → R} {b : κ → R}
    (hQ : HasMarginals Q a b) (f : ι → R) (g : κ → R) :
    ∑ i, ∑ j, Q i j * (f i + g j) = ∑ i, a i * f i + ∑ j, b j * g j := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, hQ.1]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hQ.2]

/-- The mirror of `Matrix.HasMarginals.sum_sum_mul_add`, with the split function on the left. -/
theorem HasMarginals.sum_sum_add_mul [NonUnitalNonAssocSemiring R] {Q : Matrix ι κ R} {a : ι → R}
    {b : κ → R} (hQ : HasMarginals Q a b) (f : ι → R) (g : κ → R) :
    ∑ i, ∑ j, (f i + g j) * Q i j = ∑ i, f i * a i + ∑ j, g j * b j := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hQ.1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hQ.2]

end Matrix

namespace TauCeti

open Function Matrix

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]

section Entries

variable [Zero R] [One R]

variable (ι κ R) in
/-- The matrix of the margins of `ι × κ` tables with entries in `R`: its rows are indexed by the
rows and the columns of the table, its columns by the cells, and it sends a table to its row sums
and its column sums. -/
def tableMarginMatrix : Matrix (ι ⊕ κ) (ι × κ) R :=
  fromRows (of fun a p => if p.1 = a then 1 else 0) (of fun b p => if p.2 = b then 1 else 0)

variable (ι κ R) in
/-- The margin matrix consists of a block for the row sums above a block for the column sums. -/
theorem tableMarginMatrix_def :
    tableMarginMatrix ι κ R =
      fromRows (of fun a p => if p.1 = a then 1 else 0) (of fun b p => if p.2 = b then 1 else 0) :=
  (rfl)

/-- The row of the margin matrix for the row `a` of the table. -/
@[simp]
theorem tableMarginMatrix_inl (a : ι) (p : ι × κ) :
    tableMarginMatrix ι κ R (.inl a) p = if p.1 = a then 1 else 0 :=
  (rfl)

/-- The row of the margin matrix for the column `b` of the table. -/
@[simp]
theorem tableMarginMatrix_inr (b : κ) (p : ι × κ) :
    tableMarginMatrix ι κ R (.inr b) p = if p.2 = b then 1 else 0 :=
  (rfl)

end Entries

section MulVec

variable [Fintype ι] [Fintype κ] [NonAssocSemiring R]

/-- The margin matrix sends a table to its row sums. -/
@[simp]
theorem tableMarginMatrix_mulVec_inl (x : ι × κ → R) (a : ι) :
    (tableMarginMatrix ι κ R *ᵥ x) (.inl a) = ∑ b, x (a, b) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type_right]

/-- The margin matrix sends a table to its column sums. -/
@[simp]
theorem tableMarginMatrix_mulVec_inr (x : ι × κ → R) (b : κ) :
    (tableMarginMatrix ι κ R *ᵥ x) (.inr b) = ∑ a, x (a, b) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type]

/-- The margin matrix sends a table to `(r, s)` exactly when the table has row sums `r` and column
sums `s`. -/
theorem tableMarginMatrix_mulVec_eq_sumElim_iff {x : ι × κ → R} {r : ι → R} {s : κ → R} :
    tableMarginMatrix ι κ R *ᵥ x = Sum.elim r s ↔ (of (curry x)).HasMarginals r s := by
  simp [funext_iff, curry]

/-- The margin matrix sends a table to zero exactly when the rows and the columns of the table sum
to zero. -/
theorem tableMarginMatrix_mulVec_eq_zero_iff {x : ι × κ → R} :
    tableMarginMatrix ι κ R *ᵥ x = 0 ↔
      (∀ a, ∑ b, x (a, b) = 0) ∧ ∀ b, ∑ a, x (a, b) = 0 := by
  simp [funext_iff]

end MulVec

end TauCeti

namespace Finsupp

variable {α β ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
  [Subsingleton (AddUnits M)]

/-- **Finitely supported matrices with prescribed margins are finite matrices**: over a monoid `M`
in which no two nonzero elements add up to zero, such as `ℕ`, let `a` and `b` be finitely supported
on `α` and `β`, and let `f : ι ↪ α` and `g : κ ↪ β` be embeddings of finite types whose ranges
contain their supports. Restriction to the rows `f i` and the columns `g j` identifies the finitely
supported functions on `α × β` with row sums `a` and column sums `b` with the `ι × κ` matrices with
row sums `a ∘ f` and column sums `b ∘ g`. -/
noncomputable def marginsEquivMatrix (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g) :
    {A : α × β →₀ M // A.mapDomain Prod.fst = a ∧ A.mapDomain Prod.snd = b} ≃
      {B : Matrix ι κ M // B.HasMarginals (a ∘ f) (b ∘ g)} where
  toFun A := ⟨.of fun i j => A.val (f i, g j), by
    obtain ⟨A, rfl, rfl⟩ := A
    obtain ⟨A', rfl⟩ := mem_range_embDomain_prodMap_of_support_mapDomain_subset ha hb
    simp only [embDomain_prodMap_apply_mk]
    exact Matrix.hasMarginals_of_iff_mapDomain.2
      ⟨(embDomain_eq_iff_of_support_subset ha).1 (mapDomain_fst_embDomain_prodMap ..).symm,
        (embDomain_eq_iff_of_support_subset hb).1 (mapDomain_snd_embDomain_prodMap ..).symm⟩⟩
  invFun B := ⟨(equivFunOnFinite.symm fun p => B.val p.1 p.2).embDomain (f.prodMap g), by
    rw [mapDomain_fst_embDomain_prodMap, mapDomain_snd_embDomain_prodMap,
      embDomain_eq_iff_of_support_subset ha, embDomain_eq_iff_of_support_subset hb,
      ← Matrix.hasMarginals_of_iff_mapDomain]
    simpa using B.property⟩
  left_inv A := by
    obtain ⟨A, rfl, rfl⟩ := A
    obtain ⟨A', rfl⟩ := mem_range_embDomain_prodMap_of_support_mapDomain_subset ha hb
    refine Subtype.ext ((embDomain_inj ..).2 ?_)
    ext ⟨i, j⟩
    simp
  right_inv B := by
    ext i j
    simp

/-- The entries of the finite matrix of a finitely supported one. -/
@[simp]
theorem coe_marginsEquivMatrix_apply (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g)
    (A : {A : α × β →₀ M // A.mapDomain Prod.fst = a ∧ A.mapDomain Prod.snd = b}) (i : ι) (j : κ) :
    (marginsEquivMatrix a b f g ha hb A).val i j = A.val (f i, g j) :=
  (rfl)

/-- The finitely supported matrix of a finite one is its extension by zero. -/
@[simp]
theorem coe_marginsEquivMatrix_symm_apply (a : α →₀ M) (b : β →₀ M) (f : ι ↪ α) (g : κ ↪ β)
    (ha : ↑a.support ⊆ Set.range f) (hb : ↑b.support ⊆ Set.range g)
    (B : {B : Matrix ι κ M // B.HasMarginals (a ∘ f) (b ∘ g)}) :
    ((marginsEquivMatrix a b f g ha hb).symm B).val =
      (equivFunOnFinite.symm fun p => B.val p.1 p.2).embDomain (f.prodMap g) :=
  (rfl)

end Finsupp
