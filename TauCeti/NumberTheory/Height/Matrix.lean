/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
public import TauCeti.NumberTheory.Height.Affine
public import TauCeti.NumberTheory.Height.ScalarSum
import Mathlib.NumberTheory.Height.MvPolynomial
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Entry heights of matrices

Over a field `K` with admissible absolute values, the entry height `Matrix.mulHeight A` of a
matrix `A` with finite row and column index types is the projective multiplicative height
`Height.mulHeight` of the tuple of its entries, indexed by pairs of a row and a column, and
`Matrix.logHeight A` is its logarithm. Like every projective height, it is unchanged by nonzero
scalar multiplication, and the zero matrix, in particular every matrix with an empty row or
column index type, has entry height one. So do the identity matrix and every matrix with at most
one row and at most one column. The entry height is unchanged by transposition and by reindexing
rows and columns, and it does not increase on passing to a submatrix. Over number fields it is
relative: in an extension `L / K` the entry height of `A` is raised to the degree `[L : K]`.

The entry height of a product is at most `(#n) ^ totalWeight K` times the product of the entry
heights of the factors, where `n` is the inner index type
(`Matrix.mulHeight_mul_le`). The factor `#n` is paid only at the archimedean places, and the
bound needs `n` nonempty: a product over an empty inner index type is the zero matrix, of entry
height one, while `(#n) ^ totalWeight ℚ = 0`. Over `ℚ` the constant is attained by
`[1 1] * [[1, 0], [1, 1]] = [2 1]`, whose factors have entry height one and whose product has
entry height `2`. The Arakelov height, whose archimedean local factors are Euclidean norms, obeys
the same product bound with constant one (`Matrix.arakelovMulHeight_mul_le`).

The entry height of a matrix is a different object from the height of its row space, which is
computed from its maximal minors (`Submodule.relativeSubspaceHeight`).

## Main definitions

* `Matrix.mulHeight A`, `Matrix.logHeight A`: the multiplicative and logarithmic entry heights.
* `Matrix.absMulHeight A`, `Matrix.absLogHeight A`: their absolute versions, invariant under
  embeddings of characteristic-zero fields and given by degree roots/division over number fields.

## Main results

* `Matrix.mulHeight_smul`, `Matrix.mulHeight_transpose`, `Matrix.mulHeight_submatrix_equiv` and
  `Matrix.mulHeight_submatrix_le`: projectivity and behaviour under reindexing.
* `Matrix.mulHeight_le_prod_mulHeight₁`: the entry height is bounded by the product of the
  scalar heights of the entries, by `Height.mulHeight_le_prod_mulHeight₁`.
* `Matrix.logHeight_le_sum_logHeight₁`: the logarithmic entry height is bounded by the sum of
  the scalar logarithmic heights of the entries.
* `Matrix.absoluteLogHeightAff_prod_apply_le`: for a matrix with algebraic entries, the absolute
  affine logarithmic height of a tuple of products formed by selecting one entry per row is
  bounded by the sum of the scalar heights of all entries.
* `Matrix.mulHeight_mul_le` and `Matrix.logHeight_mul_le`: the entry height of a product.
* `Matrix.logHeight_mulVec_le`, `Matrix.logHeight_le_logHeight_mulVec_add` and
  `Matrix.abs_logHeight_mulVec_sub_le`: the height of a matrix-vector product is bounded above in
  terms of the entry height of the matrix, and below in terms of the entry height of a left
  inverse.
* `Matrix.mulHeight_map_algebraMap`: over number fields, the entry height in an extension
  `L / K` is the `[L : K]`-th power of the entry height over `K`.
* `Matrix.mulHeight_map_intCast_eq`: over `ℚ`, an integer matrix with coprime entries has entry
  height the largest absolute value of its entries.
* `Matrix.GeneralLinearGroup.exists_row_eq_mulHeight₁_entriesAndInv_le`: a nonzero vector `ξ` is a
  row of an invertible matrix `γ` such that the entries of `γ` and `γ⁻¹` have height at most the
  square of the affine height of `ξ`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006, §1.6 and §2.8.

The matrix-entry construction and product bound follow Ralf Stephan's CC0 development in
[rwst/lean-code](https://github.com/rwst/lean-code), file
`ForMathlib/NumberTheory/HeightTuple.lean` at commit
`2eadabb0e181b894a4c49fb38b7e45daf6214b25`.
The proofs here reduce to Mathlib's tuple-height bounds by Michael Stoll,
`Height.mulHeight_linearMap_apply_le` and `Height.mulHeight_mul_le`.
-/

public section

open Height

namespace Matrix

section Relative

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

section Defs

variable {m n m' n' : Type*}

/-- The multiplicative entry height of a matrix: the projective multiplicative height of the
finite tuple of its entries, indexed by pairs of a row and a column. The construction uses a
finite enumeration; `mulHeight_def` identifies it with the entry tuple independently of that
enumeration. -/
noncomputable def mulHeight [Finite m] [Finite n] (A : Matrix m n K) : ℝ :=
  letI := Fintype.ofFinite (m × n)
  Height.mulHeight ((fun q : m × n ↦ A q.1 q.2) ∘ (Fintype.equivFin (m × n)).symm)

/-- The logarithmic entry height of a matrix, the logarithm of `Matrix.mulHeight`. -/
noncomputable def logHeight [Finite m] [Finite n] (A : Matrix m n K) : ℝ := Real.log A.mulHeight

variable [Finite m] [Finite n]

/-- The finite enumeration in `Matrix.mulHeight` gives the projective height of the original
entry tuple, so its value is independent of that enumeration. -/
theorem mulHeight_def (A : Matrix m n K) :
    A.mulHeight = Height.mulHeight fun q : m × n ↦ A q.1 q.2 := by
  dsimp [mulHeight]
  exact Height.mulHeight_comp_equiv _ _

theorem logHeight_eq_log_mulHeight (A : Matrix m n K) : A.logHeight = Real.log A.mulHeight :=
  (rfl)

/-- The logarithmic entry height is the logarithmic height of the tuple of entries. -/
theorem logHeight_def (A : Matrix m n K) :
    A.logHeight = Height.logHeight fun q : m × n ↦ A q.1 q.2 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_def, Height.logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_zero : (0 : Matrix m n K).mulHeight = 1 :=
  by simpa only [mulHeight_def, Matrix.zero_apply, Pi.zero_def, Pi.zero_apply] using
    (Height.mulHeight_zero : Height.mulHeight (0 : m × n → K) = 1)

@[simp]
theorem logHeight_zero : (0 : Matrix m n K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

@[simp]
theorem mulHeight_neg (A : Matrix m n K) : (-A).mulHeight = A.mulHeight :=
  by simpa only [mulHeight_def, Matrix.neg_apply, Pi.neg_def, Pi.neg_apply] using
    Height.mulHeight_neg (fun q : m × n ↦ A q.1 q.2)

@[simp]
theorem logHeight_neg (A : Matrix m n K) : (-A).logHeight = A.logHeight := by
  simp [logHeight_eq_log_mulHeight]

/-- The entry height does not change under reindexing the rows and the columns along
equivalences, in particular under `Matrix.reindex`. -/
@[simp]
theorem mulHeight_submatrix_equiv [Finite m'] [Finite n'] (A : Matrix m n K)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).mulHeight = A.mulHeight :=
  by simpa only [mulHeight_def, submatrix_apply, Function.comp_def,
      Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd] using
    mulHeight_comp_equiv (e₁.prodCongr e₂) (fun q : m × n ↦ A q.1 q.2)

/-- Reindexing rows and columns by equivalences preserves logarithmic entry height. -/
@[simp]
theorem logHeight_submatrix_equiv [Finite m'] [Finite n'] (A : Matrix m n K)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).logHeight = A.logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_submatrix_equiv, logHeight_eq_log_mulHeight]

/-- The entry height does not change under transposition. -/
@[simp]
theorem mulHeight_transpose (A : Matrix m n K) : Aᵀ.mulHeight = A.mulHeight :=
  by simpa only [mulHeight_def, transpose_apply, Function.comp_def,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using
    mulHeight_comp_equiv (Equiv.prodComm n m) (fun q : m × n ↦ A q.1 q.2)

/-- Transposition preserves logarithmic entry height. -/
@[simp]
theorem logHeight_transpose (A : Matrix m n K) : Aᵀ.logHeight = A.logHeight := by
  simp [logHeight_eq_log_mulHeight]

/-- A matrix with at most one entry, including every matrix with an empty dimension, has
entry height one. -/
@[simp]
theorem mulHeight_eq_one_of_subsingleton [Subsingleton (m × n)] (A : Matrix m n K) :
    A.mulHeight = 1 :=
  by simpa only [mulHeight_def] using
    Height.mulHeight_eq_one_of_subsingleton (fun q : m × n ↦ A q.1 q.2)

@[simp]
theorem logHeight_eq_zero_of_subsingleton [Subsingleton (m × n)]
    (A : Matrix m n K) : A.logHeight = 0 :=
  by simpa only [logHeight_def] using
    Height.logHeight_eq_zero_of_subsingleton (fun q : m × n ↦ A q.1 q.2)

theorem one_le_mulHeight (A : Matrix m n K) : 1 ≤ A.mulHeight :=
  by simpa only [mulHeight_def] using
    Height.one_le_mulHeight (fun q : m × n ↦ A q.1 q.2)

theorem mulHeight_pos (A : Matrix m n K) : 0 < A.mulHeight :=
  by simpa only [mulHeight_def] using
    Height.mulHeight_pos (fun q : m × n ↦ A q.1 q.2)

theorem mulHeight_ne_zero (A : Matrix m n K) : A.mulHeight ≠ 0 :=
  by simpa only [mulHeight_def] using
    Height.mulHeight_ne_zero (fun q : m × n ↦ A q.1 q.2)

theorem logHeight_nonneg (A : Matrix m n K) : 0 ≤ A.logHeight :=
  Real.log_nonneg A.one_le_mulHeight

/-- Entry heights are projective: scaling by a nonzero constant does not change them. -/
@[simp]
theorem mulHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) :
    (c • A).mulHeight = A.mulHeight :=
  by simpa only [mulHeight_def, Matrix.smul_apply, Pi.smul_def, Pi.smul_apply] using
    mulHeight_smul_eq_mulHeight (fun q : m × n ↦ A q.1 q.2) hc

/-- Multiplication by a nonzero scalar preserves logarithmic entry height. -/
@[simp]
theorem logHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) :
    (c • A).logHeight = A.logHeight := by
  simp [logHeight_eq_log_mulHeight, hc]

end Defs

/-- The projective entry height `A.mulHeight` is at most the product of the scalar heights
`Height.mulHeight₁ (A i j)` of the entries. -/
theorem mulHeight_le_prod_mulHeight₁ {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) :
    A.mulHeight ≤ ∏ i, ∏ j, Height.mulHeight₁ (A i j) := by
  rw [mulHeight_def, ← Fintype.prod_prod_type' (fun i j ↦ Height.mulHeight₁ (A i j))]
  exact Height.mulHeight_le_prod_mulHeight₁ _

/-- The projective logarithmic entry height `A.logHeight` is at most the sum of the scalar
logarithmic heights `Height.logHeight₁ (A i j)` of the entries. -/
theorem logHeight_le_sum_logHeight₁ {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) :
    A.logHeight ≤ ∑ i, ∑ j, Height.logHeight₁ (A i j) := by
  rw [logHeight_def, ← Fintype.sum_prod_type' (fun i j ↦ Height.logHeight₁ (A i j))]
  exact Height.logHeight_le_sum_logHeight₁ _

/-- The identity matrix has entry height one: its nonzero entries all equal `1`. -/
@[simp]
theorem mulHeight_one {n : Type*} [Finite n] [DecidableEq n] :
    (1 : Matrix n n K).mulHeight = 1 := by
  rw [mulHeight_def, Height.mulHeight_eq_mulHeight_restrict_support]
  convert Height.mulHeight_one with q
  obtain ⟨⟨i, j⟩, hq⟩ := q
  simp only [Function.mem_support, Matrix.one_apply] at hq
  simpa [Matrix.one_apply] using hq

@[simp]
theorem logHeight_one {n : Type*} [Finite n] [DecidableEq n] :
    (1 : Matrix n n K).logHeight = 0 := by
  simp [logHeight_eq_log_mulHeight]

section SubmatrixLe

variable {m n m' n' : Type*} [Finite m] [Finite n]

/-- The entry height of a submatrix is at most the entry height of the matrix. Rows and columns
may be repeated or omitted. -/
theorem mulHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : (A.submatrix f g).mulHeight ≤ A.mulHeight :=
  by simpa only [mulHeight_def, submatrix_apply, Function.comp_def,
      Prod.map_fst, Prod.map_snd] using
    mulHeight_comp_le (Prod.map f g) (fun q : m × n ↦ A q.1 q.2)

/-- Passing to a submatrix does not increase logarithmic entry height. -/
theorem logHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : (A.submatrix f g).logHeight ≤ A.logHeight :=
  Real.log_le_log (mulHeight_pos _) (A.mulHeight_submatrix_le f g)

end SubmatrixLe

end Relative

/-! ### Products -/

section Products

/-- The entries of `A * B` are the values at the all-ones vector of the linear map with
coefficients `A i j * B j k`, the pointwise product of two subtuples of the entries of `A` and of
`B`. -/
private theorem mul_entries_eq_linearMap_apply {K m n p : Type*} [MulOneClass K] [AddCommMonoid K]
    [Fintype n] (A : Matrix m n K) (B : Matrix n p K) :
    (fun q : m × p ↦ (A * B) q.1 q.2) = fun q ↦ ∑ j,
      ((fun q : (m × p) × n ↦ A q.1.1 q.2) * fun q : (m × p) × n ↦ B q.2 q.1.2) (q, j) *
        (1 : n → K) j := by
  ext q
  simp [Matrix.mul_apply]

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {m n p : Type*}

/-- The pointwise product of the subtuples of the entries of `A` and of `B` appearing in
`mul_entries_eq_linearMap_apply` has height at most the product of the entry heights of `A` and
`B`. -/
private theorem mulHeight_mul_entries_le [Finite m] [Finite n] [Finite p] (A : Matrix m n K)
    (B : Matrix n p K) :
    Height.mulHeight ((fun q : (m × p) × n ↦ A q.1.1 q.2) * fun q : (m × p) × n ↦ B q.2 q.1.2) ≤
      A.mulHeight * B.mulHeight := by
  rw [mulHeight_def, mulHeight_def]
  exact (Height.mulHeight_mul_le _ _).trans <| mul_le_mul
    (mulHeight_comp_le (fun q : (m × p) × n ↦ (q.1.1, q.2)) fun q : m × n ↦ A q.1 q.2)
    (mulHeight_comp_le (fun q : (m × p) × n ↦ (q.2, q.1.2)) fun q : n × p ↦ B q.1 q.2)
    (Height.mulHeight_pos _).le (Height.mulHeight_pos _).le

/-- **The entry height of a matrix product.** For a nonempty inner index type `n`, the entry
height of `A * B` is at most `(#n) ^ totalWeight K` times the product of the entry heights of `A`
and `B`. -/
theorem mulHeight_mul_le [Finite m] [Fintype n] [Nonempty n] [Finite p] (A : Matrix m n K)
    (B : Matrix n p K) :
    (A * B).mulHeight ≤ Nat.card n ^ totalWeight K * A.mulHeight * B.mulHeight := by
  have hpos : 0 ≤ (Nat.card n : ℝ) ^ totalWeight K := by positivity
  let x : (m × p) × n → K := fun q ↦ A q.1.1 q.2
  let y : (m × p) × n → K := fun q ↦ B q.2 q.1.2
  have hc : Height.mulHeight (x * y) ≤ A.mulHeight * B.mulHeight := mulHeight_mul_entries_le A B
  calc (A * B).mulHeight
      ≤ Nat.card n ^ totalWeight K * Height.mulHeight (x * y) * Height.mulHeight (1 : n → K) := by
        rw [mulHeight_def, mul_entries_eq_linearMap_apply]
        exact mulHeight_linearMap_apply_le (x * y) 1
    _ ≤ Nat.card n ^ totalWeight K * A.mulHeight * B.mulHeight := by
        rw [Height.mulHeight_one, mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left hc hpos

/-- The logarithmic form of `Matrix.mulHeight_mul_le`. It needs no nonemptiness hypothesis,
because `Real.log 0 = 0`. -/
theorem logHeight_mul_le [Finite m] [Fintype n] [Finite p] (A : Matrix m n K) (B : Matrix n p K) :
    (A * B).logHeight ≤ totalWeight K * Real.log (Nat.card n) + A.logHeight + B.logHeight := by
  let x : (m × p) × n → K := fun q ↦ A q.1.1 q.2
  let y : (m × p) × n → K := fun q ↦ B q.2 q.1.2
  have hc : Height.logHeight (x * y) ≤ A.logHeight + B.logHeight := by
    rw [logHeight_def, logHeight_def]
    exact (Height.logHeight_mul_le x y).trans <| add_le_add
      (Height.logHeight_comp_le (fun q : (m × p) × n ↦ (q.1.1, q.2))
        fun q : m × n ↦ A q.1 q.2)
      (Height.logHeight_comp_le (fun q : (m × p) × n ↦ (q.2, q.1.2))
        fun q : n × p ↦ B q.1 q.2)
  calc (A * B).logHeight
      ≤ totalWeight K * Real.log (Nat.card n) + Height.logHeight (x * y) +
          Height.logHeight (1 : n → K) := by
        rw [logHeight_def, mul_entries_eq_linearMap_apply]
        exact logHeight_linearMap_apply_le (x * y) 1
    _ ≤ totalWeight K * Real.log (Nat.card n) + A.logHeight + B.logHeight := by
        rw [Height.logHeight_one, add_zero, add_assoc]
        exact add_le_add le_rfl hc

/-- **The height of a matrix-vector product.** The logarithmic height of `A *ᵥ x` is at most the
sum of the logarithmic entry height of `A` and the logarithmic height of `x`, up to
`totalWeight K * log #n`. This is `Height.logHeight_linearMap_apply_le` for the linear map with
matrix `A`. -/
theorem logHeight_mulVec_le [Finite m] [Fintype n] (A : Matrix m n K) (x : n → K) :
    Height.logHeight (A *ᵥ x) ≤
      totalWeight K * Real.log (Nat.card n) + A.logHeight + Height.logHeight x := by
  have h : A *ᵥ x = fun i ↦ ∑ j, (fun q : m × n ↦ A q.1 q.2) (i, j) * x j := by
    ext i
    simp [mulVec, dotProduct]
  rw [h, logHeight_def]
  exact logHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

/-- **The height of a matrix-vector product, from below.** If `B * A = 1`, then `x ↦ A *ᵥ x`
lowers logarithmic height by at most `totalWeight K * log #m + B.logHeight`. -/
theorem logHeight_le_logHeight_mulVec_add [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n K} {B : Matrix n m K} (hBA : B * A = 1) (x : n → K) :
    Height.logHeight x ≤
      Height.logHeight (A *ᵥ x) + (totalWeight K * Real.log (Nat.card m) + B.logHeight) := by
  have h := logHeight_mulVec_le B (A *ᵥ x)
  rw [mulVec_mulVec, hBA, one_mulVec] at h
  linarith

/-- **Linear coordinate changes move heights boundedly.** If `B * A = 1`, then `x ↦ A *ᵥ x`
changes logarithmic height by at most the larger of `totalWeight K * log #n + A.logHeight` and
`totalWeight K * log #m + B.logHeight`. The bound depends on `A` and `B` only through their entry
heights, which over a number field scale with the degree of a field extension, as `totalWeight`
does. -/
theorem abs_logHeight_mulVec_sub_le [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n K} {B : Matrix n m K} (hBA : B * A = 1) (x : n → K) :
    |Height.logHeight (A *ᵥ x) - Height.logHeight x| ≤
      max (totalWeight K * Real.log (Nat.card n) + A.logHeight)
        (totalWeight K * Real.log (Nat.card m) + B.logHeight) := by
  rw [abs_sub_le_iff]
  exact ⟨le_max_of_le_left (by linarith [logHeight_mulVec_le A x]),
    le_max_of_le_right (by linarith [logHeight_le_logHeight_mulVec_add hBA x])⟩

end Products

/-! ### Absolute entry heights -/

section Absolute

variable {m n : Type*} [Finite m] [Finite n] {F : Type*} [Field F] [CharZero F]

/-- The absolute multiplicative entry height of a matrix in characteristic zero. It is the
absolute projective height of the entry tuple, with value one when some entry is transcendental.
Over number fields, `absMulHeight_eq_rpow` computes it as a degree root of the relative height. -/
noncomputable def absMulHeight (A : Matrix m n F) : ℝ :=
  TauCeti.absoluteProjectiveTupleHeight fun q : m × n ↦ A q.1 q.2

/-- The absolute logarithmic entry height, the logarithm of `Matrix.absMulHeight`. -/
noncomputable def absLogHeight (A : Matrix m n F) : ℝ := Real.log A.absMulHeight

/-- Absolute logarithmic entry height is the logarithm of absolute multiplicative entry height. -/
theorem absLogHeight_eq_log_absMulHeight (A : Matrix m n F) :
    A.absLogHeight = Real.log A.absMulHeight := (rfl)

/-- The zero matrix has absolute multiplicative entry height one. -/
@[simp]
theorem absMulHeight_zero : (0 : Matrix m n F).absMulHeight = 1 := by
  simpa only [absMulHeight, Matrix.zero_apply, Pi.zero_def, Pi.zero_apply] using
    (TauCeti.absoluteProjectiveTupleHeight_zero :
      TauCeti.absoluteProjectiveTupleHeight (0 : m × n → F) = 1)

/-- The zero matrix has absolute logarithmic entry height zero. -/
@[simp]
theorem absLogHeight_zero : (0 : Matrix m n F).absLogHeight = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]

/-- Absolute multiplicative entry height is at least one. -/
theorem one_le_absMulHeight (A : Matrix m n F) : 1 ≤ A.absMulHeight :=
  TauCeti.one_le_absoluteProjectiveTupleHeight _

/-- Absolute multiplicative entry height is positive. -/
theorem absMulHeight_pos (A : Matrix m n F) : 0 < A.absMulHeight :=
  TauCeti.absoluteProjectiveTupleHeight_pos _

/-- Absolute logarithmic entry height is nonnegative. -/
theorem absLogHeight_nonneg (A : Matrix m n F) : 0 ≤ A.absLogHeight :=
  Real.log_nonneg A.one_le_absMulHeight

/-- A nonzero algebraic scalar preserves absolute multiplicative entry height. -/
@[simp]
theorem absMulHeight_smul (A : Matrix m n F) {c : F} (hc : c ≠ 0)
    (hcalg : IsAlgebraic ℚ c) : (c • A).absMulHeight = A.absMulHeight := by
  simpa only [absMulHeight, Matrix.smul_apply, Pi.smul_def] using
    TauCeti.absoluteProjectiveTupleHeight_smul (fun q : m × n ↦ A q.1 q.2) hc hcalg

/-- A nonzero algebraic scalar preserves absolute logarithmic entry height. -/
@[simp]
theorem absLogHeight_smul (A : Matrix m n F) {c : F} (hc : c ≠ 0)
    (hcalg : IsAlgebraic ℚ c) : (c • A).absLogHeight = A.absLogHeight := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_smul A hc hcalg]

end Absolute

section AbsoluteSubmatrixEquiv

variable {m n m' n' : Type*} [Finite m] [Finite n] {F : Type*} [Field F] [CharZero F]

/-- Equivalence reindexing preserves absolute multiplicative entry height. -/
@[simp]
theorem absMulHeight_submatrix_equiv [Finite m'] [Finite n'] (A : Matrix m n F)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).absMulHeight = A.absMulHeight := by
  simpa only [absMulHeight, submatrix_apply, Function.comp_def,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd] using
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv (e₁.prodCongr e₂)
      (fun q : m × n ↦ A q.1 q.2)

/-- Equivalence reindexing preserves absolute logarithmic entry height. -/
@[simp]
theorem absLogHeight_submatrix_equiv [Finite m'] [Finite n'] (A : Matrix m n F)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).absLogHeight = A.absLogHeight := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_submatrix_equiv]

end AbsoluteSubmatrixEquiv

section AbsoluteTranspose

variable {m n : Type*} [Finite m] [Finite n] {F : Type*} [Field F] [CharZero F]

/-- Transposition preserves absolute multiplicative entry height. -/
@[simp]
theorem absMulHeight_transpose (A : Matrix m n F) : Aᵀ.absMulHeight = A.absMulHeight := by
  simpa only [absMulHeight, transpose_apply, Function.comp_def,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv (Equiv.prodComm n m)
      (fun q : m × n ↦ A q.1 q.2)

/-- Transposition preserves absolute logarithmic entry height. -/
@[simp]
theorem absLogHeight_transpose (A : Matrix m n F) : Aᵀ.absLogHeight = A.absLogHeight := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_transpose]

end AbsoluteTranspose

section AbsoluteSubmatrixLe

variable {m n m' n' : Type*} [Finite m] [Finite n] {F : Type*} [Field F] [CharZero F]

/-- Taking a submatrix does not increase absolute multiplicative entry height when all entries
are algebraic. The hypothesis excludes the transcendental junk-height branch. -/
theorem absMulHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n F)
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).absMulHeight ≤ A.absMulHeight := by
  simpa only [absMulHeight, submatrix_apply, Function.comp_def] using
    TauCeti.absoluteProjectiveTupleHeight_comp_le (fun q : m × n ↦ hA q.1 q.2)
      (fun q : m' × n' ↦ (f q.1, g q.2))

/-- Taking a submatrix of an algebraic-entry matrix does not increase absolute logarithmic
entry height. -/
theorem absLogHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n F)
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).absLogHeight ≤ A.absLogHeight :=
  Real.log_le_log (absMulHeight_pos _) (A.absMulHeight_submatrix_le hA f g)

end AbsoluteSubmatrixLe

section AbsoluteRowProducts

open TauCeti

/-- For a matrix with algebraic entries, the absolute affine logarithmic height of a tuple of
products formed by selecting one entry per row is at most the sum of the scalar heights of
all its entries. -/
theorem absoluteLogHeightAff_prod_apply_le {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [Field F] [CharZero F] {k : ℕ} (A : Matrix ι κ F) (hA : ∀ i j, IsAlgebraic ℚ (A i j))
    (select : Fin k → ι → κ) :
    absoluteLogHeightAff (fun j ↦ ∏ i, A i (select j i)) ≤ ∑ i, scalarSumHeight (A i) := by
  obtain ⟨K, _, a, ha⟩ := exists_numberField_comp (x := Function.uncurry A)
    (fun ij ↦ hA ij.1 ij.2)
  let B : ι → κ → K := Function.curry a
  have hB (i : ι) : A i = algebraMap K F ∘ B i :=
    funext fun j ↦ (congrFun ha (i, j)).symm
  have hprod : (fun j ↦ ∏ i, A i (select j i)) =
      algebraMap K F ∘ (fun j ↦ ∏ i, B i (select j i)) := by
    funext j
    simp [hB]
  rw [hprod, absoluteLogHeightAff_comp, absoluteLogHeightAff_eq]
  simp only [hB, scalarSumHeight_comp, scalarSumHeight_eq_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let rows (i : ι) (j : Option κ) : K := j.elim 1 (B i)
  let selectWithOne (j : Fin (k + 1)) (i : ι) : Option κ :=
    Fin.cases none (fun l ↦ some (select l i)) j
  have hrows (i : ι) : rows i ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
  have hselect : (Fin.cons 1 (fun j ↦ ∏ i, B i (select j i)) : Fin (k + 1) → K) =
      (fun J : ι → Option κ ↦ ∏ i, rows i (J i)) ∘ selectWithOne := by
    ext j
    cases j using Fin.cases <;> simp [rows, selectWithOne]
  rw [hselect]
  apply (logHeight_comp_le _ _).trans
  rw [logHeight_fun_prod_eq hrows]
  refine Finset.sum_le_sum fun i _ ↦ (Height.logHeight_le_sum_logHeight₁ (rows i)).trans_eq ?_
  simp [rows, Fintype.sum_option]

end AbsoluteRowProducts

section AbsoluteBasic

variable {m n : Type*} [Finite m] [Finite n] {F : Type*} [Field F] [CharZero F]

/-- Absolute multiplicative entry height is the absolute projective height of the entry tuple. -/
theorem absMulHeight_def (A : Matrix m n F) :
    A.absMulHeight = TauCeti.absoluteProjectiveTupleHeight (fun q : m × n ↦ A q.1 q.2) := (rfl)

/-- Absolute logarithmic entry height is the logarithm of the absolute entry-tuple height. -/
theorem absLogHeight_def (A : Matrix m n F) :
    A.absLogHeight = Real.log (TauCeti.absoluteProjectiveTupleHeight
      (fun q : m × n ↦ A q.1 q.2)) := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_def]

/-- Negation preserves absolute multiplicative entry height. -/
@[simp]
theorem absMulHeight_neg (A : Matrix m n F) : (-A).absMulHeight = A.absMulHeight := by
  simpa only [neg_one_smul] using
    absMulHeight_smul A (neg_ne_zero.mpr one_ne_zero) (isAlgebraic_one.neg)

/-- Negation preserves absolute logarithmic entry height. -/
@[simp]
theorem absLogHeight_neg (A : Matrix m n F) : (-A).absLogHeight = A.absLogHeight := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_neg]

/-- A matrix with at most one entry has absolute multiplicative entry height one. -/
@[simp]
theorem absMulHeight_eq_one_of_subsingleton [Subsingleton (m × n)] (A : Matrix m n F) :
    A.absMulHeight = 1 :=
  TauCeti.absoluteProjectiveTupleHeight_eq_one_of_subsingleton _

/-- A matrix with at most one entry has absolute logarithmic entry height zero. -/
@[simp]
theorem absLogHeight_eq_zero_of_subsingleton [Subsingleton (m × n)] (A : Matrix m n F) :
    A.absLogHeight = 0 := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_eq_one_of_subsingleton, Real.log_one]

end AbsoluteBasic

section AbsoluteMap

variable {m n : Type*} [Finite m] [Finite n]
  {F F' : Type*} [Field F] [CharZero F] [Field F'] [CharZero F']

/-- Absolute multiplicative entry height is invariant under field embeddings. -/
@[simp]
theorem absMulHeight_map (f : F →+* F') (A : Matrix m n F) :
    (A.map f).absMulHeight = A.absMulHeight := by
  simpa only [absMulHeight, map_apply, Function.comp_def] using
    TauCeti.absoluteProjectiveTupleHeight_comp f (fun q : m × n ↦ A q.1 q.2)

/-- Absolute logarithmic entry height is invariant under field embeddings. -/
@[simp]
theorem absLogHeight_map (f : F →+* F') (A : Matrix m n F) :
    (A.map f).absLogHeight = A.absLogHeight := by
  rw [absLogHeight, absMulHeight_map, absLogHeight]

end AbsoluteMap

section AbsoluteOne

variable {n : Type*} [Finite n] {F : Type*} [Field F] [CharZero F] [DecidableEq n]

/-- The identity matrix has absolute multiplicative entry height one. -/
@[simp]
theorem absMulHeight_one : (1 : Matrix n n F).absMulHeight = 1 := by
  have h : (1 : Matrix n n F) = (1 : Matrix n n ℚ).map (algebraMap ℚ F) := by simp
  rw [h, absMulHeight_map, absMulHeight, TauCeti.absoluteProjectiveTupleHeight_eq,
    ← mulHeight_def, mulHeight_one, Real.one_rpow]

/-- The identity matrix has absolute logarithmic entry height zero. -/
@[simp]
theorem absLogHeight_one : (1 : Matrix n n F).absLogHeight = 0 := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_one, Real.log_one]

end AbsoluteOne

/-! ### Extensions of number fields -/

section NumberField

variable {m n : Type*} [Finite m] [Finite n]
  {F L : Type*} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

/-- In a number field, absolute multiplicative entry height is the degree root of the
relative entry height. -/
theorem absMulHeight_eq_rpow (A : Matrix m n F) :
    A.absMulHeight = A.mulHeight ^ (Module.finrank ℚ F : ℝ)⁻¹ := by
  rw [absMulHeight, TauCeti.absoluteProjectiveTupleHeight_eq, mulHeight_def]

/-- In a number field, absolute logarithmic entry height is relative logarithmic entry height
divided by the degree over the rationals. -/
theorem absLogHeight_eq_div (A : Matrix m n F) :
    A.absLogHeight = A.logHeight / Module.finrank ℚ F := by
  rw [absLogHeight, absMulHeight_eq_rpow, Real.log_rpow A.mulHeight_pos,
    logHeight_eq_log_mulHeight, inv_mul_eq_div]

/-- **Entry heights in an extension.** For an extension of number fields `L / F`, the entry
height of a matrix over `F`, computed over `L`, is its entry height over `F` raised to the degree
`[L : F]`. -/
@[simp]
theorem mulHeight_map_algebraMap (A : Matrix m n F) :
    (A.map (algebraMap F L)).mulHeight = A.mulHeight ^ Module.finrank F L :=
  by simpa only [mulHeight_def, map_apply, Function.comp_def] using
    NumberField.mulHeight_algebraMap (fun q : m × n ↦ A q.1 q.2)

/-- In a number-field extension, logarithmic entry height is multiplied by the relative degree. -/
@[simp]
theorem logHeight_map_algebraMap (A : Matrix m n F) :
    (A.map (algebraMap F L)).logHeight = Module.finrank F L * A.logHeight := by
  rw [logHeight_eq_log_mulHeight, mulHeight_map_algebraMap, Real.log_pow,
    logHeight_eq_log_mulHeight]

end NumberField

/-! ### Integer matrices over `ℚ` -/

section IntCast

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Over `ℚ`, the entry height of an integer matrix with coprime entries is the largest absolute
value of its entries. -/
theorem mulHeight_map_intCast_eq {A : Matrix m n ℤ}
    (hA : Finset.univ.gcd (fun q : m × n ↦ A q.1 q.2) = 1) :
    (A.map ((↑) : ℤ → ℚ)).mulHeight = ((⨆ q : m × n, |A q.1 q.2| : ℤ) : ℝ) := by
  -- The greatest common divisor of an empty tuple is `0`, so there is an entry.
  have : Nonempty (m × n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hA
  have hcomp : (fun q : m × n ↦ A.map ((↑) : ℤ → ℚ) q.1 q.2) =
      ((↑) : ℤ → ℚ) ∘ fun q ↦ A q.1 q.2 :=
    funext fun q ↦ map_apply ..
  rw [mulHeight_def, hcomp, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hA]

/-- Over `ℚ`, the logarithmic entry height of an integer matrix with coprime entries is the
logarithm of the largest absolute value of its entries. -/
theorem logHeight_map_intCast_eq {A : Matrix m n ℤ}
    (hA : Finset.univ.gcd (fun q : m × n ↦ A q.1 q.2) = 1) :
    (A.map ((↑) : ℤ → ℚ)).logHeight = Real.log ((⨆ q : m × n, |A q.1 q.2| : ℤ) : ℝ) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_map_intCast_eq hA]

end IntCast

/-! ### Completing a vector to an invertible matrix -/

section RowCompletion

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The product of two matrices that differ from the identity in the row `j` only. -/
private theorem updateRow_one_mul_updateRow_one {j : n} {ξ η : n → K}
    (h : ξ + ξ j • (η - Pi.single j 1) = Pi.single j 1) :
    (1 : Matrix n n K).updateRow j ξ * (1 : Matrix n n K).updateRow j η = 1 := by
  have h1 (a : n → K) : (1 : Matrix n n K).updateRow j a =
      1 + vecMulVec (Pi.single j 1) (a - Pi.single j 1) := by
    ext k l
    rcases eq_or_ne k j with rfl | hk
    · simp [vecMulVec_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [vecMulVec_apply, hk]
  have h2 : ξ ᵥ* (1 : Matrix n n K).updateRow j η = Pi.single j 1 := by
    rw [h1, vecMul_add, vecMul_one, vecMul_vecMulVec, dotProduct_single_one, h]
  rw [updateRow_mul, h2, one_mul, updateRow_idem, h1, sub_self, vecMulVec_zero, add_zero]

/-- **Completing a row with controlled height.** A nonzero vector `ξ` is the `i`-th row of an
invertible matrix `γ` such that every entry of `γ` and of `γ⁻¹` has height at most the square of the
affine height of `ξ`. -/
theorem GeneralLinearGroup.exists_row_eq_mulHeight₁_entriesAndInv_le [AdmissibleAbsValues K]
    {ξ : n → K} (hξ : ξ ≠ 0) (i : n) :
    ∃ γ : GL n K, γ.val.row i = ξ ∧ ∀ s, mulHeight₁ (γ.entriesAndInv s) ≤ mulHeightAff ξ ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
  rw [Pi.zero_apply] at hj
  let σ : n ≃ n := Equiv.swap i j
  -- the identity matrix with row `j` replaced by `ξ`, and its inverse, before permuting the rows
  let η (l : n) : K := if l = j then (ξ j)⁻¹ else -((ξ j)⁻¹ * ξ l)
  have hmul : (1 : Matrix n n K).updateRow j ξ * (1 : Matrix n n K).updateRow j η = 1 :=
    updateRow_one_mul_updateRow_one <| by
      ext l
      rcases eq_or_ne l j with rfl | h
      · simp [η, hj, mul_sub]
      · simp [η, h, hj]
  have hH := one_le_mulHeightAff ξ
  have hent (k : n) : mulHeight₁ (ξ k) ≤ mulHeightAff ξ := mulHeight₁_le_mulHeightAff ξ k
  have hent2 (k : n) : mulHeight₁ (ξ k) ≤ mulHeightAff ξ ^ 2 :=
    (hent k).trans (le_self_pow₀ hH two_ne_zero)
  have h01 (k l : n) : mulHeight₁ ((1 : Matrix n n K) k l) ≤ mulHeightAff ξ ^ 2 := by
    rcases eq_or_ne k l with rfl | h <;> simp [*, one_le_pow₀]
  have hmul' : ((1 : Matrix n n K).updateRow j ξ).submatrix σ id *
      ((1 : Matrix n n K).updateRow j η).submatrix id σ = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hmul, submatrix_one_equiv]
  refine ⟨⟨_, _, hmul', mul_eq_one_comm.1 hmul'⟩, ?_, ?_⟩
  · ext l
    simp [Matrix.row_apply, σ]
  · rintro (⟨k, l⟩ | ⟨k, l⟩)
    · rw [GeneralLinearGroup.entriesAndInv_inl]
      simp only [submatrix_apply, updateRow_apply]
      split_ifs
      exacts [hent2 _, h01 _ _]
    · rw [GeneralLinearGroup.entriesAndInv_inr]
      simp only [Units.inv_mk, submatrix_apply, updateRow_apply, η]
      split_ifs
      · rw [mulHeight₁_inv]
        exact hent2 _
      · rw [mulHeight₁_neg, sq]
        refine (mulHeight₁_mul_le _ _).trans ?_
        rw [mulHeight₁_inv]
        exact mul_le_mul (hent _) (hent _) (mulHeight₁_nonneg _) (zero_le_one.trans hH)
      · exact h01 _ _

end RowCompletion

/-! ### Examples -/

-- A matrix with an empty index type is zero, so it has entry height one.
example (A : Matrix (Fin 0) (Fin 3) ℚ) : A.mulHeight = 1 := by
  rw [Subsingleton.elim A 0, mulHeight_zero]

-- Over an empty inner index type the product bound fails: `A * B = 0` has entry height one, while
-- `(#n) ^ totalWeight ℚ = 0 ^ 1 = 0`.
example (A : Matrix (Fin 1) (Fin 0) ℚ) (B : Matrix (Fin 0) (Fin 1) ℚ) :
    ¬ (A * B).mulHeight ≤ Nat.card (Fin 0) ^ totalWeight ℚ * A.mulHeight * B.mulHeight := by
  have hAB : A * B = 0 := by ext i k; simp [Matrix.mul_apply]
  simp [hAB, NumberField.totalWeight_eq_finrank]

-- The row `[1 2]` has entry height `2` over `ℚ`, and `2 ^ [L : ℚ]` over a number field `L`, for
-- instance `4` over `ℚ(i)`.
example (L : Type*) [Field L] [NumberField L] :
    (!![(1 : ℚ), 2].map (algebraMap ℚ L)).mulHeight = 2 ^ Module.finrank ℚ L := by
  have h : !![(1 : ℚ), 2] = !![(1 : ℤ), 2].map (↑) := by
    ext i j; fin_cases i; fin_cases j <;> simp
  have h2 : !![(1 : ℚ), 2].mulHeight = 2 := by
    rw [h, mulHeight_map_intCast_eq (by decide)]
    exact_mod_cast le_antisymm (ciSup_le (by decide))
      (le_ciSup_of_le (Finite.bddAbove_range _) (0, 1) (by decide))
  rw [mulHeight_map_algebraMap, h2]

/-- **The constant of `Matrix.mulHeight_mul_le` is attained.** Over `ℚ`, the matrices `[1 1]`
and `[[1, 0], [1, 1]]` have entry height `1`, and their product `[2 1]` has entry height
`2 = 2 ^ totalWeight ℚ`. -/
example : !![(1 : ℚ), 1].mulHeight = 1 ∧ !![(1 : ℚ), 0; 1, 1].mulHeight = 1 ∧
    (!![(1 : ℚ), 1] * !![(1 : ℚ), 0; 1, 1]).mulHeight =
      Nat.card (Fin 2) ^ totalWeight ℚ * !![(1 : ℚ), 1].mulHeight *
        !![(1 : ℚ), 0; 1, 1].mulHeight := by
  have hA : !![(1 : ℚ), 1].mulHeight = 1 := by
    have h : (fun q : Fin 1 × Fin 2 ↦ !![(1 : ℚ), 1] q.1 q.2) = 1 := by
      ext q; fin_cases q <;> simp
    rw [mulHeight_def, h, Height.mulHeight_one]
  have hB : !![(1 : ℚ), 0; 1, 1].mulHeight = 1 := by
    have h : !![(1 : ℚ), 0; 1, 1] = !![(1 : ℤ), 0; 1, 1].map (↑) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h, mulHeight_map_intCast_eq (by decide)]
    exact_mod_cast le_antisymm (ciSup_le (by decide))
      (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0) (by decide))
  have hAB : (!![(1 : ℚ), 1] * !![(1 : ℚ), 0; 1, 1]).mulHeight = 2 := by
    have h : !![(1 : ℚ), 1] * !![(1 : ℚ), 0; 1, 1] = !![(2 : ℤ), 1].map (↑) := by
      ext i j; fin_cases i; fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, mulHeight_map_intCast_eq (by decide)]
    exact_mod_cast le_antisymm (ciSup_le (by decide))
      (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0) (by decide))
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB, hAB]
  simp [NumberField.totalWeight_eq_finrank]

end Matrix
