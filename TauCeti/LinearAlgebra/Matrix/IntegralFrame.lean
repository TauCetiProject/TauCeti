/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.FixedColumns
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Integral frames

Let `O` be a subring of a ring `F`. An **integral frame** over `O` consists of matrices `K, I, L`
and `K^∨, I^∨, L^∨` such that `P = (K | I | L)` and `Q = (K^∨; I^∨; L^∨)` have entries in `O` and
`PQ = QP = 1`.

## Main definitions

* `TauCeti.IntegralFrame O m n p`: integral frames over `O`.
* `TauCeti.IntegralFrame.stdDatum`: the standard datum `x ↦ G(x (K | I))` on integral `x`.
* `TauCeti.IntegralFrame.toGL`: the matrix `P = (K | I | L)` as an element of `GL_κ(O)`, its rows
  and columns read through identifications of `κ` with `m` and with `p ⊕ (n ⊕ p)`.
* `TauCeti.IntegralFrame.transpose`: the transposed frame `(Qᵀ, Pᵀ)` over a commutative ring.
* `TauCeti.IntegralFrame.reindex`: the frame with its coordinates read along `σ : m ≃ m′`.

## Main results

* `TauCeti.IntegralFrame.dualK_mul_K`, ..., `TauCeti.IntegralFrame.dualL_mul_L`: the nine block
  relations; `TauCeti.IntegralFrame.mem_K`, ...: the six blocks are integral.
* `TauCeti.IntegralFrame.mem_iff_blocks`: `z` is integral exactly when `zK`, `zI`, `zL` are.
* `TauCeti.IntegralFrame.stdDatum_blocks`: the standard datum at `k K^∨ + w I^∨ + l L^∨` is
  `G (k | w)` if `k, w, l` are integral, and `0` otherwise.
* `TauCeti.IntegralFrame.stdDatum_reindex`: the standard datum in a reindexed frame.
* `TauCeti.IntegralFrame.det_fromRows_dualL_mul_det`, `TauCeti.IntegralFrame.exists_unit_eq_det`:
  over a commutative ring, `det (L^∨; x) det (L | K | I) = det (x (K | I))`, and `det (L | K | I)`
  is a unit of `O`; `TauCeti.IntegralFrame.exists_unit_eq_det_submatrix` for coordinates ordered
  by `σ : p ⊕ a ≃ m`.
* `TauCeti.IntegralFrame.toGL_map_mulVec`: `toGL` acts on a vector `u` as `P` on `u` read in the
  coordinates `p ⊕ (n ⊕ p)`.
* `TauCeti.IntegralFrame.inv_coe_toGL_apply`: over a commutative ring, the entries of the matrix
  inverse of `toGL` are those of `Q`.

## Attribution

`TauCeti.IntegralFrame`, `TauCeti.IntegralFrame.stdDatum` and their lemmas are adapted from
`New.Exchange.IntegralFrame` and `New.Exchange.IntegralFrame.stdDatum` and their lemmas in
`src/Lib/Weil/TameGaussSum.lean` and `src/Lib/Weil/MixedModel/Slices.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here `O` is any subring of any ring, and `G` takes values in any type with a zero.

`TauCeti.IntegralFrame.toGL` takes the role of `New.Exchange.frameMatrix` and
`New.Exchange.isPrimitiveMatrix_frameMatrix` in `src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from `grh-lean`), where the frame of one splitting along a line is turned into an
integral matrix with an integral inverse; here the frame becomes an invertible matrix over `O`
once its columns are identified with its rows.
-/

public section

open Matrix

namespace TauCeti

variable {F : Type*} [Ring F] (O : Subring F)

/-- An **integral frame** over the subring `O`: matrices `K, I, L` and `dualK, dualI, dualL` such
that `P = (K | I | L)` and `Q = (dualK; dualI; dualL)` have entries in `O` and are inverse to each
other. The blocks `K` and `L` have `p` columns and `I` has `n`. -/
structure IntegralFrame (m n p : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] where
  /-- The first block of columns of `P`. -/
  K : Matrix m p F
  /-- The middle block of columns of `P`. -/
  I : Matrix m n F
  /-- The last block of columns of `P`. -/
  L : Matrix m p F
  /-- The first block of rows of `Q`, dual to `K`. -/
  dualK : Matrix p m F
  /-- The middle block of rows of `Q`, dual to `I`. -/
  dualI : Matrix n m F
  /-- The last block of rows of `Q`, dual to `L`. -/
  dualL : Matrix p m F
  /-- `P = (K | I | L)` has entries in `O`. -/
  mem_P : ∀ i j, fromCols K (fromCols I L) i j ∈ O
  /-- `Q = (dualK; dualI; dualL)` has entries in `O`. -/
  mem_Q : ∀ i j, fromRows dualK (fromRows dualI dualL) i j ∈ O
  /-- `P Q = 1`. -/
  P_mul_Q : fromCols K (fromCols I L) * fromRows dualK (fromRows dualI dualL) = 1
  /-- `Q P = 1`. -/
  Q_mul_P : fromRows dualK (fromRows dualI dualL) * fromCols K (fromCols I L) = 1

namespace IntegralFrame

variable {O} {m n p a : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] (A : IntegralFrame O m n p)

attribute [simp] mem_P mem_Q P_mul_Q
@[simp] theorem mem_K (i : m) (j : p) : A.K i j ∈ O := A.mem_P i (.inl j)
@[simp] theorem mem_I (i : m) (j : n) : A.I i j ∈ O := A.mem_P i (.inr (.inl j))
@[simp] theorem mem_L (i : m) (j : p) : A.L i j ∈ O := A.mem_P i (.inr (.inr j))
@[simp] theorem mem_dualK (i : p) (j : m) : A.dualK i j ∈ O := A.mem_Q (.inl i) j
@[simp] theorem mem_dualI (i : n) (j : m) : A.dualI i j ∈ O := A.mem_Q (.inr (.inl i)) j
@[simp] theorem mem_dualL (i : p) (j : m) : A.dualL i j ∈ O := A.mem_Q (.inr (.inr i)) j

/-- The entry `(i, j)` of `Q P` is `1` if `i = j` and `0` otherwise. -/
private theorem QP_apply (i j : p ⊕ n ⊕ p) :
    (fromRows A.dualK (fromRows A.dualI A.dualL) * fromCols A.K (fromCols A.I A.L)) i j =
      if i = j then 1 else 0 := by
  rw [A.Q_mul_P, Matrix.one_apply]

@[simp] theorem dualK_mul_K : A.dualK * A.K = 1 :=
  ext fun i j ↦ by simpa [Matrix.one_apply] using A.QP_apply (.inl i) (.inl j)
@[simp] theorem dualI_mul_K : A.dualI * A.K = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inl i)) (.inl j)
@[simp] theorem dualL_mul_K : A.dualL * A.K = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inr i)) (.inl j)
@[simp] theorem dualK_mul_I : A.dualK * A.I = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inl i) (.inr (.inl j))
@[simp] theorem dualI_mul_I : A.dualI * A.I = 1 :=
  ext fun i j ↦ by simpa [Matrix.one_apply] using A.QP_apply (.inr (.inl i)) (.inr (.inl j))
@[simp] theorem dualL_mul_I : A.dualL * A.I = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inr i)) (.inr (.inl j))
@[simp] theorem dualK_mul_L : A.dualK * A.L = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inl i) (.inr (.inr j))
@[simp] theorem dualI_mul_L : A.dualI * A.L = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inl i)) (.inr (.inr j))
@[simp] theorem dualL_mul_L : A.dualL * A.L = 1 :=
  ext fun i j ↦ by simpa [Matrix.one_apply] using A.QP_apply (.inr (.inr i)) (.inr (.inr j))

/-- An integral frame is determined by `K`, `I` and `L`, since `Q` is the inverse of `P`. -/
@[ext] theorem ext {B : IntegralFrame O m n p} (hK : A.K = B.K) (hI : A.I = B.I) (hL : A.L = B.L) :
    A = B := by
  have h := congrArg (· * fromRows B.dualK (fromRows B.dualI B.dualL)) A.Q_mul_P
  simp only [hK, hI, hL, Matrix.mul_assoc, B.P_mul_Q, Matrix.mul_one, Matrix.one_mul,
    fromRows_ext_iff] at h
  cases A; cases B; simp_all

/-- `P Q = 1` in blocks: `K K^∨ + I I^∨ + L L^∨ = 1`. -/
@[simp] theorem K_mul_dualK_add_I_mul_dualI_add_L_mul_dualL :
    A.K * A.dualK + (A.I * A.dualI + A.L * A.dualL) = 1 := by
  simpa only [fromCols_mul_fromRows] using A.P_mul_Q

/-- A matrix is recovered from its blocks of coordinates: `z = zK K^∨ + zI I^∨ + zL L^∨`. -/
theorem mul_K_mul_dualK_add_mul_I_mul_dualI_add_mul_L_mul_dualL (z : Matrix a m F) :
    z * A.K * A.dualK + (z * A.I * A.dualI + z * A.L * A.dualL) = z := by
  simp [Matrix.mul_assoc, ← Matrix.mul_add]

/-- A matrix has entries in `O` exactly when its three blocks of coordinates `zK`, `zI`, `zL` in an
integral frame do. -/
theorem mem_iff_blocks (z : Matrix a m F) :
    (∀ i j, z i j ∈ O) ↔
      (∀ i j, (z * A.K) i j ∈ O) ∧ (∀ i j, (z * A.I) i j ∈ O) ∧ (∀ i j, (z * A.L) i j ∈ O) := by
  refine ⟨fun hz ↦ ⟨Matrix.mul_apply_mem hz A.mem_K, Matrix.mul_apply_mem hz A.mem_I,
    Matrix.mul_apply_mem hz A.mem_L⟩, fun ⟨hK, hI, hL⟩ i j ↦ ?_⟩
  rw [← A.mul_K_mul_dualK_add_mul_I_mul_dualI_add_mul_L_mul_dualL z]
  exact O.add_mem (Matrix.mul_apply_mem hK A.mem_dualK i j)
    (O.add_mem (Matrix.mul_apply_mem hI A.mem_dualI i j) (Matrix.mul_apply_mem hL A.mem_dualL i j))

/-- The **standard datum** of a function `G` on matrices with `p + n` columns: the function of an
`a × m` matrix `x` equal to `G (x (K | I))` if `x` has entries in `O` and `0` otherwise. -/
noncomputable def stdDatum {V : Type*} [Zero V] (G : Matrix a (p ⊕ n) F → V) (x : Matrix a m F) :
    V :=
  Set.indicator {y | ∀ i j, y i j ∈ O} (fun y ↦ G (y * fromCols A.K A.I)) x

open scoped Classical in
/-- The defining formula of the standard datum. -/
theorem stdDatum_apply {V : Type*} [Zero V] (G : Matrix a (p ⊕ n) F → V) (x : Matrix a m F) :
    A.stdDatum G x = if ∀ i j, x i j ∈ O then G (x * fromCols A.K A.I) else 0 := by
  simp only [stdDatum, Set.indicator_apply, Set.mem_ofPred_eq]

open scoped Classical in
/-- The standard datum of `G` at `k K^∨ + w I^∨ + l L^∨` is `G (k | w)` if `k`, `w`, `l` have
entries in `O`, and `0` otherwise. -/
theorem stdDatum_blocks {V : Type*} [Zero V] (G : Matrix a (p ⊕ n) F → V) (k l : Matrix a p F)
    (w : Matrix a n F) :
    A.stdDatum G (k * A.dualK + w * A.dualI + l * A.dualL) =
      if (∀ i j, k i j ∈ O) ∧ (∀ i j, w i j ∈ O) ∧ (∀ i j, l i j ∈ O) then G (fromCols k w)
      else 0 := by
  rw [stdDatum_apply, mul_fromCols]
  simp only [A.mem_iff_blocks]
  simp [Matrix.add_mul, Matrix.mul_assoc]

section Reindex

variable {m' : Type*} [Fintype m'] [DecidableEq m']

/-- The integral frame of `F^{m′}` obtained from one of `F^m` along `σ : m ≃ m′`, as
`Matrix.reindex` does: the rows of `K, I, L` and the columns of the dual blocks are read through
`σ⁻¹`. -/
def reindex (A : IntegralFrame O m n p) (σ : m ≃ m') : IntegralFrame O m' n p where
  K := A.K.submatrix σ.symm id
  I := A.I.submatrix σ.symm id
  L := A.L.submatrix σ.symm id
  dualK := A.dualK.submatrix id σ.symm
  dualI := A.dualI.submatrix id σ.symm
  dualL := A.dualL.submatrix id σ.symm
  mem_P i j := by rcases j with j | j | j <;> simp
  mem_Q i j := by rcases i with i | i | i <;> simp
  P_mul_Q := by
    simp [fromCols_mul_fromRows, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      ← submatrix_add, ← Pi.add_apply]
  Q_mul_P := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply]

@[simp] theorem reindex_K (A : IntegralFrame O m n p) (σ : m ≃ m') :
    (A.reindex σ).K = A.K.submatrix σ.symm id := (rfl)
@[simp] theorem reindex_I (A : IntegralFrame O m n p) (σ : m ≃ m') :
    (A.reindex σ).I = A.I.submatrix σ.symm id := (rfl)
@[simp] theorem reindex_L (A : IntegralFrame O m n p) (σ : m ≃ m') :
    (A.reindex σ).L = A.L.submatrix σ.symm id := (rfl)
@[simp] theorem reindex_dualK (A : IntegralFrame O m n p) (σ : m ≃ m') :
    (A.reindex σ).dualK = A.dualK.submatrix id σ.symm := (rfl)
@[simp] theorem reindex_dualI (A : IntegralFrame O m n p) (σ : m ≃ m') :
    (A.reindex σ).dualI = A.dualI.submatrix id σ.symm := (rfl)
@[simp] theorem reindex_dualL (A : IntegralFrame O m n p) (σ : m ≃ m') :
    (A.reindex σ).dualL = A.dualL.submatrix id σ.symm := (rfl)

/-- The standard datum of `G` in the reindexed frame, at `x` read through the same reindexing, is
the standard datum of `G` in the original frame at `x`. -/
@[simp]
theorem stdDatum_reindex (A : IntegralFrame O m n p) (σ : m ≃ m') {V : Type*} [Zero V]
    (G : Matrix a (p ⊕ n) F → V) (x : Matrix a m F) :
    (A.reindex σ).stdDatum G (x.submatrix id σ.symm) = A.stdDatum G x := by
  classical
  have h : (∀ i j, x.submatrix id σ.symm i j ∈ O) ↔ ∀ i j, x i j ∈ O := by
    simpa only [Set.mem_matrix, SetLike.mem_coe] using
      submatrix_mem_matrix_iff (S := (O : Set F)) Function.surjective_id σ.symm.surjective
  simp only [stdDatum_apply, h, reindex_K, reindex_I, mul_fromCols, submatrix_mul_equiv,
    submatrix_id_id]

/-- The matrix `(L | K | I)` of the reindexed frame, with the columns of `(K | I)` read through `e`,
is that of the original frame with its rows read through the reindexing. -/
theorem reindex_fromCols_L_K_I (A : IntegralFrame O m n p) (σ : m ≃ m') (e : a ≃ p ⊕ n) :
    fromCols (A.reindex σ).L ((fromCols (A.reindex σ).K (A.reindex σ).I).submatrix id e) =
      (fromCols A.L ((fromCols A.K A.I).submatrix id e)).submatrix σ.symm id := by
  ext i (j | j)
  · simp
  · rcases h : e j with k | k <;> simp [h]

end Reindex

section GeneralLinearGroup

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The matrix `P = (K | I | L)` of an integral frame as an invertible matrix over `O`, with its
rows read through `f : κ ≃ m` and its columns through `e : κ ≃ p ⊕ (n ⊕ p)`. Its inverse is
`Q = (K^∨; I^∨; L^∨)`, read in the same way. -/
def toGL (f : κ ≃ m) (e : κ ≃ p ⊕ (n ⊕ p)) : GL κ O where
  val := of fun i j ↦ ⟨fromCols A.K (fromCols A.I A.L) (f i) (e j), A.mem_P _ _⟩
  inv := of fun i j ↦ ⟨fromRows A.dualK (fromRows A.dualI A.dualL) (e i) (f j), A.mem_Q _ _⟩
  val_inv := by
    ext i j
    have h := congrFun (congrFun A.P_mul_Q (f i)) (f j)
    rw [Matrix.mul_apply, ← e.sum_comp] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, f.apply_eq_iff_eq, apply_ite,
      -Fintype.sum_sum_type] using h
  inv_val := by
    ext i j
    have h := congrFun (congrFun A.Q_mul_P (e i)) (e j)
    rw [Matrix.mul_apply, ← f.sum_comp] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq, apply_ite,
      -Fintype.sum_sum_type] using h

/-- The entries of `toGL` are those of `P = (K | I | L)`, with rows read through `f` and columns
through `e`. -/
@[simp]
theorem coe_toGL_apply (f : κ ≃ m) (e : κ ≃ p ⊕ (n ⊕ p)) (i j : κ) :
    ((A.toGL f e : Matrix κ κ O) i j : F) = fromCols A.K (fromCols A.I A.L) (f i) (e j) :=
  (rfl)

/-- The entries of the inverse of `toGL` are those of `Q = (K^∨; I^∨; L^∨)`, with rows read
through `e` and columns through `f`. -/
@[simp]
theorem coe_inv_toGL_apply (f : κ ≃ m) (e : κ ≃ p ⊕ (n ⊕ p)) (i j : κ) :
    ((↑(A.toGL f e)⁻¹ : Matrix κ κ O) i j : F) =
      fromRows A.dualK (fromRows A.dualI A.dualL) (e i) (f j) :=
  (rfl)

/-- `toGL` acts on a vector `u` as `P = (K | I | L)` on `u` read in the coordinates `e`:
`(V u)_i = (P (u ∘ e⁻¹))_{f i}`. -/
theorem toGL_map_mulVec (f : κ ≃ m) (e : κ ≃ p ⊕ (n ⊕ p)) (u : κ → F) (i : κ) :
    ((A.toGL f e : Matrix κ κ O).map O.subtype *ᵥ u) i =
      (fromCols A.K (fromCols A.I A.L) *ᵥ (u ∘ e.symm)) (f i) := by
  simp only [mulVec, dotProduct, map_apply, Subring.coe_subtype, coe_toGL_apply]
  exact (e.symm.sum_comp _).symm.trans (by simp)

end GeneralLinearGroup

section Transpose

variable {R : Type*} [CommRing R] {O : Subring R} {m n p : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] (A : IntegralFrame O m n p)

/-- The **transposed frame** of an integral frame `(P, Q)`: the frame `(Qᵀ, Pᵀ)`, with blocks
`(K^∨ᵀ | I^∨ᵀ | L^∨ᵀ)` and dual blocks `(Kᵀ; Iᵀ; Lᵀ)`. -/
def transpose : IntegralFrame O m n p where
  K := A.dualKᵀ
  I := A.dualIᵀ
  L := A.dualLᵀ
  dualK := A.Kᵀ
  dualI := A.Iᵀ
  dualL := A.Lᵀ
  mem_P i j := by
    rw [← transpose_fromRows, ← transpose_fromRows]
    exact A.mem_Q j i
  mem_Q i j := by
    rw [← transpose_fromCols, ← transpose_fromCols]
    exact A.mem_P j i
  P_mul_Q := by
    rw [← transpose_fromRows, ← transpose_fromRows, ← transpose_fromCols, ← transpose_fromCols,
      ← transpose_mul, A.P_mul_Q, transpose_one]
  Q_mul_P := by
    rw [← transpose_fromRows, ← transpose_fromRows, ← transpose_fromCols, ← transpose_fromCols,
      ← transpose_mul, A.Q_mul_P, transpose_one]

@[simp] theorem transpose_K : A.transpose.K = A.dualKᵀ := (rfl)
@[simp] theorem transpose_I : A.transpose.I = A.dualIᵀ := (rfl)
@[simp] theorem transpose_L : A.transpose.L = A.dualLᵀ := (rfl)
@[simp] theorem transpose_dualK : A.transpose.dualK = A.Kᵀ := (rfl)
@[simp] theorem transpose_dualI : A.transpose.dualI = A.Iᵀ := (rfl)
@[simp] theorem transpose_dualL : A.transpose.dualL = A.Lᵀ := (rfl)

/-- Transposing an integral frame twice gives it back. -/
@[simp] theorem transpose_transpose : A.transpose.transpose = A := by
  ext <;> simp

end Transpose

section Det

variable {R : Type*} [CommRing R] {O : Subring R} {n p a : Type*} [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] [Fintype a] [DecidableEq a]

/-- For a frame of `R^(p + a)` and an identification `e` of `a` with the columns `p + n` of
`(K | I)`, the determinant of `(L^∨; x)` times that of `(L | K | I)` is `det (x (K | I))`, because
`L^∨ L = 1` and `L^∨ (K | I) = 0`. -/
theorem det_fromRows_dualL_mul_det (A : IntegralFrame O (p ⊕ a) n p) (e : a ≃ p ⊕ n)
    (x : Matrix a (p ⊕ a) R) :
    (fromRows A.dualL x).det * (fromCols A.L ((fromCols A.K A.I).submatrix id e)).det =
      ((x * fromCols A.K A.I).submatrix id e).det := by
  have h := det_mul_det_fromCols_submatrix (.refl (p ⊕ a)) (fromRows A.dualL x) A.L
    ((fromCols A.K A.I).submatrix id e) (by simp [mul_submatrix_id_left, mul_fromCols])
  simpa [mul_submatrix_id_left, mul_fromCols] using h

/-- For a frame of `R^(p + a)` and an identification `e` of `a` with the columns `p + n` of
`(K | I)`, the determinant of `(L | K | I)` is a unit of `O`: its inverse is the determinant of the
dual rows, in the same order. -/
theorem exists_unit_eq_det (A : IntegralFrame O (p ⊕ a) n p) (e : a ≃ p ⊕ n) :
    ∃ u : Oˣ, (u : R) = (fromCols A.L ((fromCols A.K A.I).submatrix id e)).det := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (p ⊕ a) (p ⊕ a) O,
      P.map Subtype.val = fromCols A.L ((fromCols A.K A.I).submatrix id e) := by
    refine exists_map_subtype_val_eq (s := (O : Set R)) fun i j ↦ ?_
    rcases j with j | j
    · simp
    · rcases h : e j with k | k <;> simp [h]
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (p ⊕ a) (p ⊕ a) O,
      Q.map Subtype.val = fromRows A.dualL ((fromRows A.dualK A.dualI).submatrix e id) := by
    refine exists_map_subtype_val_eq (s := (O : Set R)) fun i j ↦ ?_
    rcases i with i | i
    · simp
    · rcases h : e i with k | k <;> simp [h]
  have hPQ : P * Q = 1 := by
    have h : (P * Q).map Subtype.val = 1 := by
      simp only [map_val_mul, hP, hQ, fromCols_mul_fromRows, submatrix_mul_equiv, submatrix_id_id]
      rw [add_comm, add_assoc, A.K_mul_dualK_add_I_mul_dualI_add_L_mul_dualL]
    exact Matrix.map_injective Subtype.val_injective (h.trans (by simp))
  refine ⟨(isUnit_det_of_right_inverse hPQ).unit, ?_⟩
  rw [IsUnit.unit_spec, ← hP]
  exact RingHom.map_det O.subtype P

/-- For an integral frame `(K | I | L)` of `R^m`, with its coordinates ordered as `p + a` by `σ` and
`a` identified with the columns `p + n` of `(K | I)` by `e`, the determinant of `(L | K | I)` is a
unit of `O`. -/
theorem exists_unit_eq_det_submatrix {m : Type*} [Fintype m] [DecidableEq m]
    (A : IntegralFrame O m n p) (σ : p ⊕ a ≃ m) (e : a ≃ p ⊕ n) : ∃ u : Oˣ, (u : R) =
      ((fromCols A.L ((fromCols A.K A.I).submatrix id e)).submatrix σ id).det := by
  obtain ⟨u, hu⟩ := (A.reindex σ.symm).exists_unit_eq_det e
  refine ⟨u, hu.trans ?_⟩
  rw [reindex_fromCols_L_K_I, Equiv.symm_symm]

/-- Over a commutative ring, the entries of the inverse of the matrix of `toGL` are those of
`Q = (K^∨; I^∨; L^∨)`, with rows read through `e` and columns through `f`. This is the form that
`simp` reaches, `Matrix.coe_units_inv` turning the inverse in `GL_κ(O)` into the matrix inverse. -/
@[simp]
theorem inv_coe_toGL_apply {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : IntegralFrame O m n p) (f : κ ≃ m) (e : κ ≃ p ⊕ (n ⊕ p)) (i j : κ) :
    (((A.toGL f e : Matrix κ κ O)⁻¹ i j : O) : R) =
      fromRows A.dualK (fromRows A.dualI A.dualL) (e i) (f j) := by
  rw [← Matrix.coe_units_inv]
  exact A.coe_inv_toGL_apply f e i j

end Det

end IntegralFrame

end TauCeti
