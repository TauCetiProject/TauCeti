/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# The reachable subspace and the Kalman rank condition

For a state matrix `A : Matrix n n R` and an input matrix `B : Matrix n m R`, describing the
linear time-invariant control system `x(k+1) = A x(k) + B u(k)` or `x' = A x + B u`, the
*reachable subspace* is the span of the columns of `B, A B, A² B, …`. It is the smallest
`A`-invariant submodule of `n → R` containing the columns of `B`, and the pair `(A, B)` is
*controllable* when it is the whole state space.

By the Cayley–Hamilton theorem, `A ^ N` with `N = Fintype.card n` is a linear combination of the
lower powers of `A`, so the powers `A ^ k` with `k ≥ N` add nothing: the reachable subspace is the
column space of the controllability matrix `[B, A B, …, A ^ (N - 1) B]`. Over a field this gives
the Kalman rank condition: `(A, B)` is controllable if and only if the controllability matrix has
rank `N`.

## Main definitions

* `Matrix.reachableSubspace A B`: the supremum over `k : ℕ` of the column spaces of `A ^ k * B`.
* `Matrix.IsControllable A B`: the reachable subspace is `⊤`.
* `Matrix.extendedCtrbMatrix A B t`: the extended controllability matrix
  `[B, A B, …, A ^ (t - 1) B]` with `t` block columns, whose column `(k, j)` is column `j` of
  `A ^ k * B`, for `k < t`.
* `Matrix.ctrbMatrix A B`: the controllability matrix, the extended controllability matrix with
  `Fintype.card n` block columns.

## Main results

* `Matrix.reachableSubspace_le`: the reachable subspace lies in every `A`-invariant submodule
  containing the columns of `B`.
* `Matrix.reachableSubspace_eq_iSup_fin_card`: the powers `A ^ k` with `k < Fintype.card n`
  already span the reachable subspace.
* `Matrix.range_mulVecLin_extendedCtrbMatrix`: with at least `Fintype.card n` block columns, the
  column space of the extended controllability matrix is the reachable subspace; in particular
  (`Matrix.range_mulVecLin_ctrbMatrix`) so is that of the controllability matrix.
* `Matrix.rank_extendedCtrbMatrix`: with at least `Fintype.card n` block columns, the rank of the
  extended controllability matrix is the dimension of the reachable subspace.
* `Matrix.exists_extendedCtrbMatrix_mul_eq_mul`: at such horizons, right multiplication
  implements a time shift.
* `Matrix.isControllable_of_rank_extendedCtrbMatrix`: full row rank at any horizon suffices
  for controllability.
* `Matrix.isControllable_iff_rank_ctrbMatrix`: the Kalman rank condition.
* `Matrix.reachableSubspace_replicateCol`: for a single input `b`, the reachable subspace is the
  span of the vectors `A ^ j b` with `j < Fintype.card n`.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Definition 3.3.1, Lemma 3.3.2 and Theorem 2 (pp. 88–92).
-/

public section

open Polynomial Module

namespace Matrix

variable {R K : Type*} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

section Semiring

variable [Semiring R]

omit [Fintype m] in
/-- The extended controllability matrix `[B, A B, …, A ^ (t - 1) B]` of `(A, B)` with `t` block
columns: its column `(k, j)` is column `j` of `A ^ k * B`. With `t = Fintype.card n` it is
`Matrix.ctrbMatrix A B` (`Matrix.extendedCtrbMatrix_card`). The transpose of
`extendedCtrbMatrix Aᵀ Cᵀ s` stacks `C, C A, …, C A ^ (s - 1)`. -/
def extendedCtrbMatrix (A : Matrix n n R) (B : Matrix n m R) (t : ℕ) : Matrix n (Fin t × m) R :=
  of fun i kj => (A ^ (kj.1 : ℕ) * B) i kj.2

omit [Fintype m] in
@[simp]
theorem extendedCtrbMatrix_apply (A : Matrix n n R) (B : Matrix n m R) (t : ℕ) (i : n)
    (k : Fin t) (j : m) : extendedCtrbMatrix A B t i (k, j) = (A ^ (k : ℕ) * B) i j :=
  (rfl)

omit [Fintype m] in
/-- Mapping the entries of the extended controllability matrix along a ring homomorphism gives
the extended controllability matrix of the mapped state and input matrices. -/
@[simp]
theorem extendedCtrbMatrix_map {S : Type*} [Semiring S] (f : R →+* S) (A : Matrix n n R)
    (B : Matrix n m R) (t : ℕ) :
    (extendedCtrbMatrix A B t).map f = extendedCtrbMatrix (A.map f) (B.map f) t := by
  ext i ⟨k, j⟩
  simp only [extendedCtrbMatrix_apply, Matrix.map_apply, ← Matrix.map_pow, ← Matrix.map_mul]

end Semiring

section CommSemiring

variable [CommSemiring R] (A : Matrix n n R) (B : Matrix n m R)

/-- The reachable subspace of the pair `(A, B)`: the span of the columns of `A ^ k * B` for all
`k : ℕ`. -/
noncomputable def reachableSubspace : Submodule R (n → R) :=
  ⨆ k : ℕ, LinearMap.range (A ^ k * B).mulVecLin

theorem reachableSubspace_def :
    reachableSubspace A B = ⨆ k : ℕ, LinearMap.range (A ^ k * B).mulVecLin :=
  (rfl)

/-- The pair `(A, B)` is controllable when its reachable subspace is the whole state space. -/
def IsControllable : Prop :=
  reachableSubspace A B = ⊤

theorem isControllable_iff : IsControllable A B ↔ reachableSubspace A B = ⊤ :=
  Iff.rfl

/-- The controllability matrix `[B, A B, …, A ^ (N - 1) B]` of `(A, B)`, with
`N = Fintype.card n` and columns indexed by pairs `(k, j)`: its column `(k, j)` is column `j` of
`A ^ k * B`. It is the extended controllability matrix with `N` block columns. -/
def ctrbMatrix : Matrix n (Fin (Fintype.card n) × m) R :=
  extendedCtrbMatrix A B (Fintype.card n)

omit [Fintype m] in
/-- With `Fintype.card n` block columns, the extended controllability matrix is the
controllability matrix. -/
theorem extendedCtrbMatrix_card : extendedCtrbMatrix A B (Fintype.card n) = ctrbMatrix A B :=
  (rfl)

omit [Fintype m] in
@[simp]
theorem ctrbMatrix_apply (i : n) (k : Fin (Fintype.card n)) (j : m) :
    ctrbMatrix A B i (k, j) = (A ^ (k : ℕ) * B) i j :=
  extendedCtrbMatrix_apply A B _ i k j

omit [Fintype m] in
/-- Mapping the entries of the controllability matrix along a ring homomorphism gives the
controllability matrix of the mapped state and input matrices. -/
@[simp]
theorem ctrbMatrix_map {S : Type*} [CommSemiring S] (f : R →+* S) :
    (ctrbMatrix A B).map f = ctrbMatrix (A.map f) (B.map f) :=
  extendedCtrbMatrix_map f A B _

omit [Fintype m] in
/-- The entry `(k, i), j` of the transpose of the extended controllability matrix of `(Aᵀ, Cᵀ)`
is the corresponding entry of `C * A ^ k`. It is a pre-simp lemma, so that `simp` uses it before
`transpose_apply` unfolds the transpose. -/
@[simp↓]
theorem transpose_extendedCtrbMatrix_apply {p : Type*} (A : Matrix n n R) (C : Matrix p n R)
    (s : ℕ) (k : Fin s) (i : p) (j : n) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ (k, i) j = (C * A ^ (k : ℕ)) i j := by
  simp [← transpose_pow, ← transpose_mul]

omit [Fintype m] in
/-- The entry `(k, i), j` of the transposed controllability matrix is the corresponding entry of
`C * A ^ k`. It is a pre-simp lemma, so that `simp` uses it before `transpose_apply`
unfolds the transpose. -/
@[simp↓]
theorem transpose_ctrbMatrix_apply {p : Type*} (A : Matrix n n R) (C : Matrix p n R)
    (k : Fin (Fintype.card n)) (i : p) (j : n) :
    (ctrbMatrix Aᵀ Cᵀ)ᵀ (k, i) j = (C * A ^ (k : ℕ)) i j :=
  transpose_extendedCtrbMatrix_apply A C _ k i j

omit [Fintype m] in
/-- Application of the transpose of the extended controllability matrix of `(Aᵀ, Cᵀ)` agrees with
the free output `(C * A ^ k) *ᵥ x`. -/
@[simp]
theorem transpose_extendedCtrbMatrix_mulVec {p : Type*} (A : Matrix n n R) (C : Matrix p n R)
    (s : ℕ) (x : n → R) (k : Fin s) (i : p) :
    ((extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ *ᵥ x) (k, i) = ((C * A ^ (k : ℕ)) *ᵥ x) i := by
  simp only [mulVec, dotProduct, transpose_extendedCtrbMatrix_apply]

omit [Fintype m] in
/-- Application of the transpose of the controllability matrix of `(Aᵀ, Cᵀ)` agrees with the
free output `(C * A ^ k) *ᵥ x`. -/
@[simp]
theorem transpose_ctrbMatrix_mulVec {p : Type*} (A : Matrix n n R) (C : Matrix p n R)
    (x : n → R) (k : Fin (Fintype.card n)) (i : p) :
    ((ctrbMatrix Aᵀ Cᵀ)ᵀ *ᵥ x) (k, i) = ((C * A ^ (k : ℕ)) *ᵥ x) i :=
  transpose_extendedCtrbMatrix_mulVec A C _ x k i

variable {A B}

/-- The columns of each `A ^ k * B` span a submodule of the reachable subspace. -/
theorem range_mulVecLin_pow_mul_le_reachableSubspace (k : ℕ) :
    LinearMap.range (A ^ k * B).mulVecLin ≤ reachableSubspace A B :=
  le_iSup (fun k => LinearMap.range (A ^ k * B).mulVecLin) k

/-- The columns of each `A ^ k * B` lie in the reachable subspace. -/
theorem pow_mul_mulVec_mem_reachableSubspace (k : ℕ) (v : m → R) :
    (A ^ k * B) *ᵥ v ∈ reachableSubspace A B :=
  range_mulVecLin_pow_mul_le_reachableSubspace k ⟨v, rfl⟩

/-- The column space of the extended controllability matrix with `t` block columns is spanned by
the columns of `A ^ k * B` with `k < t`. -/
theorem range_mulVecLin_extendedCtrbMatrix_eq_iSup (t : ℕ) :
    LinearMap.range (extendedCtrbMatrix A B t).mulVecLin =
      ⨆ k : Fin t, LinearMap.range (A ^ (k : ℕ) * B).mulVecLin := by
  have hcols : Set.range (extendedCtrbMatrix A B t).col = ⋃ k : Fin t,
      Set.range (A ^ (k : ℕ) * B).col := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
    refine exists_congr fun k => exists_congr fun j => ?_
    rw [funext_iff, funext_iff]
    simp
  rw [range_mulVecLin, hcols, Submodule.span_iUnion]
  simp only [range_mulVecLin]

/-- The column space of every extended controllability matrix lies in the reachable subspace. -/
theorem range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace (t : ℕ) :
    LinearMap.range (extendedCtrbMatrix A B t).mulVecLin ≤ reachableSubspace A B := by
  rw [range_mulVecLin_extendedCtrbMatrix_eq_iSup]
  exact iSup_le fun k => range_mulVecLin_pow_mul_le_reachableSubspace (k : ℕ)

/-- The columns of `B` lie in the reachable subspace. -/
theorem mulVec_mem_reachableSubspace (v : m → R) : B *ᵥ v ∈ reachableSubspace A B := by
  simpa using pow_mul_mulVec_mem_reachableSubspace (A := A) (B := B) 0 v

/-- The reachable subspace is `A`-invariant. -/
theorem mulVec_mem_reachableSubspace_of_mem {x : n → R} (hx : x ∈ reachableSubspace A B) :
    A *ᵥ x ∈ reachableSubspace A B := by
  refine Submodule.iSup_induction (fun k : ℕ => LinearMap.range (A ^ k * B).mulVecLin)
    (motive := fun x => A *ᵥ x ∈ reachableSubspace A B) hx (fun k x hx => ?_) (by simp)
    fun x y hx hy => by simpa [mulVec_add] using add_mem hx hy
  obtain ⟨v, rfl⟩ := hx
  rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
  exact
    pow_mul_mulVec_mem_reachableSubspace (A := A) (B := B) (k + 1) v

/-- The reachable subspace is contained in every `A`-invariant submodule containing the columns
of `B`; together with `mulVec_mem_reachableSubspace` and
`mulVec_mem_reachableSubspace_of_mem`, it is the smallest such submodule. -/
theorem reachableSubspace_le {W : Submodule R (n → R)} (hB : ∀ v, B *ᵥ v ∈ W)
    (hA : ∀ x ∈ W, A *ᵥ x ∈ W) : reachableSubspace A B ≤ W := by
  refine iSup_le fun k => ?_
  rintro _ ⟨v, rfl⟩
  induction k with
  | zero => simpa using hB v
  | succ k ih => simpa [pow_succ', mul_assoc, ← mulVec_mulVec] using hA _ ih

/-- With no inputs, the reachable subspace is `0`. -/
@[simp]
theorem reachableSubspace_eq_bot_of_isEmpty [IsEmpty m] : reachableSubspace A B = ⊥ :=
  eq_bot_iff.2 <| reachableSubspace_le (fun v => by simp [Subsingleton.elim v 0]) fun x hx => by
    simp [(Submodule.mem_bot R).1 hx]

/-- With no states, every pair is controllable. -/
@[simp]
theorem isControllable_of_isEmpty [IsEmpty n] : IsControllable A B :=
  (isControllable_iff A B).2 (Subsingleton.elim _ _)

end CommSemiring

section CommRing

variable [CommRing R] (A : Matrix n n R) (B : Matrix n m R)

/-- By the Cayley–Hamilton theorem, every column of `A ^ k * B` lies in the span of the columns of
`A ^ j * B` with `j < Fintype.card n`. -/
private theorem pow_mul_mulVec_mem_iSup_fin_card (k : ℕ) (v : m → R) :
    (A ^ k * B) *ᵥ v ∈ ⨆ j : Fin (Fintype.card n), LinearMap.range (A ^ (j : ℕ) * B).mulVecLin := by
  nontriviality R
  obtain ⟨q, hqk⟩ : ∃ q, X ^ k %ₘ A.charpoly = q := ⟨_, rfl⟩
  by_cases hq : q = 0
  · simp [A.pow_eq_aeval_mod_charpoly k, hqk, hq]
  have hdeg : q.natDegree < Fintype.card n := by
    rw [← A.charpoly_natDegree_eq_dim]
    exact natDegree_lt_natDegree hq (hqk ▸ degree_modByMonic_lt _ A.charpoly_monic)
  rw [A.pow_eq_aeval_mod_charpoly k, hqk, aeval_eq_sum_range' hdeg, Matrix.sum_mul, sum_mulVec]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [Matrix.smul_mul, smul_mulVec]
  exact Submodule.smul_mem _ _ <|
    Submodule.mem_iSup_of_mem ⟨j, Finset.mem_range.1 hj⟩ ⟨v, rfl⟩

/-- The powers `A ^ k` with `k < Fintype.card n` already span the reachable subspace. -/
theorem reachableSubspace_eq_iSup_fin_card :
    reachableSubspace A B =
      ⨆ k : Fin (Fintype.card n), LinearMap.range (A ^ (k : ℕ) * B).mulVecLin :=
  le_antisymm
    (iSup_le fun k => by rintro _ ⟨v, rfl⟩; exact pow_mul_mulVec_mem_iSup_fin_card A B k v)
    (iSup_le fun k => range_mulVecLin_pow_mul_le_reachableSubspace (k : ℕ))

/-- With at least `Fintype.card n` block columns, the column space of the extended
controllability matrix is the reachable subspace. -/
theorem range_mulVecLin_extendedCtrbMatrix {t : ℕ} (ht : Fintype.card n ≤ t) :
    LinearMap.range (extendedCtrbMatrix A B t).mulVecLin = reachableSubspace A B := by
  refine le_antisymm (range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace t) ?_
  rw [reachableSubspace_eq_iSup_fin_card, range_mulVecLin_extendedCtrbMatrix_eq_iSup]
  exact iSup_le fun k => le_iSup_of_le (Fin.castLE ht k) le_rfl

/-- The column space of the controllability matrix is the reachable subspace. -/
theorem range_mulVecLin_ctrbMatrix :
    LinearMap.range (ctrbMatrix A B).mulVecLin = reachableSubspace A B :=
  range_mulVecLin_extendedCtrbMatrix A B le_rfl

/-- With at least `Fintype.card n` block columns, the rank of the extended controllability matrix
is the dimension of the reachable subspace. -/
theorem rank_extendedCtrbMatrix {t : ℕ} (ht : Fintype.card n ≤ t) :
    (extendedCtrbMatrix A B t).rank = finrank R (reachableSubspace A B) := by
  rw [← finrank_range_mulVecLin, range_mulVecLin_extendedCtrbMatrix A B ht]

/-- The rank of the controllability matrix is the dimension of the reachable subspace. -/
theorem rank_ctrbMatrix : (ctrbMatrix A B).rank = finrank R (reachableSubspace A B) :=
  rank_extendedCtrbMatrix A B le_rfl

/-- The reachable subspace of a single-input pair `(A, b)` is the span of the vectors `A ^ j b`
with `j < Fintype.card n`. -/
theorem reachableSubspace_replicateCol (b : n → R) :
    reachableSubspace A (replicateCol Unit b) =
      Submodule.span R (Set.range fun j : Fin (Fintype.card n) => A ^ (j : ℕ) *ᵥ b) := by
  rw [reachableSubspace_eq_iSup_fin_card, Submodule.span_range_eq_iSup]
  refine iSup_congr fun j => ?_
  rw [← replicateCol_mulVec, range_mulVecLin_replicateCol]

/-- When `t ≥ Fintype.card n` the columns span the reachable subspace, so right
multiplication by a matrix `D` can shift all the blocks forward by one step. -/
theorem exists_extendedCtrbMatrix_mul_eq_mul {t : ℕ} (ht : Fintype.card n ≤ t) :
    ∃ D, extendedCtrbMatrix A B t * D = A * extendedCtrbMatrix A B t := by
  apply exists_mul_eq_of_range_le
  intro j
  rw [range_mulVecLin_extendedCtrbMatrix A B ht, col_mul_eq_mulVec_col]
  exact mulVec_mem_reachableSubspace_of_mem
    (range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace t (col_mem_range_mulVecLin _ j))

end CommRing

section Field

variable [Field K] (A : Matrix n n K) (B : Matrix n m K)

/-- The Kalman rank condition: `(A, B)` is controllable if and only if its controllability matrix
has rank `Fintype.card n`. -/
theorem isControllable_iff_rank_ctrbMatrix :
    IsControllable A B ↔ (ctrbMatrix A B).rank = Fintype.card n := by
  rw [rank_ctrbMatrix, isControllable_iff, ← finrank_fintype_fun_eq_card (R := K)]
  exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

variable {A B}

/-- Full row rank of a controllability matrix at any horizon implies controllability. -/
theorem isControllable_of_rank_extendedCtrbMatrix {t : ℕ}
    (h : Fintype.card n ≤ (extendedCtrbMatrix A B t).rank) : IsControllable A B := by
  rw [isControllable_iff_rank_ctrbMatrix]
  refine le_antisymm (rank_le_card_height _) (h.trans ?_)
  rw [rank_ctrbMatrix, ← finrank_range_mulVecLin]
  exact Submodule.finrank_mono (range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace
    (A := A) (B := B) t)

end Field

end Matrix
