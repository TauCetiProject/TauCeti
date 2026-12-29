/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.Algebra.BigOperators.Finset.SumComm

/-!
# Matrix units and decompositions

This file supplements `Mathlib.Data.Matrix.Basis` with identities, decompositions, and
homomorphism lemmas for matrix units `Matrix.single i j c`.

## Main results

* `Matrix.single_eq_smul_single_one`, `Matrix.vecMulVec_single_single` and
  `Matrix.smul_vecMulVec_single_single`: scaling and outer-product expressions for
  `Matrix.single i j c`.
* `Matrix.eq_single_of_subsingleton`: a `1 × 1` matrix is `Matrix.single i j` of its entry.
* `Matrix.single_mul_apply`, `Matrix.mul_single_apply`, `Matrix.single_mul_single_eq_ite`,
  `Matrix.mul_single_mul_apply`, and `Matrix.one_add_single_mul_one_add_single_of_ne`: entrywise
  and algebraic multiplication formulas for matrix units and elementary matrices `1 + c Eᵢⱼ`.
* `Matrix.single_sq_eq_zero_of_ne` and `Matrix.isNilpotent_single_of_ne`: multiples of off-diagonal
  matrix units have square zero, hence are nilpotent.
* `Matrix.not_forall_transpose_mul`: two off-diagonal matrix units witness that transposition does
  not preserve all products of square matrices of size at least two.
* `Matrix.eq_sum_sum_scalar_mul_single`, `Matrix.piMatrix_eq_sum_single`, and
  `Matrix.fromBlocks_zero_conjTranspose_zero_eq_sum_single_add_conjTranspose`: decompositions of
  rectangular matrices, finite products of matrix spaces `Π i, Matrix (m i) (n i) R`, and
  off-diagonal Hermitian block matrices along matrix units.
* `Matrix.submodule_eq_top_of_single_one_mem`, `Matrix.mem_of_forall_single_mem`, and
  `LinearMap.apply_eq_sum_sum_smul_single`: generation and expansion criteria from matrix units.
* `Matrix.singleNonUnitalAlgHom`, `Matrix.singleNonUnitalStarRingHom` and
  `Matrix.singleNonUnitalStarAlgHom`: the diagonal corner embedding `x ↦ Matrix.single r r x` as a
  nonunital algebra homomorphism, as a nonunital `⋆`-ring homomorphism and as a nonunital
  `⋆`-algebra homomorphism.
* `Matrix.map_single_mul_map_single` and `Matrix.star_map_single`: products and adjoints of images
  of matrix units under multiplicative/zero-preserving and `⋆`-preserving maps.
* `Matrix.sum_single_eq_mul_single_one`, `Matrix.mul_mul_single_one`,
  `Matrix.sum_mul_single_one_mul_single_one`, `Matrix.sum_mul_single_one_mul_single`,
  `Matrix.sum_single_mul_single_one`, `Matrix.single_one_mul_mul_single_one`, and
  `Matrix.sum_single_mul_single`: column, row, and entry matrix-unit identities valid without
  associativity.
* `Matrix.mul_single_mul_eq_sum_smul_single`: the conjugate `k' E_{ji} k` of a matrix unit,
  expanded in matrix units.
* `LinearMap.sum_bilin_conj_single`: invariance of `∑ a b, β (E_{ab}) (E_{ba})` for a bilinear map
  `β` under conjugation `X ↦ k X k'` with `k k' = 1`.
-/

public section

namespace Matrix

/-! ### Basic matrix-unit identities -/

/-- A matrix with one nonzero entry `c` is `c` times the corresponding matrix unit. -/
theorem single_eq_smul_single_one {m n R : Type*} [DecidableEq m] [DecidableEq n]
    [MulZeroOneClass R] (i : m) (j : n) (c : R) : single i j c = c • single i j (1 : R) := by
  rw [smul_single, smul_eq_mul, mul_one]

/-- A matrix with at most one row and at most one column is the matrix with its only entry. -/
theorem eq_single_of_subsingleton {m n α : Type*} [Zero α] [DecidableEq m] [DecidableEq n]
    [Subsingleton m] [Subsingleton n] (M : Matrix m n α) (i : m) (j : n) :
    M = single i j (M i j) :=
  ext fun a b ↦ by
    rw [Subsingleton.elim a i, Subsingleton.elim b j, single_apply_same]

/-- The outer product of two scaled coordinate vectors is a scaled matrix unit. -/
@[simp]
theorem vecMulVec_single_single {m n R : Type*} [MulZeroClass R] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    vecMulVec (Pi.single i a) (Pi.single j b) = single i j (a * b) := by
  ext k l
  rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l j with rfl | hl <;>
    simp [vecMulVec_apply, *, Ne.symm]

/-- A scaled outer product of two coordinate vectors is a matrix unit. -/
theorem smul_vecMulVec_single_single {m n R : Type*} [MulZeroOneClass R]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (c : R) :
    c • vecMulVec (Pi.single i 1) (Pi.single j 1) = single i j c := by
  rw [← single_eq_single_vecMulVec_single, ← single_eq_smul_single_one]

section SingleMulApply
variable {l m n α : Type*} [Fintype m] [NonUnitalNonAssocSemiring α] (c : α)

/-- Left multiplication by `single i j c` moves row `j` to row `i`, scaled by `c`. -/
theorem single_mul_apply [DecidableEq l] [DecidableEq m] (i : l) (j : m) (M : Matrix m n α)
    (a : l) (b : n) : (single i j c * M) a b = if a = i then c * M j b else 0 := by
  split_ifs with h
  · rw [h, single_mul_apply_same]
  · exact single_mul_apply_of_ne c i j a b h M

/-- Right multiplication by `single i j c` moves column `i` to column `j`, scaled by `c`. -/
theorem mul_single_apply [DecidableEq m] [DecidableEq n] (i : m) (j : n) (M : Matrix l m α)
    (a : l) (b : n) : (M * single i j c) a b = if b = j then M a i * c else 0 := by
  split_ifs with h
  · rw [h, mul_single_apply_same]
  · exact mul_single_apply_of_ne c i j a b h M
end SingleMulApply

/-- The product of two matrix units vanishes unless their inner indices agree. -/
theorem single_mul_single_eq_ite {l m n R : Type*}
    [NonUnitalNonAssocSemiring R] [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [Fintype m] (i : l) (j k : m) (a : n) (c d : R) :
    single i j c * single k a d = if j = k then single i a (c * d) else 0 := by
  rcases eq_or_ne j k with rfl | h <;> simp [*]

/-- Entry `(u, v)` of `X * single j r c * Y` is `X u j * c * Y r v`. -/
@[simp] theorem mul_single_mul_apply {l m n o A : Type*} [NonUnitalNonAssocSemiring A]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix l m A) (Y : Matrix n o A) (j : m) (r : n) (c : A) (u : l) (v : o) :
    (X * single j r c * Y) u v = X u j * c * Y r v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r
    (fun x _ hx ↦ by rw [mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]) (by simp)]
  simp

/-- Two elementary matrices `1 + c Eᵢⱼ` and `1 + d Eₖₗ` multiply without a cross term when the
column `j` of the first differs from the row `k` of the second. -/
theorem one_add_single_mul_one_add_single_of_ne {n R : Type*}
    [NonAssocSemiring R] [DecidableEq n] [Fintype n] {i j k l : n} (h : j ≠ k) (c d : R) :
    (1 + single i j c) * (1 + single k l d) = 1 + single i j c + single k l d := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, single_mul_single_of_ne (c := c) i j k h d, add_zero, add_right_comm]

/-- A multiple of an off-diagonal matrix unit has square zero. -/
theorem single_sq_eq_zero_of_ne {n A : Type*} [Fintype n] [DecidableEq n] [Semiring A] {i j : n}
    (hij : i ≠ j) (c : A) : single i j c ^ 2 = 0 := by
  rw [pow_two, single_mul_single_of_ne _ _ _ _ hij.symm]

/-- A multiple of an off-diagonal matrix unit is nilpotent. -/
theorem isNilpotent_single_of_ne {n A : Type*} [Fintype n] [DecidableEq n] [Semiring A] {i j : n}
    (hij : i ≠ j) (c : A) : IsNilpotent (single i j c) :=
  ⟨2, single_sq_eq_zero_of_ne hij c⟩

/-- Transposition does not preserve all products of square matrices over a nontrivial semiring
when there are at least two indices. -/
theorem not_forall_transpose_mul (n R : Type*) [Fintype n] [Nontrivial n]
    [NonAssocSemiring R] [Nontrivial R] :
    ¬ ∀ x y : Matrix n n R, (x * y).transpose = x.transpose * y.transpose := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  intro h
  -- The matrix units at `(i, j)` and `(j, i)` multiply to the unit at `(i, i)` in one order and
  -- to the unit at `(j, j)` in the other, so the `(i, i)` entries differ.
  have hii := congrArg (fun m : Matrix n n R ↦ m i i) (h (single i j 1) (single j i 1))
  simp [transpose_single, hij] at hii

/-! ### Decompositions and generation by matrix units -/

/-- A matrix is the sum over its entries of the scalar matrix of each entry times the
corresponding matrix unit. -/
theorem eq_sum_sum_scalar_mul_single {m n A : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Semiring A] (M : Matrix m n A) :
    M = ∑ a, ∑ b, scalar m (M a b) * single a b (1 : A) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp_rw [scalar_apply, ← smul_eq_diagonal_mul, ← single_eq_smul_single_one]

/-- Every element of `Π i, Matrix (m i) (n i) R` decomposes as a linear combination of the
blockwise matrix units `Pi.single i (single a c 1)`. -/
theorem piMatrix_eq_sum_single {R ι : Type*} {m n : ι → Type*} [NonAssocSemiring R] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)] (z : Π i, Matrix (m i) (n i) R) :
    z = ∑ i, ∑ a : m i, ∑ c : n i, z i a c • Pi.single i (single a c (1 : R)) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← AddMonoidHom.single_apply (f := fun j ↦ Matrix (m j) (n j) R) i (z i),
    matrix_eq_sum_single (z i)]
  simp only [map_sum, AddMonoidHom.single_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [single_eq_smul_single_one a c (z i a c)]
  exact Pi.single_op (fun j ↦ (z i a c • · : Matrix (m j) (n j) R → Matrix (m j) (n j) R))
    (fun _ ↦ by ext; simp) i (single a c (1 : R))

/-- A matrix with off-diagonal blocks `A` and `Aᴴ` and zero diagonal blocks is a sum of
pairs of conjugate-transposed matrix units. The block `A` may be rectangular. -/
theorem fromBlocks_zero_conjTranspose_zero_eq_sum_single_add_conjTranspose {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [AddCommMonoid R] [StarAddMonoid R] (A : Matrix m n R) :
    fromBlocks 0 A Aᴴ 0 = ∑ i : m × n,
      (single (Sum.inl i.1) (Sum.inr i.2) (A i.1 i.2) +
        (single (Sum.inl i.1) (Sum.inr i.2) (A i.1 i.2))ᴴ) := by
  have h := matrix_eq_sum_single (fromBlocks (0 : Matrix m m R) A 0 (0 : Matrix n n R))
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, single_zero,
    Finset.sum_const_zero, zero_add, add_zero] at h
  rw [← Fintype.sum_prod_type'] at h
  simpa only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_add, add_zero, zero_add,
    conjTranspose_sum, ← Finset.sum_add_distrib] using
    congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) R ↦ M + Mᴴ) h

/-- A submodule of `Matrix m n R` that contains every matrix unit `single i j 1` is `⊤`. -/
theorem submodule_eq_top_of_single_one_mem {m n R : Type*} [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] [Semiring R] {S : Submodule R (Matrix m n R)}
    (h : ∀ i j, single i j (1 : R) ∈ S) : S = ⊤ := by
  refine eq_top_iff.mpr fun A _ ↦ Matrix.induction_on' A S.zero_mem (fun _ _ ↦ S.add_mem)
    fun i j x ↦ ?_
  rw [single_eq_smul_single_one]
  exact S.smul_mem x (h i j)

/-- A map from matrices to a left-cancellative `MulOneClass` carrying sums to products sends a
matrix into a submonoid `H` when it sends each single-entry part `single a b (X a b)` of the
matrix into `H`. -/
theorem mem_of_forall_single_mem {α G S : Type*} [AddCommMonoid α] [MulOneClass G]
    [IsLeftCancelMul G] [SetLike S G] [SubmonoidClass S G] {H : S}
    {m k : Type*} [Finite m] [DecidableEq m] [Finite k] [DecidableEq k] {φ : Matrix m k α → G}
    (hadd : ∀ X Y, φ (X + Y) = φ X * φ Y) {X : Matrix m k α}
    (hX : ∀ a b, φ (single a b (X a b)) ∈ H) : φ X ∈ H := by
  have h0 : φ 0 = 1 := mul_left_cancel (by rw [← hadd 0 0, add_zero, mul_one])
  cases nonempty_fintype m
  cases nonempty_fintype k
  rw [matrix_eq_sum_single X, ← Fintype.sum_prod_type']
  exact Finset.sum_induction _ (φ · ∈ H) (fun _ _ hY hZ ↦ hadd _ _ ▸ mul_mem hY hZ)
    (h0 ▸ one_mem H) fun p _ ↦ hX p.1 p.2

/-- A linear map on matrices is determined by its values on the matrix units: it sends `A` to the
sum of `A i j • f (single i j 1)`. -/
theorem _root_.LinearMap.apply_eq_sum_sum_smul_single {ι κ R M : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Semiring R] [AddCommMonoid M] [Module R M]
    (f : Matrix ι κ R →ₗ[R] M) (A : Matrix ι κ R) :
    f A = ∑ i, ∑ j, A i j • f (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, ← map_smul, ← single_eq_smul_single_one]

/-! ### Homomorphisms on and into matrix units -/

section SingleCorner
variable (R : Type*) {n A : Type*} [NonUnitalNonAssocSemiring A] [Fintype n] [DecidableEq n]

/-- The diagonal corner embedding `x ↦ Matrix.single r r x` as a nonunital algebra homomorphism. -/
def singleNonUnitalAlgHom [Monoid R] [DistribMulAction R A] (r : n) : A →ₙₐ[R] Matrix n n A where
  __ := singleAddMonoidHom r r
  map_smul' c x := (smul_single c r r x).symm
  map_mul' x y := (single_mul_single_same x r r r y).symm

/-- Evaluating `Matrix.singleNonUnitalAlgHom` places its input in the `(r, r)` entry. -/
@[simp] theorem singleNonUnitalAlgHom_apply [Monoid R] [DistribMulAction R A] (r : n) (x : A) :
    singleNonUnitalAlgHom R r x = single r r x := (rfl)

/-- The underlying `R`-linear map of `Matrix.singleNonUnitalAlgHom` is `Matrix.singleLinearMap`. -/
@[simp] theorem singleNonUnitalAlgHom_toLinearMap [Semiring R] [Module R A] (r : n) :
    (singleNonUnitalAlgHom R (A := A) r : A →ₗ[R] Matrix n n A) = singleLinearMap R r r := (rfl)
end SingleCorner

section SingleStarCorner
variable (A : Type*) {n : Type*} [NonUnitalNonAssocSemiring A] [StarAddMonoid A] [Fintype n]
  [DecidableEq n]

/-- The diagonal corner embedding `x ↦ Matrix.single r r x` as a nonunital star ring
homomorphism. -/
def singleNonUnitalStarRingHom (r : n) : A →⋆ₙ+* Matrix n n A where
  __ := singleAddMonoidHom r r
  map_mul' x y := (single_mul_single_same x r r r y).symm
  map_star' x := (conjTranspose_single r r x).symm

/-- Evaluating `Matrix.singleNonUnitalStarRingHom` places its input in the `(r, r)` entry. -/
@[simp] theorem singleNonUnitalStarRingHom_apply (r : n) (x : A) :
    singleNonUnitalStarRingHom A r x = single r r x := (rfl)
end SingleStarCorner

section SingleStarAlgCorner
variable (R A : Type*) {n : Type*} [Monoid R] [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
  [DistribMulAction R A] [Fintype n] [DecidableEq n]

/-- The diagonal corner embedding `x ↦ Matrix.single r r x` as a nonunital star algebra
homomorphism. -/
def singleNonUnitalStarAlgHom (r : n) : A →⋆ₙₐ[R] Matrix n n A where
  __ := singleNonUnitalAlgHom R r
  map_star' x := (conjTranspose_single r r x).symm

/-- Evaluating `Matrix.singleNonUnitalStarAlgHom` places its input in the `(r, r)` entry. -/
@[simp] theorem singleNonUnitalStarAlgHom_apply (r : n) (x : A) :
    singleNonUnitalStarAlgHom R A r x = single r r x := (rfl)
end SingleStarAlgCorner

/-- The images of matrix units under a multiplicative zero-preserving map multiply like matrix
units. -/
theorem map_single_mul_map_single {n R B F : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] [Mul B] [Zero B] [FunLike F (Matrix n n R) B]
    [MulHomClass F (Matrix n n R) B] [ZeroHomClass F (Matrix n n R) B] (f : F)
    (i j k l : n) (c d : R) :
    f (single i j c) * f (single k l d) = if j = k then f (single i l (c * d)) else 0 := by
  rw [← map_mul, single_mul_single_eq_ite, apply_ite f, map_zero]

/-- The adjoint of the image of `single i j a` under a `⋆`-preserving map is the image of
`single j i (star a)`. -/
theorem star_map_single {n R B F : Type*} [DecidableEq n] [AddMonoid R] [StarAddMonoid R]
    [Star B] [FunLike F (Matrix n n R) B] [StarHomClass F (Matrix n n R) B] (f : F)
    (i j : n) (a : R) : star (f (single i j a)) = f (single j i (star a)) := by
  rw [← map_star, star_eq_conjTranspose, conjTranspose_single]

/-! ### Non-associative matrix-unit sum identities -/

section NonAssoc
variable {l m n o p A : Type*} [NonAssocSemiring A]

/-- Placing column `j` of `X` into column `r` equals right multiplication by `E_{j, r}`. -/
theorem sum_single_eq_mul_single_one [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    [DecidableEq n] (X : Matrix l m A) (j : m) (r : n) :
    ∑ u : l, single u r (X u j) = X * single j r (1 : A) := by
  ext u v; rcases eq_or_ne v r with rfl | hvr
  · rw [mul_single_apply_same, mul_one]; simp [single]
  · rw [mul_single_apply_of_ne (1 : A) j r u v hvr]; simp [single, hvr.symm]

/-- Right multiplication by `E_{j, r}` associates with matrix multiplication. -/
theorem mul_mul_single_one [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq o]
    (X : Matrix l m A) (Y : Matrix m n A) (j : n) (r : o) :
    X * (Y * single j r (1 : A)) = (X * Y) * single j r (1 : A) := by
  ext u v; rcases eq_or_ne v r with rfl | hvr
  · rw [Matrix.mul_apply, mul_single_apply_same, mul_one, Matrix.mul_apply]
    simp [mul_single_apply_same]
  · simp [mul_single_apply_of_ne (1 : A) j r _ v hvr, Matrix.mul_apply]

/-- Summing `X * E_{j, r} * E_{r, j}` over all columns `j` recovers `X`. -/
theorem sum_mul_single_one_mul_single_one [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix l m A) (r : n) : ∑ j : m, X * single j r (1 : A) * single r j (1 : A) = X := by
  ext u v; rw [Matrix.sum_apply, Finset.sum_eq_single v]
  · simp [mul_single_apply_same]
  · exact fun j _ hne ↦ mul_single_apply_of_ne (1 : A) r j u v hne.symm _
  · exact fun hv ↦ absurd (Finset.mem_univ v) hv

/-- Summing `(X * E_{j₀, r}) * E_{r, s}(Y j₀ j₁)` over `j₀` gives `(X * Y) * E_{j₁, s}`. -/
theorem sum_mul_single_one_mul_single [Fintype m] [Fintype n] [Fintype o] [DecidableEq m]
    [DecidableEq n] [DecidableEq o] [DecidableEq p] (X : Matrix l m A) (Y : Matrix m n A)
    (j₁ : n) (r : o) (s : p) :
    ∑ j₀ : m, X * single j₀ r (1 : A) * single r s (Y j₀ j₁) = (X * Y) * single j₁ s (1 : A) := by
  ext u v; rcases eq_or_ne v s with rfl | hvs
  · rw [Matrix.sum_apply, mul_single_apply_same, mul_one, Matrix.mul_apply]
    simp [mul_single_apply_same]
  · simp [Matrix.sum_apply, mul_single_apply_of_ne _ _ s u v hvs]

/-- Summing `E_{r, s}(X j q) * E_{s, q}` over `q` places row `j` of `X` into row `r`. -/
theorem sum_single_mul_single_one [Fintype m] [Fintype n] [Fintype o] [DecidableEq l]
    [DecidableEq m] [DecidableEq n] [DecidableEq o] (X : Matrix m n A) (j : m) (r : l) (s : o) :
    ∑ q : n, single r s (X j q) * single s q (1 : A) = single r j (1 : A) * X := by
  ext u v; rcases eq_or_ne u r with rfl | hur
  · simp_rw [Matrix.sum_apply, single_mul_single_same, single_mul_apply_same, one_mul, mul_one]
    simp [single, eq_comm]
  · simp_rw [Matrix.sum_apply, single_mul_single_same, single_mul_apply_of_ne _ _ _ u v hur]
    simp [single, hur.symm]

/-- Extracting entry `(j, p₀)` of `X` into `(r, s)` via unit matrix units without associativity. -/
theorem single_one_mul_mul_single_one [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
    [DecidableEq n] [DecidableEq o] (X : Matrix m n A) (j : m) (p₀ : n) (r : l) (s : o) :
    single r j (1 : A) * (X * single p₀ s (1 : A)) = single r s (X j p₀) := by
  rw [mul_mul_single_one, single_mul_mul_single, one_mul, mul_one]
end NonAssoc

/-- Summing `E_{r, s}(X i u) * E_{s, t}(Y u j)` over `u` places `(X * Y) i j` in `(r, t)`. -/
theorem sum_single_mul_single {l m n o p q A : Type*} [NonUnitalNonAssocSemiring A] [Fintype m]
    [Fintype p] [DecidableEq o] [DecidableEq p] [DecidableEq q] (X : Matrix l m A)
    (Y : Matrix m n A) (i : l) (j : n) (r : o) (s : p) (t : q) :
    ∑ u : m, single r s (X i u) * single s t (Y u j) = single r t ((X * Y) i j) := by
  simp_rw [single_mul_single_same]; ext u v; simp [Matrix.sum_apply, Matrix.mul_apply, single]

/-! ### Conjugating matrix units -/

section ConjSingle

open Finset

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The conjugate `k' E_{ji} k` of a matrix unit, expanded in matrix units:
`k' E_{ji} k = ∑ a b, (k i a * k' b j) • E_{ba}`. -/
theorem mul_single_mul_eq_sum_smul_single {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype o] [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq o]
    (k' : Matrix l m R) (k : Matrix n o R) (j : m) (i : n) :
    k' * single j i (1 : R) * k = ∑ a, ∑ b, (k i a * k' b j) • (single b a 1 : Matrix l o R) := by
  ext x y
  simp [Matrix.sum_apply, single_apply, Matrix.mul_single_mul_apply, ite_and, mul_comm]

/-- **Invariance of the Casimir tensor.** For `k * k' = 1`, conjugating the matrix units by `k`
does not change `∑ a b, β (E a b) (E b a)`: the left sum runs over the matrix units of size `n`,
the right one over those of size `m`. -/
theorem _root_.LinearMap.sum_bilin_conj_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (β : Matrix m m R →ₗ[R] Matrix m m R →ₗ[R] M)
    {k : Matrix m n R} {k' : Matrix n m R} (hk : k * k' = 1) :
    ∑ a : n, ∑ b : n, β (k * single a b (1 : R) * k') (k * single b a (1 : R) * k') =
      ∑ a : m, ∑ b : m, β (single a b (1 : R)) (single b a (1 : R)) := by
  calc ∑ a : n, ∑ b : n, β (k * single a b (1 : R) * k') (k * single b a (1 : R) * k')
      = ∑ a : n, ∑ b : n, ∑ i : m, ∑ j : m,
          (k i a * k' b j) • β (single i j (1 : R)) (k * single b a (1 : R) * k') := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        rw [β.apply_eq_sum_sum_smul_single (k * single a b (1 : R) * k')]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_single_mul_apply, mul_one]
    _ = ∑ i : m, ∑ j : m, β (single i j (1 : R))
          (k * (∑ a : n, ∑ b : n, (k i a * k' b j) • (single b a 1 : Matrix n n R)) * k') := by
        rw [sum_comm_pairs]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum,
          map_smul]
    _ = ∑ a : m, ∑ b : m, β (single a b (1 : R)) (single b a (1 : R)) := by
        simp only [← mul_single_mul_eq_sum_smul_single, ← Matrix.mul_assoc, hk, Matrix.one_mul]
        simp [Matrix.mul_assoc, hk]

end ConjSingle

end Matrix
end
