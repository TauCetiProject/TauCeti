/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.DiagonalBlocks
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Kronecker products with block-diagonal matrices

Identities for matrices of the form `Matrix.blockDiagonal u ⊗ₖ A`, mapping vectors from
`(m' × o) × n'` to `(m × o) × n` by applying `u k` on the `m'`-factor at each block `k : o` and
`A` on the `n'`-factor, and for the opposite nesting `Matrix.blockDiagonal' fun e ↦ A e ⊗ₖ B e`,
a block-diagonal matrix of Kronecker blocks on the index type `Σ e, m e × n e`. When one factor of
each Kronecker block is an identity matrix, the entries of a product with such a matrix are sums
over the index of the other factor alone.

## Main results

* `Matrix.blockDiagonal_kronecker_mulVec`: over any nonunital commutative semiring, the slice of
  `(blockDiagonal u ⊗ₖ A) *ᵥ ψ` at `x = (h', k)` is
  `A *ᵥ ∑ h, u k h' h • (fun l ↦ ψ ((h, k), l))`.
* `Matrix.blockDiagonal'_scalar_kronecker_scalar`: over any semiring, when `∀ e, x e * y e = z`, the
  block-diagonal matrix of the Kronecker products of the scalar matrices `x e` and `y e` is the
  scalar matrix `z`. This lemma is original to Tau Ceti.
* `Matrix.blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one`: when
  `∀ k, u k * u' k = 1`, `(blockDiagonal u ⊗ₖ A) * (blockDiagonal u' ⊗ₖ A')` cancels the
  block-diagonal factors and simplifies to `1 ⊗ₖ (A * A')`.
* `Matrix.mul_blockDiagonal_kronecker_mul_apply`: when `∀ k, u k * u' k = 1`, the `(i, j)` entry
  of `(P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)` cancels `u` and `u'` and
  reduces to the blockwise pairing
  `∑ x : m × o, (fun l ↦ P i (x, l)) ⬝ᵥ ((A * A') *ᵥ fun l ↦ S (x, l) j)`.
* `Matrix.sum_blockDiagonal'_kronecker_smul`: the block-diagonal matrix of Kronecker blocks
  `blockDiagonal' fun e ↦ A e ⊗ₖ B e`, applied to a family of vectors, only involves the block of
  the row's label `e`. `Matrix.sum_blockDiagonal'_kronecker_one_smul` and
  `Matrix.sum_blockDiagonal'_one_kronecker_smul` are the cases in which one of the two factors is
  an identity matrix.
* `Matrix.mul_blockDiagonal'_one_kronecker_apply`, `Matrix.mul_blockDiagonal'_kronecker_one_apply`,
  `Matrix.blockDiagonal'_one_kronecker_mul_apply` and
  `Matrix.blockDiagonal'_kronecker_one_mul_apply`: entries of products with block-diagonal
  matrices of Kronecker products with an identity matrix.
* `Matrix.mul_blockDiagonal'_one_kronecker_one_kronecker_apply` and
  `Matrix.blockDiagonal'_one_kronecker_one_kronecker_mul_apply`: entries of products with a
  block-diagonal matrix whose blocks are block-diagonal with blocks `1 ⊗ₖ (1 ⊗ₖ M i j)`.
* `Matrix.mul_blockDiagonal'_one_kronecker_mul_apply` and
  `Matrix.blockDiagonal'_kronecker_one_mul_mul_blockDiagonal'_kronecker_one_apply`: entries of
  products of three matrices whose middle factor, or whose two outer factors, are of this form.
  `Matrix.blockDiagonal'_kronecker_mul_mul_blockDiagonal'_kronecker_apply` is the case of outer
  factors with arbitrary Kronecker blocks.
* `Matrix.blockDiagonal'_kronecker_mul_eq_mul`: relations `A' * V = U * A` between the factors in
  each block give the same relation between the block-diagonal matrices of Kronecker blocks.
* `Matrix.blockDiagonal'_one_kronecker_mul_blockDiagonal'_one_kronecker`,
  `Matrix.blockDiagonal'_one_kronecker_inj` and
  `Matrix.submatrix_blockDiagonal'_one_kronecker_eq`: products, equality and reindexing of
  block-diagonal matrices with blocks `1 ⊗ₖ M i`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC),
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` (`section Edgewise`:
`edgewise_mul`, `edgewise_mulVec`, `pairingMap_mul_nearInverse_apply`), generalized from
`CommRing` and `GL H O` to `[NonUnitalCommSemiring R]` / `[CommSemiring R]`, rectangular block
matrices, arbitrary one-sided inverse pairs `∀ k, u k * u' k = 1`, and distinct outer index types
`E`, `E'`. The lemmas `Matrix.sum_blockDiagonal'_kronecker_one_smul` and
`Matrix.sum_blockDiagonal'_one_kronecker_smul`, and `Matrix.sum_blockDiagonal'_kronecker_smul` with
the results after it, are original to Tau Ceti and are not adapted from `grh-lean`.
-/

public section

open scoped Kronecker

namespace Matrix

section NonUnitalCommSemiring

variable {R o : Type*} [NonUnitalCommSemiring R] [DecidableEq o]

/-- The slice of `(blockDiagonal u ⊗ₖ A) *ᵥ ψ` at `x = (h', k)` is `A` applied to the linear
combination of the slices `ψ ((h, k), ·)` with coefficients `u k h' h`. -/
theorem blockDiagonal_kronecker_mulVec {m m' n n' : Type*} [Fintype m'] [Fintype o] [Fintype n']
    (u : o → Matrix m m' R) (A : Matrix n n' R) (ψ : (m' × o) × n' → R) (x : m × o) :
    (fun l : n ↦ ((blockDiagonal u ⊗ₖ A) *ᵥ ψ) (x, l)) =
      A *ᵥ ∑ h : m', u x.2 x.1 h • fun l : n' ↦ ψ ((h, x.2), l) := by
  ext l
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Finset.mul_sum,
    Finset.sum_comm (γ := n'), mul_left_comm, mul_assoc]

end NonUnitalCommSemiring

section Semiring

variable {R o : Type*} [Semiring R] [DecidableEq o]

/-- If `x e * y e` does not depend on `e`, the block-diagonal matrix of the Kronecker products of
the scalar matrices `x e` and `y e` is a scalar matrix. -/
theorem blockDiagonal'_scalar_kronecker_scalar [Fintype o] {m n : o → Type*} [∀ e, Fintype (m e)]
    [∀ e, DecidableEq (m e)] [∀ e, Fintype (n e)] [∀ e, DecidableEq (n e)] {x y : o → R} {z : R}
    (h : ∀ e, x e * y e = z) :
    blockDiagonal' (fun e ↦ scalar (m e) (x e) ⊗ₖ scalar (n e) (y e)) =
      scalar (Σ e, m e × n e) z := by
  simp only [scalar_apply, diagonal_kronecker_diagonal, blockDiagonal'_diagonal, h]

variable [Fintype o] {M : Type*} [AddCommMonoid M] [Module R M] {m m' n n' : o → Type*}

/-- The block-diagonal matrix with blocks `A e ⊗ₖ 1`, applied to a family of vectors. -/
theorem sum_blockDiagonal'_kronecker_one_smul [∀ e, Fintype (m' e)] [∀ e, Fintype (n e)]
    [∀ e, DecidableEq (n e)] (A : ∀ e, Matrix (m e) (m' e) R) (v : (Σ e, m' e × n e) → M) (e : o)
    (i : m e) (j : n e) :
    ∑ x, blockDiagonal' (fun e ↦ A e ⊗ₖ (1 : Matrix (n e) (n e) R)) ⟨e, i, j⟩ x • v x =
      ∑ i', A e i i' • v ⟨e, i', j⟩ := by
  rw [sum_blockDiagonal'_smul, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i' ↦ ?_
  rw [Fintype.sum_eq_single j fun j' hj ↦ by simp [hj.symm]]
  simp

/-- The block-diagonal matrix with blocks `1 ⊗ₖ B e`, applied to a family of vectors. -/
theorem sum_blockDiagonal'_one_kronecker_smul [∀ e, Fintype (m e)] [∀ e, DecidableEq (m e)]
    [∀ e, Fintype (n' e)] (B : ∀ e, Matrix (n e) (n' e) R) (v : (Σ e, m e × n' e) → M) (e : o)
    (i : m e) (j : n e) :
    ∑ x, blockDiagonal' (fun e ↦ (1 : Matrix (m e) (m e) R) ⊗ₖ B e) ⟨e, i, j⟩ x • v x =
      ∑ j', B e j j' • v ⟨e, i, j'⟩ := by
  rw [sum_blockDiagonal'_smul, Fintype.sum_prod_type, Fintype.sum_eq_single i fun i' hi ↦ by
    simp [hi.symm]]
  simp

end Semiring

section CommSemiring

variable {R o : Type*} [CommSemiring R] [DecidableEq o]

/-- When `u k * u' k = 1` for every block `k : o`, multiplying `blockDiagonal u ⊗ₖ A` by
`blockDiagonal u' ⊗ₖ A'` cancels the block-diagonal factors and leaves `1 ⊗ₖ (A * A')`. -/
theorem blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one
    {m m' n n' n'' : Type*} [Fintype m'] [DecidableEq m] [Fintype o] [Fintype n']
    {u : o → Matrix m m' R} {u' : o → Matrix m' m R} (hu : ∀ k, u k * u' k = 1)
    (A : Matrix n n' R) (A' : Matrix n' n'' R) :
    (blockDiagonal u ⊗ₖ A) * (blockDiagonal u' ⊗ₖ A') =
      (1 : Matrix (m × o) (m × o) R) ⊗ₖ (A * A') := by
  rw [← mul_kronecker_mul, ← blockDiagonal_mul]
  simp only [hu, ← Pi.one_def, blockDiagonal_one]

/-- When `u k * u' k = 1` for every block `k : o`, the `(i, j)` entry of
`(P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)` cancels the block-diagonal
factors and sums the `(A * A')`-pairings of the rows of `P` with the columns of `S` across all
`x : m × o`. -/
theorem mul_blockDiagonal_kronecker_mul_apply {m m' n n' n'' E E' : Type*} [Fintype m]
    [DecidableEq m] [Fintype m'] [Fintype o] [Fintype n] [Fintype n'] [Fintype n'']
    {u : o → Matrix m m' R} {u' : o → Matrix m' m R} (hu : ∀ k, u k * u' k = 1)
    (A : Matrix n n' R) (A' : Matrix n' n'' R) (P : Matrix E ((m × o) × n) R)
    (S : Matrix ((m × o) × n'') E' R) (i : E) (j : E') :
    ((P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)) i j =
      ∑ x : m × o, (fun l : n ↦ P i (x, l)) ⬝ᵥ ((A * A') *ᵥ fun l : n'' ↦ S (x, l) j) := by
  have hprod : (P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S) =
      P * (((1 : Matrix (m × o) (m × o) R) ⊗ₖ (A * A')) * S) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockDiagonal u ⊗ₖ A),
      blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one hu A A']
  rw [hprod, Matrix.mul_apply]
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    dotProduct_one_kronecker_mulVec (A * A') (fun y ↦ P i y) (fun y ↦ S y j)

/-- The block-diagonal matrix of Kronecker blocks `blockDiagonal' fun e ↦ A e ⊗ₖ B e`, applied to
a family of vectors indexed by `Σ e, m' e × n' e`, only involves the block of the row's label `e`:
its row `⟨e, i, j⟩` combines the vectors `v ⟨e, i', j'⟩` with coefficients
`B e j j' * A e i i'`. -/
theorem sum_blockDiagonal'_kronecker_smul [Fintype o] {M : Type*} [AddCommMonoid M]
    [Module R M] {m m' n n' : o → Type*} [∀ e, Fintype (m' e)] [∀ e, Fintype (n' e)]
    (A : ∀ e, Matrix (m e) (m' e) R) (B : ∀ e, Matrix (n e) (n' e) R)
    (v : (Σ e, m' e × n' e) → M) (e : o) (i : m e) (j : n e) :
    ∑ x, blockDiagonal' (fun e ↦ A e ⊗ₖ B e) ⟨e, i, j⟩ x • v x =
      ∑ j', ∑ i', (B e j j' * A e i i') • v ⟨e, i', j'⟩ := by
  rw [sum_blockDiagonal'_smul, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [kroneckerMap_apply, mul_comm]

end CommSemiring

section Blocks

variable {R : Type*} [NonAssocSemiring R] {ι l : Type*} [Fintype ι] [DecidableEq ι]
  {m p q : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

/-- Multiplying on the right by a block diagonal matrix with blocks `1 ⊗ M i`. -/
theorem mul_blockDiagonal'_one_kronecker_apply [∀ i, Fintype (p i)]
    (A : Matrix l (Σ i, m i × p i) R) (M : ∀ i, Matrix (p i) (q i) R) (x : l) (i : ι) (k : m i)
    (s : q i) :
    (A * blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) x ⟨i, k, s⟩ =
      ∑ r, A x ⟨i, k, r⟩ * M i r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A
    (fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) id i) x (k, s)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single k fun k' hk ↦
    Fintype.sum_eq_zero _ fun r ↦ by simp [hk]]
  simp

/-- Multiplying on the right by a block diagonal matrix with blocks `M i ⊗ 1`. -/
theorem mul_blockDiagonal'_kronecker_one_apply [∀ i, Fintype (p i)]
    (A : Matrix l (Σ i, p i × m i) R) (M : ∀ i, Matrix (p i) (q i) R) (x : l) (i : ι) (s : q i)
    (k : m i) :
    (A * blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) x ⟨i, s, k⟩ =
      ∑ r, A x ⟨i, r, k⟩ * M i r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A
    (fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) id i) x (s, k)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [Fintype.sum_eq_single k fun k' hk ↦ by simp [hk]]
  simp

/-- Multiplying on the left by a block diagonal matrix with blocks `1 ⊗ M i`. -/
theorem blockDiagonal'_one_kronecker_mul_apply [∀ i, Fintype (q i)]
    (M : ∀ i, Matrix (p i) (q i) R) (A : Matrix (Σ i, m i × q i) l R) (i : ι) (k : m i) (r : p i)
    (y : l) :
    ((blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) * A) ⟨i, k, r⟩ y =
      ∑ s, M i r s * A ⟨i, k, s⟩ y := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul
    (fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) A i id) (k, r) y).trans ?_
  -- the entry of the product with the column `y` is by definition the entry of a `mulVec`
  exact one_kronecker_mulVec_apply (M i) (fun z ↦ A ⟨i, z⟩ y) (k, r)

/-- Multiplying on the left by a block diagonal matrix with blocks `M i ⊗ 1`. -/
theorem blockDiagonal'_kronecker_one_mul_apply [∀ i, Fintype (q i)]
    (M : ∀ i, Matrix (p i) (q i) R) (A : Matrix (Σ i, q i × m i) l R) (i : ι) (r : p i) (k : m i)
    (y : l) :
    ((blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) * A) ⟨i, r, k⟩ y =
      ∑ s, M i r s * A ⟨i, s, k⟩ y := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul
    (fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) A i id) (r, k) y).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun s ↦ ?_
  rw [Fintype.sum_eq_single k fun k' hk ↦ by simp [hk.symm]]
  simp

end Blocks

section NestedBlocks

variable {R : Type*} [NonAssocSemiring R] {ι l : Type*} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {n p q : ∀ i, κ i → Type*} [∀ i j, Fintype (n i j)]
  [∀ i j, DecidableEq (n i j)]

/-- Multiplying on the right by a block diagonal matrix whose blocks are themselves block diagonal,
with blocks `1 ⊗ (1 ⊗ M i j)`. -/
theorem mul_blockDiagonal'_one_kronecker_one_kronecker_apply [∀ i j, Fintype (p i j)]
    (A : Matrix l (Σ i, Σ j, m i × n i j × p i j) R) (M : ∀ i j, Matrix (p i j) (q i j) R) (x : l)
    (i : ι) (j : κ i) (k : m i) (k' : n i j) (s : q i j) :
    (A * blockDiagonal' fun i ↦ blockDiagonal' fun j ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ
      ((1 : Matrix (n i j) (n i j) R) ⊗ₖ M i j)) x ⟨i, j, k, k', s⟩ =
      ∑ r, A x ⟨i, j, k, k', r⟩ * M i j r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A (fun i ↦ blockDiagonal' fun j ↦
    (1 : Matrix (m i) (m i) R) ⊗ₖ ((1 : Matrix (n i j) (n i j) R) ⊗ₖ M i j)) id i)
    x ⟨j, k, k', s⟩).trans ?_
  rw [mul_blockDiagonal'_one_kronecker_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single k' fun y hy ↦ by simp [hy]]
  simp

/-- Multiplying on the left by a block diagonal matrix whose blocks are themselves block diagonal,
with blocks `1 ⊗ (1 ⊗ M i j)`. -/
theorem blockDiagonal'_one_kronecker_one_kronecker_mul_apply [∀ i j, Fintype (q i j)]
    (M : ∀ i j, Matrix (p i j) (q i j) R) (A : Matrix (Σ i, Σ j, m i × n i j × q i j) l R) (i : ι)
    (j : κ i) (k : m i) (k' : n i j) (r : p i j) (y : l) :
    ((blockDiagonal' fun i ↦ blockDiagonal' fun j ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ
      ((1 : Matrix (n i j) (n i j) R) ⊗ₖ M i j)) * A) ⟨i, j, k, k', r⟩ y =
      ∑ s, M i j r s * A ⟨i, j, k, k', s⟩ y := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul (fun i ↦ blockDiagonal' fun j ↦
    (1 : Matrix (m i) (m i) R) ⊗ₖ ((1 : Matrix (n i j) (n i j) R) ⊗ₖ M i j)) A i id)
    ⟨j, k, k', r⟩ y).trans ?_
  rw [blockDiagonal'_one_kronecker_mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single k' fun z hz ↦ by simp [hz.symm]]
  simp

end NestedBlocks

/-- The entries of a product of three matrices whose middle factor is block diagonal with blocks
`1 ⊗ M i`. -/
theorem mul_blockDiagonal'_one_kronecker_mul_apply {R ι l l' : Type*} [NonAssocSemiring R]
    [Fintype ι] [DecidableEq ι] {m p q : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (p i)] [∀ i, Fintype (q i)] (A : Matrix l (Σ i, m i × p i) R)
    (M : ∀ i, Matrix (p i) (q i) R) (B : Matrix (Σ i, m i × q i) l' R) (x : l) (y : l') :
    (A * (blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) * B) x y =
      ∑ i, ∑ k, ∑ r, ∑ s, A x ⟨i, k, r⟩ * M i r s * B ⟨i, k, s⟩ y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun k ↦ ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun s ↦ ?_
  rw [mul_blockDiagonal'_one_kronecker_apply, Finset.sum_mul]

/-- The entries of a product of three matrices whose outer factors are block diagonal with blocks
`M i ⊗ 1` and `L i ⊗ 1`. -/
theorem blockDiagonal'_kronecker_one_mul_mul_blockDiagonal'_kronecker_one_apply {R ι κ : Type*}
    [NonAssocSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m p q : ι → Type*} {m' p' q' : κ → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    [∀ i, Fintype (q i)] [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)] [∀ j, Fintype (p' j)]
    (M : ∀ i, Matrix (p i) (q i) R) (A : Matrix (Σ i, q i × m i) (Σ j, p' j × m' j) R)
    (L : ∀ j, Matrix (p' j) (q' j) R) (i : ι) (r : p i) (k : m i) (j : κ) (s : q' j) (k' : m' j) :
    ((blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (m i) (m i) R)) * A *
        blockDiagonal' fun j ↦ L j ⊗ₖ (1 : Matrix (m' j) (m' j) R)) ⟨i, r, k⟩ ⟨j, s, k'⟩ =
      ∑ t, ∑ u, M i r t * A ⟨i, t, k⟩ ⟨j, u, k'⟩ * L j u s := by
  rw [mul_blockDiagonal'_kronecker_one_apply, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun u ↦ ?_
  rw [blockDiagonal'_kronecker_one_mul_apply, Finset.sum_mul]

/-- The entries of a product of three matrices whose outer factors are block diagonal with blocks
`A i ⊗ B i` and `C j ⊗ D j`: only the block of `X` with the two given labels contributes. -/
theorem blockDiagonal'_kronecker_mul_mul_blockDiagonal'_kronecker_apply {R ι κ : Type*}
    [NonUnitalSemiring R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m m' n n' : ι → Type*} {p p' q q' : κ → Type*} [∀ i, Fintype (m' i)] [∀ i, Fintype (n' i)]
    [∀ j, Fintype (p' j)] [∀ j, Fintype (q' j)] (A : ∀ i, Matrix (m i) (m' i) R)
    (B : ∀ i, Matrix (n i) (n' i) R) (X : Matrix (Σ i, m' i × n' i) (Σ j, p' j × q' j) R)
    (C : ∀ j, Matrix (p' j) (p j) R) (D : ∀ j, Matrix (q' j) (q j) R) (i : ι) (r : m i) (s : n i)
    (j : κ) (t : p j) (u : q j) :
    ((blockDiagonal' fun i ↦ A i ⊗ₖ B i) * X * blockDiagonal' fun j ↦ C j ⊗ₖ D j)
        ⟨i, r, s⟩ ⟨j, t, u⟩ =
      ∑ t', ∑ u', ∑ r', ∑ s',
        A i r r' * B i s s' * X ⟨i, r', s'⟩ ⟨j, t', u'⟩ * C j t' t * D j u' u := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' ((blockDiagonal' fun i ↦ A i ⊗ₖ B i) * X)
    (fun j ↦ C j ⊗ₖ D j) (Sigma.mk i) j) (r, s) (t, u)).trans ?_
  rw [submatrix_blockDiagonal'_mul]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, submatrix_apply, kroneckerMap_apply,
    Finset.sum_mul, mul_assoc]

/-- Relations `M' i * V i = U i * M i` and `L' i * W i = T i * L i` between the two factors in each
block give the same relation between the block diagonal matrices with blocks `M' i ⊗ L' i` and
`M i ⊗ L i`, through the block diagonal matrices with blocks `U i ⊗ T i` and `V i ⊗ W i`. -/
theorem blockDiagonal'_kronecker_mul_eq_mul {R ι : Type*} [NonUnitalCommSemiring R] [Fintype ι]
    [DecidableEq ι] {m m' n n' p p' q q' : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n' i)]
    [∀ i, Fintype (p i)] [∀ i, Fintype (q' i)] {M : ∀ i, Matrix (m i) (n i) R}
    {M' : ∀ i, Matrix (m' i) (n' i) R} {L : ∀ i, Matrix (p i) (q i) R}
    {L' : ∀ i, Matrix (p' i) (q' i) R} {U : ∀ i, Matrix (m' i) (m i) R}
    {V : ∀ i, Matrix (n' i) (n i) R} {T : ∀ i, Matrix (p' i) (p i) R}
    {W : ∀ i, Matrix (q' i) (q i) R} (hM : ∀ i, M' i * V i = U i * M i)
    (hL : ∀ i, L' i * W i = T i * L i) :
    (blockDiagonal' fun i ↦ M' i ⊗ₖ L' i) * (blockDiagonal' fun i ↦ V i ⊗ₖ W i) =
      (blockDiagonal' fun i ↦ U i ⊗ₖ T i) * blockDiagonal' fun i ↦ M i ⊗ₖ L i := by
  simp only [← blockDiagonal'_mul]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [← mul_kronecker_mul_of_commute _ _ _ _ fun _ _ _ _ ↦ Commute.all _ _, hM, hL,
    mul_kronecker_mul_of_commute _ _ _ _ fun _ _ _ _ ↦ Commute.all _ _]

/-- Block diagonal matrices with blocks `1 ⊗ M i` are multiplied blockwise. -/
theorem blockDiagonal'_one_kronecker_mul_blockDiagonal'_one_kronecker {R ι : Type*}
    [NonAssocSemiring R] [Fintype ι] [DecidableEq ι] {m p q r : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Fintype (q i)]
    (M : ∀ i, Matrix (p i) (q i) R) (M' : ∀ i, Matrix (q i) (r i) R) :
    ((blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) *
        blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M' i) =
      blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ (M i * M' i) := by
  ext ⟨i, k, x⟩ ⟨j, l, y⟩
  rw [blockDiagonal'_one_kronecker_mul_apply]
  obtain rfl | hij := eq_or_ne i j
  · simp only [blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.mul_apply]
    obtain rfl | hkl := eq_or_ne k l
    · simp
    · simp [hkl]
  · simp [blockDiagonal'_apply_ne _ _ _ hij]

/-- Block diagonal matrices with blocks `1 ⊗ M i` and `1 ⊗ M' i` are equal exactly when `M i = M' i`
for every `i` for which the index type of the identity matrix is nonempty. -/
theorem blockDiagonal'_one_kronecker_inj {R ι : Type*} [MulZeroOneClass R] [DecidableEq ι]
    {m p q : ι → Type*} [∀ i, DecidableEq (m i)] {M M' : ∀ i, Matrix (p i) (q i) R} :
    (blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M i) =
        (blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M' i) ↔
      ∀ i, Nonempty (m i) → M i = M' i := by
  rw [blockDiagonal'_inj, funext_iff]
  refine forall_congr' fun i ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro h ⟨k⟩
    ext x y
    simpa using congr_fun₂ h (k, x) (k, y)
  · ext ⟨k, x⟩ ⟨l, y⟩
    simp only [kroneckerMap_apply, h ⟨k⟩]

/-- Two listings of the rows and of the columns of a block diagonal matrix with blocks `1 ⊗ M i`
give the same matrix, if they differ by an injective map `π` of the block labels and, in each block,
by an injective map `s i` of the index type of the identity matrix. -/
theorem submatrix_blockDiagonal'_one_kronecker_eq {R ι ι' : Type*} [MulZeroOneClass R]
    [DecidableEq ι] [DecidableEq ι'] {m : ι → Type*} {m' p q : ι' → Type*}
    [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (m' i)] {π : ι → ι'} (hπ : π.Injective)
    {s : ∀ i, m i → m' (π i)} (hs : ∀ i, (s i).Injective) (M : ∀ i, Matrix (p i) (q i) R)
    {k l : Type*} {e' : k → Σ i, m' i × p i} {f' : l → Σ i, m' i × q i}
    {e : k → Σ i, m i × p (π i)} {f : l → Σ i, m i × q (π i)}
    (he : ∀ x, e' x = ⟨π (e x).1, s (e x).1 (e x).2.1, (e x).2.2⟩)
    (hf : ∀ x, f' x = ⟨π (f x).1, s (f x).1 (f x).2.1, (f x).2.2⟩) :
    (blockDiagonal' fun i ↦ (1 : Matrix (m' i) (m' i) R) ⊗ₖ M i).submatrix e' f' =
      (blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) R) ⊗ₖ M (π i)).submatrix e f := by
  obtain rfl : e' = Sigma.map π (fun i ↦ Prod.map (s i) id) ∘ e := funext he
  obtain rfl : f' = Sigma.map π (fun i ↦ Prod.map (s i) id) ∘ f := funext hf
  rw [← submatrix_submatrix, submatrix_blockDiagonal'_sigmaMap _ hπ]
  simp only [← kroneckerMap_submatrix_submatrix, submatrix_one _ (hs _), submatrix_id_id]

end Matrix
