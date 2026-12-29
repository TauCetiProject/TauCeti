/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Congruences of block diagonal matrices

Multiplying a block diagonal matrix by a stack of row blocks multiplies each row block
separately. The form of the block diagonal matrix on two stacks, and in particular the congruence
by one stack, then sums the forms of the individual blocks.
The results cover a pair assembled with `Matrix.fromRows`, an indexed family of matching-size
blocks assembled with `Matrix.rowStack`, and an indexed family of arbitrary-size blocks assembled
along an equivalence `e : (Σ i, S i) ≃ κ` with `Matrix.sigmaStack`.

Congruence by a block diagonal matrix `diag(x, 1)` acts on the first block of a block diagonal
Gram matrix only: if the columns `F` have the Gram matrix `diag(J, B₀)` and `xᴴ J x = S`, then
the columns `F diag(x, 1)` have the Gram matrix `diag(S, B₀)`
(`Matrix.conjTranspose_mul_fromBlocks_mul_mul_fromBlocks`).

For a hermitian form, the columns `(P | Y)` have the Gram matrix `diag(A, D)` exactly when `P` and
`Y` have the Gram matrices `A` and `D` and are orthogonal
(`Matrix.IsHermitian.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff`).
-/

public section

namespace Matrix

/-- The form of a two-block diagonal matrix on two stacked pairs is the sum of the forms of the
blocks: `(V; W)ᴴ diag(A, B) (V'; W') = Vᴴ A V' + Wᴴ B W'`. For `V' = V` and `W' = W`, congruence by
a stacked pair adds the two congruences. -/
theorem conjTranspose_fromRows_mul_fromBlocks_mul_fromRows {R m n j j' : Type*}
    [NonUnitalNonAssocSemiring R] [Star R] [Fintype m] [Fintype n]
    (V : Matrix m j R) (W : Matrix n j R) (A : Matrix m m R) (B : Matrix n n R)
    (V' : Matrix m j' R) (W' : Matrix n j' R) :
    (fromRows V W)ᴴ * fromBlocks A 0 0 B * fromRows V' W' = Vᴴ * A * V' + Wᴴ * B * W' := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Columns `F` with the Gram matrix `diag(J, B₀)` for `B`, multiplied on the right by `diag(x, 1)`
for a matrix `x` with `xᴴ J x = S`, have the Gram matrix `diag(S, B₀)`. -/
theorem conjTranspose_mul_fromBlocks_mul_mul_fromBlocks {R m q n : Type*} [CommSemiring R]
    [StarRing R] [Fintype m] [Fintype q] [Fintype n] [DecidableEq n] {B : Matrix m m R}
    {F : Matrix m (q ⊕ n) R} {J S x : Matrix q q R} {B₀ : Matrix n n R}
    (hF : Fᴴ * B * F = fromBlocks J 0 0 B₀) (hx : xᴴ * J * x = S) :
    (F * fromBlocks x 0 0 (1 : Matrix n n R))ᴴ * B * (F * fromBlocks x 0 0 1) =
      fromBlocks S 0 0 B₀ := by
  have h : (F * fromBlocks x 0 0 (1 : Matrix n n R))ᴴ * B * (F * fromBlocks x 0 0 1) =
      (fromBlocks x 0 0 (1 : Matrix n n R))ᴴ * (Fᴴ * B * F) * fromBlocks x 0 0 1 := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hF, fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, hx]

/-- Two families of columns `P` and `Y` together have the block diagonal Gram matrix `A ⊕ D` for a
Hermitian form `G` exactly when they have the Gram matrices `A` and `D` and are orthogonal. -/
theorem IsHermitian.conjTranspose_fromCols_mul_mul_fromCols_eq_fromBlocks_zero_iff
    {m k n R : Type*} [Fintype m] [Semiring R] [StarRing R] {G : Matrix m m R}
    (hG : G.IsHermitian) {P : Matrix m k R} {Y : Matrix m n R} {A : Matrix k k R}
    {D : Matrix n n R} :
    (fromCols P Y)ᴴ * G * fromCols P Y = Matrix.fromBlocks A 0 0 D ↔
      Pᴴ * G * P = A ∧ Yᴴ * G * Y = D ∧ (Pᴴ * G) * Y = 0 := by
  rw [hG.conjTranspose_fromCols_mul_mul_fromCols, fromBlocks_inj, conjTranspose_eq_zero]
  tauto

/-- Stack a family of matrices `B i : Matrix (S i) ι R` with a common column type along an
equivalence `e : (Σ i, S i) ≃ κ`. -/
def sigmaStack {Ω κ ι R : Type*} {S : Ω → Type*}
    (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) : Matrix κ ι R :=
  of fun r k ↦ B (e.symm r).1 (e.symm r).2 k

/-- An entry of a sigma stack is the corresponding entry of the block selected by `e.symm`. -/
@[simp]
theorem sigmaStack_apply {Ω κ ι R : Type*} {S : Ω → Type*}
    (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) (r : κ) (k : ι) :
    sigmaStack B e r k = B (e.symm r).1 (e.symm r).2 k :=
  (rfl)

/-- Evaluating a sigma stack at `e ⟨i, j⟩` recovers the `(j, k)` entry of block `B i`. -/
theorem sigmaStack_apply_equiv {Ω κ ι R : Type*} {S : Ω → Type*}
    (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) (i : Ω) (j : S i) (k : ι) :
    sigmaStack B e (e ⟨i, j⟩) k = B i j k := by
  rw [sigmaStack_apply, e.symm_apply_apply]

/-- Right multiplication of a sigma stack multiplies every block by the same matrix. -/
@[simp]
theorem sigmaStack_mul {Ω κ ι k R : Type*} [AddCommMonoid R] [Mul R] [Fintype ι]
    {S : Ω → Type*} (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ)
    (C : Matrix ι k R) :
    sigmaStack B e * C = sigmaStack (fun i ↦ B i * C) e := by
  ext r j
  simp only [Matrix.mul_apply, sigmaStack_apply]

/-- The action of a sigma stack on a vector computes the action of each block separately. -/
@[simp]
theorem sigmaStack_mulVec {Ω κ ι R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι]
    {S : Ω → Type*} (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) (v : ι → R) :
    (sigmaStack B e).mulVec v = fun r => (B (e.symm r).1).mulVec v (e.symm r).2 := by
  ext r
  simp [mulVec_apply_eq_sum]

/-- The product of the conjugate transpose of one sigma stack with another sums the
products of the corresponding blocks. -/
theorem conjTranspose_sigmaStack_mul_sigmaStack {Ω κ ι k R : Type*}
    [AddCommMonoid R] [Mul R] [Star R] [Fintype Ω] [Fintype κ]
    {S : Ω → Type*} [∀ i, Fintype (S i)]
    (B : ∀ i : Ω, Matrix (S i) ι R) (C : ∀ i : Ω, Matrix (S i) k R)
    (e : (Σ i, S i) ≃ κ) :
    (sigmaStack B e)ᴴ * sigmaStack C e = ∑ i, (B i)ᴴ * C i := by
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_apply, sigmaStack_apply_equiv]

/-- Left multiplication of `Matrix.sigmaStack B e` by the coordinate projector onto the `i`-th
block keeps block `i` and zeroes all other blocks. -/
theorem diagonal_indicator_one_mul_sigmaStack
    {R Ω κ ι : Type*} [NonAssocSemiring R] [Fintype κ] [DecidableEq κ] [DecidableEq Ω]
    {S : Ω → Type*} (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) (i : Ω) :
    (diagonal (((fun r => (e.symm r).fst) ⁻¹' {i}).indicator 1) : Matrix κ κ R) *
      sigmaStack B e =
      sigmaStack (fun i' => if i' = i then B i' else 0) e := by
  ext r k
  rw [diagonal_mul, sigmaStack_apply, sigmaStack_apply]
  by_cases h : (e.symm r).fst = i <;> simp [h]

/-- If every block `B i` of a `sigmaStack` has surjective `mulVec`, then every standard basis
vector `Pi.single r 1` lies in the range of `(Q i * sigmaStack B e).mulVec` for some `i`, where
`Q i` is the coordinate projector onto the `i`-th block. -/
theorem exists_diagonal_indicator_one_mul_sigmaStack_mulVec_eq_single_of_surjective
    {R Ω κ ι : Type*} [NonAssocSemiring R] [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Ω → Type*} (B : ∀ i : Ω, Matrix (S i) ι R)
    (hsurj : ∀ i, Function.Surjective (B i).mulVec) (e : (Σ i, S i) ≃ κ) (r : κ) :
    ∃ (i : Ω) (ξ : ι → R),
      (diagonal (((fun t => (e.symm t).fst) ⁻¹' {i}).indicator 1) *
        sigmaStack B e).mulVec ξ = Pi.single r 1 := by
  classical
  obtain ⟨⟨i, j⟩, rfl⟩ : ∃ p, e p = r := ⟨e.symm r, e.apply_symm_apply r⟩
  obtain ⟨ξ, hξ⟩ := hsurj i (Pi.single j 1)
  refine ⟨i, ξ, ?_⟩
  rw [diagonal_indicator_one_mul_sigmaStack, sigmaStack_mulVec]
  ext s
  simp only [Pi.single_apply, ← e.symm_apply_eq]
  rcases e.symm s with ⟨i', j'⟩
  by_cases hi : i' = i
  · subst hi
    simp [congrFun hξ j', Pi.single_apply]
  · simp [hi]

/-- Compressing the coordinate projector onto the `i`-th block of `Matrix.sigmaStack B e`
recovers `(B i)ᴴ * B i`. -/
theorem conjTranspose_sigmaStack_mul_diagonal_indicator_one_mul_sigmaStack
    {R Ω κ ι : Type*} [Semiring R] [StarRing R] [Fintype κ] [DecidableEq κ]
    {S : Ω → Type*} [∀ i, Fintype (S i)]
    (B : ∀ i : Ω, Matrix (S i) ι R) (e : (Σ i, S i) ≃ κ) (i : Ω) :
    (sigmaStack B e)ᴴ *
      (diagonal (((fun r => (e.symm r).fst) ⁻¹' {i}).indicator 1) : Matrix κ κ R) *
      sigmaStack B e = (B i)ᴴ * B i := by
  classical
  rw [Matrix.mul_assoc, diagonal_indicator_one_mul_sigmaStack]
  -- Sum over `Σ i, S i` via `e` rather than `conjTranspose_sigmaStack_mul_sigmaStack`,
  -- since `Ω` need not be finite.
  let : Fintype (Σ i, S i) := Fintype.ofEquiv κ e.symm
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
  refine (Fintype.sum_of_injective (Sigma.mk i) sigma_mk_injective _ _
    (fun ⟨i', j'⟩ hp => by
      have hi : i' ≠ i := by rintro rfl; exact hp ⟨j', rfl⟩
      simp [hi])
    (fun j => by simp only [conjTranspose_apply, sigmaStack_apply_equiv, ↓reduceIte])).symm

variable {R m n k ι : Type*}

/-- Stack a family of matrices with common row and column types into a matrix with rows
indexed by pairs of a row and a family index. -/
def rowStack (K : ι → Matrix m n R) : Matrix (m × ι) n R :=
  sigmaStack K ((Equiv.sigmaEquivProd ι m).trans (Equiv.prodComm ι m))

/-- An entry of a row stack is the corresponding entry of the selected row block. -/
@[simp]
theorem rowStack_apply (K : ι → Matrix m n R) (p : m × ι) (j : n) :
    rowStack K p j = K p.2 p.1 j :=
  (rfl)

/-- Right multiplication of a row stack multiplies every row block by the same matrix. -/
@[simp]
theorem rowStack_mul [AddCommMonoid R] [Mul R] [Fintype n]
    (K : ι → Matrix m n R) (B : Matrix n k R) :
    rowStack K * B = rowStack (fun j ↦ K j * B) :=
  sigmaStack_mul K _ B

/-- Left multiplication by a block diagonal matrix acts on each row block separately. -/
@[simp]
theorem blockDiagonal_mul_rowStack [NonUnitalNonAssocSemiring R]
    [Fintype k] [Fintype ι] [DecidableEq ι] (A : ι → Matrix m k R) (K : ι → Matrix k n R) :
    blockDiagonal A * rowStack K = rowStack (fun j ↦ A j * K j) := by
  ext ⟨i, a⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, rowStack_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The product of the conjugate transpose of one row stack with another sums the
products of the corresponding blocks. -/
theorem conjTranspose_rowStack_mul_rowStack [AddCommMonoid R] [Mul R] [Star R]
    [Fintype m] [Fintype ι] (K : ι → Matrix m n R) (L : ι → Matrix m k R) :
    (rowStack K)ᴴ * rowStack L = ∑ j, (K j)ᴴ * L j :=
  conjTranspose_sigmaStack_mul_sigmaStack K L _

/-- Congruence of a block diagonal matrix by a row stack sums the blockwise congruences. -/
theorem conjTranspose_rowStack_mul_blockDiagonal_mul_rowStack [NonUnitalSemiring R] [Star R]
    [Fintype m] [Fintype ι] [DecidableEq ι] (K : ι → Matrix m n R) (A : ι → Matrix m m R) :
    (rowStack K)ᴴ * blockDiagonal A * rowStack K = ∑ j, (K j)ᴴ * A j * K j := by
  simp only [Matrix.mul_assoc, blockDiagonal_mul_rowStack, conjTranspose_rowStack_mul_rowStack]

end Matrix
