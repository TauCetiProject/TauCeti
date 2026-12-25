/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SelfAdjoint
import TauCeti.Data.Matrix.Composition

/-!
# Connection matrices of finite graphs and transport along edges

Fix a simple graph `G` on `V` and a fibre `n × n` of matrices over `α`. A family of *links* is a
`V × V` matrix `A` of `n × n` blocks that is skew-Hermitian as a block matrix, `A j i = -(A i j)ᴴ`,
unitary on the edges of `G` and zero elsewhere. Together with a field `D` of vertex matrices it
assembles into the *connection matrix* `Δ + A` on `n × V`, where `Δ = Matrix.blockDiagonal D` and
the fibre coordinate comes first, as in `Matrix.blockDiagonal`.

The link on an edge `i ~ j` transports a matrix `X` at `j` to `A i j * X * (A i j)ᴴ` at `i`.
The link conditions and their algebraic consequences hold over any star ring `α`. For real or
complex entries (`RCLike`), transport on Hermitian matrices is a real-linear isometry for the
Frobenius norm, inverse to the transport along the reversed edge. The blockwise formulas for the
connection matrix and the edge identities for the links are what computes the self-commutator of
the connection matrix and the Hermitian defect of its square in terms of the transports
(`TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Defect`).

## Main definitions

* `SimpleGraph.IsLinkFamily G A`: `A` is skew-Hermitian as a block matrix, unitary on the edges of
  `G` and zero off them.
* `TauCeti.connectionMatrix D A`: the matrix `Matrix.blockDiagonal D + A` on `n × V`, with the
  fibre coordinate first.
* `SimpleGraph.IsLinkFamily.transport`: for `RCLike` entries, transport along an edge as a
  real-linear isometric equivalence of the Hermitian matrices, for the Frobenius norm.

## Main results

* `TauCeti.connectionMatrix_eq_reindex_comp`: the connection matrix is the flattening of the block
  matrix `diagonal D + A`, with the factors of each index swapped.
* `TauCeti.conjTranspose_connectionMatrix`, `TauCeti.connectionMatrix_mul`,
  `TauCeti.frobenius_norm_sq_connectionMatrix`: the adjoint and products of connection matrices
  are computed blockwise, and the squared Frobenius norm is the sum of the squared block norms.
* `TauCeti.conjTranspose_connectionMatrix_zero_left_of_conjTranspose_eq_neg`: for skew-Hermitian
  links, the link part `A` of the connection matrix satisfies `Aᴴ = -A`.
* `SimpleGraph.IsLinkFamily.swap_mul_self`: on an edge, `A j i * A i j = -1`.
* `SimpleGraph.IsLinkFamily.mul_smul_one_mul_conjTranspose`: transport along an edge fixes the
  scalar matrices.
* `SimpleGraph.IsLinkFamily.transport_symm`: the inverse of transport along `i ~ j` is transport
  along `j ~ i`.
* `SimpleGraph.IsLinkFamily.frobenius_norm_sub_conj_swap`,
  `SimpleGraph.IsLinkFamily.frobenius_norm_add_conj_swap`:
  for `RCLike` entries, reversing an edge preserves `‖X - A i j * Y * (A i j)ᴴ‖` and
  `‖X + A i j * Y * (A i j)ᴴ‖`.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius TauCeti.SelfAdjointMatrix

namespace TauCeti

variable {V n α : Type*} [DecidableEq V]

section Assembly

/-- The connection matrix `Matrix.blockDiagonal D + A` on `n × V` of a field `D` of vertex
matrices and a `V × V` matrix `A` of `n × n` blocks: its block in the fibres over `(i, j)` is
`A i j`, plus `D i` when `i = j`. The fibre coordinate comes first, as in
`Matrix.blockDiagonal`. -/
def connectionMatrix [AddZeroClass α] (D : V → Matrix n n α) (A : Matrix V V (Matrix n n α)) :
    Matrix (n × V) (n × V) α :=
  blockDiagonal D + of fun p q ↦ A p.2 q.2 p.1 q.1

/-- The entries of the connection matrix: the entry of `D i` on the diagonal fibres, plus the
entry of the block `A i j`. -/
@[simp]
theorem connectionMatrix_apply [AddZeroClass α] (D : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) (a b : n) (i j : V) :
    connectionMatrix D A (a, i) (b, j) = (if i = j then D i a b else 0) + A i j a b := by
  simp [connectionMatrix, blockDiagonal_apply]

/-- The connection matrix is the flattening `Matrix.comp` of the block matrix `diagonal D + A`,
reindexed so that the fibre coordinate comes first. -/
theorem connectionMatrix_eq_reindex_comp [AddZeroClass α] (D : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) :
    connectionMatrix D A =
      reindex (Equiv.prodComm V n) (Equiv.prodComm V n) (comp V V n n α (diagonal D + A)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [connectionMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Without links, the connection matrix is the block diagonal matrix of the field. -/
@[simp]
theorem connectionMatrix_zero_right [AddZeroClass α] (D : V → Matrix n n α) :
    connectionMatrix D 0 = blockDiagonal D := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij
    simp [connectionMatrix_apply]
  · simp [connectionMatrix_apply, blockDiagonal_apply, hij]

/-- The connection matrix is additive in the field and the links together. -/
@[simp]
theorem connectionMatrix_add [AddCommMonoid α] (D D' : V → Matrix n n α)
    (A A' : Matrix V V (Matrix n n α)) :
    connectionMatrix (D + D') (A + A') = connectionMatrix D A + connectionMatrix D' A' := by
  rw [connectionMatrix, connectionMatrix, connectionMatrix, blockDiagonal_add,
    add_add_add_comm, of_add_of]
  simp only [Pi.add_def, Matrix.add_apply]

/-- The connection matrix of the negated field and links is the negated connection matrix. -/
@[simp]
theorem connectionMatrix_neg [AddCommGroup α] (D : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) :
    connectionMatrix (-D) (-A) = -connectionMatrix D A := by
  rw [connectionMatrix, connectionMatrix, blockDiagonal_neg, neg_add, neg_of]
  simp only [Pi.neg_def, Matrix.neg_apply]

/-- The connection matrix is subtractive in the field and the links together. -/
@[simp]
theorem connectionMatrix_sub [AddCommGroup α] (D D' : V → Matrix n n α)
    (A A' : Matrix V V (Matrix n n α)) :
    connectionMatrix (D - D') (A - A') = connectionMatrix D A - connectionMatrix D' A' := by
  rw [sub_eq_add_neg D, sub_eq_add_neg A, connectionMatrix_add, connectionMatrix_neg,
    ← sub_eq_add_neg]

/-- The adjoint of the connection matrix is the connection matrix of the adjoint field and the
adjoint block matrix of links. -/
@[simp]
theorem conjTranspose_connectionMatrix [AddMonoid α] [StarAddMonoid α] (D : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) :
    (connectionMatrix D A)ᴴ = connectionMatrix (fun i ↦ (D i)ᴴ) Aᴴ := by
  rw [connectionMatrix_eq_reindex_comp, connectionMatrix_eq_reindex_comp, conjTranspose_reindex,
    conjTranspose_comp', conjTranspose_add, diagonal_conjTranspose, Pi.star_def]
  simp only [star_eq_conjTranspose]

/-- If the block matrix of links is skew-Hermitian, so is the link part `connectionMatrix 0 A` of
the connection matrix. -/
theorem conjTranspose_connectionMatrix_zero_left_of_conjTranspose_eq_neg [AddCommGroup α]
    [StarAddMonoid α] {A : Matrix V V (Matrix n n α)} (hA : Aᴴ = -A) :
    (connectionMatrix 0 A)ᴴ = -connectionMatrix 0 A := by
  rw [conjTranspose_connectionMatrix, hA, ← connectionMatrix_neg, neg_zero]
  congr 1
  ext i : 1
  simp

variable [Fintype V] [Fintype n]

/-- **Block multiplication of connection matrices.** The product of the connection matrices of
`(D, A)` and `(E, B)` has field `D i * E i` and links `diagonal D * B + A * diagonal E + A * B`. -/
theorem connectionMatrix_mul [NonUnitalNonAssocSemiring α] (D E : V → Matrix n n α)
    (A B : Matrix V V (Matrix n n α)) :
    connectionMatrix D A * connectionMatrix E B =
      connectionMatrix (fun i ↦ D i * E i) (diagonal D * B + A * diagonal E + A * B) := by
  simp only [connectionMatrix_eq_reindex_comp, reindex_apply, submatrix_mul_equiv, ← comp_mul]
  congr 2
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, diagonal_mul_diagonal]
  abel

/-- Multiplying the connection matrix on the left by the block diagonal matrix of `E` multiplies
the field and the rows of links by `E`. -/
theorem blockDiagonal_mul_connectionMatrix [NonUnitalNonAssocSemiring α] (E D : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) :
    blockDiagonal E * connectionMatrix D A =
      connectionMatrix (fun i ↦ E i * D i) (diagonal E * A) := by
  rw [← connectionMatrix_zero_right, connectionMatrix_mul, Matrix.zero_mul, Matrix.zero_mul,
    add_zero, add_zero]

/-- Multiplying the connection matrix on the right by the block diagonal matrix of `E` multiplies
the field and the columns of links by `E`. -/
theorem connectionMatrix_mul_blockDiagonal [NonUnitalNonAssocSemiring α] (D E : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) :
    connectionMatrix D A * blockDiagonal E =
      connectionMatrix (fun i ↦ D i * E i) (A * diagonal E) := by
  rw [← connectionMatrix_zero_right E, connectionMatrix_mul, Matrix.mul_zero, Matrix.mul_zero,
    add_zero, zero_add]

/-- The squared Frobenius norm of the connection matrix is the sum of the squared Frobenius norms
of its blocks. -/
theorem frobenius_norm_sq_connectionMatrix [SeminormedAddCommGroup α] (D : V → Matrix n n α)
    (A : Matrix V V (Matrix n n α)) :
    ‖connectionMatrix D A‖ ^ 2 = ∑ i, ∑ j, ‖(diagonal D + A) i j‖ ^ 2 := by
  have hblock (i j : V) :
      (comp V V n n α (diagonal D + A)).submatrix (Prod.mk i) (Prod.mk j) =
        (diagonal D + A) i j := by
    ext k l
    rw [submatrix_apply, comp_apply]
  rw [connectionMatrix_eq_reindex_comp, reindex_apply, frobenius_norm_submatrix_equiv,
    frobenius_norm_sq_eq_sum_submatrix_prod]
  simp only [hblock]

end Assembly

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V n : Type*} [Fintype n] [DecidableEq n]

section Link

variable {α : Type*} [Ring α] [StarRing α]

/-- A family of links on the edges of `G`: a `V × V` matrix `A` of `n × n` blocks that is
skew-Hermitian as a block matrix, so `A j i = -(A i j)ᴴ`, whose blocks are unitary on the edges
of `G` and zero off them. -/
structure IsLinkFamily (G : SimpleGraph V) (A : Matrix V V (Matrix n n α)) : Prop where
  /-- The block matrix of links is skew-Hermitian: `A j i = -(A i j)ᴴ`. -/
  conjTranspose_eq_neg : Aᴴ = -A
  /-- The link on an edge is unitary. -/
  mem_unitary ⦃i j : V⦄ : G.Adj i j → A i j ∈ unitary (Matrix n n α)
  /-- There are no links off the edges. -/
  apply_eq_zero ⦃i j : V⦄ : ¬G.Adj i j → A i j = 0

namespace IsLinkFamily

variable {G : SimpleGraph V} {A : Matrix V V (Matrix n n α)}

/-- Reversing a link negates its adjoint. -/
theorem apply_swap (hA : G.IsLinkFamily A) (i j : V) : A j i = -(A i j)ᴴ := by
  have h := congr_fun (congr_fun hA.conjTranspose_eq_neg i) j
  rw [conjTranspose_apply, star_eq_conjTranspose, Matrix.neg_apply] at h
  rw [← conjTranspose_conjTranspose (A j i), h, conjTranspose_neg]

/-- The link on an edge is an isometry. -/
theorem conjTranspose_mul_self (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j) :
    (A i j)ᴴ * A i j = 1 :=
  Unitary.star_mul_self_of_mem (hA.mem_unitary h)

/-- The link on an edge is a coisometry. -/
theorem mul_conjTranspose_self (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j) :
    A i j * (A i j)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem (hA.mem_unitary h)

/-- Transport along an edge fixes the scalar matrices `c • 1`. -/
theorem mul_smul_one_mul_conjTranspose {R : Type*} [Monoid R] [DistribMulAction R α]
    [IsScalarTower R α α] [SMulCommClass R α α] (hA : G.IsLinkFamily A) {i j : V}
    (h : G.Adj i j) (c : R) :
    A i j * (c • 1) * (A i j)ᴴ = c • 1 := by
  rw [mul_smul_one, smul_mul_assoc, hA.mul_conjTranspose_self h]

/-- Following an edge and coming back multiplies by `-1`: `A j i * A i j = -1`. -/
theorem swap_mul_self (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j) :
    A j i * A i j = -1 := by
  rw [hA.apply_swap i j, neg_mul, hA.conjTranspose_mul_self h]

/-- Transport along an edge followed by transport back is the identity. -/
theorem conj_swap_conj (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j) (X : Matrix n n α) :
    A j i * (A i j * X * (A i j)ᴴ) * (A j i)ᴴ = X := by
  simp only [hA.apply_swap i j, conjTranspose_neg, conjTranspose_conjTranspose, neg_mul, mul_neg,
    neg_neg, Matrix.mul_assoc, hA.conjTranspose_mul_self h, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hA.conjTranspose_mul_self h, Matrix.one_mul]

end IsLinkFamily

end Link

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {G : SimpleGraph V} {A : Matrix V V (Matrix n n 𝕜)}

namespace IsLinkFamily

/-- Transport along an edge preserves the Frobenius norm. -/
theorem frobenius_norm_conj (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (X : Matrix n n 𝕜) :
    ‖A i j * X * (A i j)ᴴ‖ = ‖X‖ :=
  UnitaryGroup.frobenius_norm_conj ⟨A i j, hA.mem_unitary h⟩ X

/-- Reversing an edge preserves the distance between a matrix and the transport of another:
`‖X - Tᵢⱼ Y‖ = ‖Y - Tⱼᵢ X‖`. -/
theorem frobenius_norm_sub_conj_swap (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (X Y : Matrix n n 𝕜) :
    ‖X - A i j * Y * (A i j)ᴴ‖ = ‖Y - A j i * X * (A j i)ᴴ‖ := by
  rw [← hA.frobenius_norm_conj h.symm, Matrix.mul_sub, Matrix.sub_mul, hA.conj_swap_conj h,
    norm_sub_rev]

/-- Reversing an edge preserves the norm of the sum of a matrix and the transport of another:
`‖X + Tᵢⱼ Y‖ = ‖Y + Tⱼᵢ X‖`. -/
theorem frobenius_norm_add_conj_swap (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (X Y : Matrix n n 𝕜) :
    ‖X + A i j * Y * (A i j)ᴴ‖ = ‖Y + A j i * X * (A j i)ᴴ‖ := by
  rw [← hA.frobenius_norm_conj h.symm, Matrix.mul_add, Matrix.add_mul, hA.conj_swap_conj h,
    add_comm]

/-- On an edge, `‖A i j * Y - X * A i j‖ = ‖X - A i j * Y * (A i j)ᴴ‖`: right multiplication by
the unitary link turns the transport defect into a commutator defect. -/
theorem frobenius_norm_mul_sub_mul (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (X Y : Matrix n n 𝕜) :
    ‖A i j * Y - X * A i j‖ = ‖X - A i j * Y * (A i j)ᴴ‖ := by
  have : A i j * Y - X * A i j = (A i j * Y * (A i j)ᴴ - X) * A i j := by
    rw [Matrix.sub_mul, Matrix.mul_assoc _ (A i j)ᴴ, hA.conjTranspose_mul_self h, Matrix.mul_one]
  rw [this, norm_sub_rev]
  exact UnitaryGroup.frobenius_norm_mul_right ⟨A i j, hA.mem_unitary h⟩ _

/-- On an edge, `‖X * A i j + A i j * Y‖ = ‖X + A i j * Y * (A i j)ᴴ‖`: right multiplication by
the unitary link turns the transport sum into an anticommutator. -/
theorem frobenius_norm_mul_add_mul (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (X Y : Matrix n n 𝕜) :
    ‖X * A i j + A i j * Y‖ = ‖X + A i j * Y * (A i j)ᴴ‖ := by
  have : X * A i j + A i j * Y = (X + A i j * Y * (A i j)ᴴ) * A i j := by
    rw [Matrix.add_mul, Matrix.mul_assoc _ (A i j)ᴴ, hA.conjTranspose_mul_self h, Matrix.mul_one]
  rw [this]
  exact UnitaryGroup.frobenius_norm_mul_right ⟨A i j, hA.mem_unitary h⟩ _

/-- Transport along the edge `i ~ j`, `X ↦ A i j * X * (A i j)ᴴ`, as a real-linear isometric
equivalence of the Hermitian `n × n` matrices with the Frobenius norm: the unitary conjugation
`Matrix.UnitaryGroup.selfAdjointConj` by the link. Its inverse is transport along `j ~ i`
(`SimpleGraph.IsLinkFamily.transport_symm`). -/
def transport (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j) :
    selfAdjoint.submodule ℝ (Matrix n n 𝕜) ≃ₗᵢ[ℝ] selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
  UnitaryGroup.selfAdjointConj ⟨A i j, hA.mem_unitary h⟩

/-- Transport along an edge conjugates by the link. -/
@[simp]
theorem coe_transport_apply (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (hA.transport h X : Matrix n n 𝕜) = A i j * X * (A i j)ᴴ :=
  UnitaryGroup.coe_selfAdjointConj_apply _ X

/-- The inverse of transport along `i ~ j` is transport along `j ~ i`. -/
@[simp]
theorem transport_symm (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j) :
    (hA.transport h).symm = hA.transport h.symm :=
  LinearIsometryEquiv.ext fun X ↦ Subtype.ext <| by
    refine (UnitaryGroup.coe_selfAdjointConj_symm_apply _ X).trans ?_
    rw [coe_transport_apply, hA.apply_swap i j, conjTranspose_neg, conjTranspose_conjTranspose,
      neg_mul, neg_mul_neg]

end IsLinkFamily

end RCLike

end SimpleGraph
