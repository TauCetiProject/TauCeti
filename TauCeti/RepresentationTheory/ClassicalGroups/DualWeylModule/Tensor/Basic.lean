/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The tensor embedding of a Weyl module

Let `R` be a commutative ring, `μ` a Young diagram and `y` the `N × n` matrix of variables, with
`n ≥ μ.colLen 0`. The standard bideterminants `b_U`, over the semistandard tableaux `U` of shape
`μ` in the letters `0, …, N - 1`, form a basis of the dual Weyl module
(`TauCeti.DualWeylModule.standardBasis`); the Weyl module is `R ^ BoundedSSYT N μ`, read as the
linear functionals on it, and a matrix acts on it through its Schur matrix
(`TauCeti.DualWeylModule.schurMatrix`). This file embeds the Weyl module into a tensor product of
exterior powers, compatibly with the actions of matrices.

A *column-strict filling* `S` of `μ` (`TauCeti.ColumnStrictFilling N μ`) assigns to each column `j`
of `μ` a set `S j` of `μ.colLen j` letters, listed increasingly down the column. These index the
basis tensors of the tensor product over the columns `j` of the exterior powers
`⋀^{μ.colLen j} R^N`. The bideterminant `Π_S` of such a filling is the product over the columns of
the minors of `y` on the rows `S j` and the first `μ.colLen j` columns. Its coordinates in the
standard basis form the **tensor embedding** `ι = TauCeti.DualWeylModule.tensorEmbedding R N μ`:
`Π_S = ∑ U, ι S U • b_U`. The entries are integers, the same over every ring. Semistandard tableaux
have strictly increasing columns, and their rows of `ι` are the rows of the identity matrix, so `ι`
is injective. A matrix `g` acts on the tensors by the product over the columns of its compound
matrices (`TauCeti.DualWeylModule.tensorCompound μ g`), and the Cauchy–Binet formula gives
`ι * S(g) = Λ(g) * ι`.

## Main definitions

* `TauCeti.DualWeylModule.tensorEmbedding R N μ`: the coordinates of the bideterminants of
  column-strict fillings in the standard basis.
* `TauCeti.DualWeylModule.tensorCompound μ g`: the action of `g` on the tensors, the product over
  the columns of its compound matrices.

## Main results

* `TauCeti.DualWeylModule.bideterminant_filling_eq_sum` and
  `TauCeti.DualWeylModule.tensorEmbedding_eq_iff`: the expansion that defines the tensor
  embedding, and its uniqueness.
* `TauCeti.DualWeylModule.tensorEmbedding_mulVec_evalVector_apply`: evaluated at a matrix `z`,
  the expansion reads `Π_S(z) = (ι *ᵥ ev_z) S`, with `ev_z` the evaluation vector of `z`.
* `TauCeti.DualWeylModule.tensorEmbedding_map`: base change; the entries are integers.
* `TauCeti.DualWeylModule.submatrix_tensorEmbedding_ofBoundedSSYT`,
  `TauCeti.DualWeylModule.tensorEmbedding_mulVec_ofBoundedSSYT`,
  `TauCeti.DualWeylModule.tensorEmbedding_mulVec_injective`, and
  `TauCeti.DualWeylModule.tensorEmbedding_mul_left_cancel`: the rows of the semistandard
  tableaux form the identity matrix, so the embedding is injective and left-cancellable.
* `TauCeti.DualWeylModule.tensorCompound_eq_kroneckerPi`,
  `TauCeti.DualWeylModule.tensorCompound_one`, `TauCeti.DualWeylModule.tensorCompound_diagonal`,
  and `TauCeti.DualWeylModule.tensorCompound_mul`: `Λ(g)` is the Kronecker product of the column
  compounds, `Λ(1) = 1`, `Λ(diagonal d)` is diagonal, and `Λ(g * h) = Λ(g) * Λ(h)`.
* `TauCeti.DualWeylModule.tensorCompound_map`: the action on tensors commutes with base change.
* `TauCeti.DualWeylModule.tensorEmbedding_mul_schurMatrix`: `ι * S(g) = Λ(g) * ι`.

## References

* K. Akin, D. A. Buchsbaum, J. Weyman, *Schur functors and Schur complexes*, Adv. Math. **44**
  (1982), 207-278: the embedding of the Weyl module into tensor products of exterior powers.

The tensor embedding and its intertwining property follow the route of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), which proves
these statements in `src/Lib/GLn/SchurModule/TensorModel.lean` (`New.fillingMatrix`,
`New.minorsMatrix`, `New.fillingMatrixOver_mul_schur`, `New.exists_fillingMatrix_leftInverse`),
where it is set up for the semi-invariants of a Borel subgroup and a basis that is not identified
with the semistandard tableaux.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram}

open ColumnStrictFilling

/-! ### The tensor embedding -/

variable (R N μ) in
/-- The **tensor embedding** of the Weyl module: the entry at a column-strict filling `S` and a
semistandard tableau `U` is the coordinate at `b_U` of the bideterminant `Π_S` of `S` in the
standard basis, read off in the matrix of variables with `μ.colLen 0` columns
(`TauCeti.DualWeylModule.bideterminant_filling_eq_sum`). -/
noncomputable def tensorEmbedding : Matrix (ColumnStrictFilling N μ) (BoundedSSYT N μ) R :=
  Matrix.of fun S U ↦ (standardBasis R N (n := μ.colLen 0) le_rfl).repr
    ⟨bideterminant R μ le_rfl S.filling, bideterminant_mem_dualWeylModule R μ le_rfl _⟩ U

theorem tensorEmbedding_apply (S : ColumnStrictFilling N μ) (U : BoundedSSYT N μ) :
    tensorEmbedding R N μ S U = (standardBasis R N (n := μ.colLen 0) le_rfl).repr
      ⟨bideterminant R μ le_rfl S.filling, bideterminant_mem_dualWeylModule R μ le_rfl _⟩ U :=
  (rfl)

/-- **The tensor embedding expands the bideterminants of column-strict fillings.** For the `N × n`
matrix of variables, `n ≥ μ.colLen 0`: `Π_S = ∑ U, ι S U • b_U`. -/
theorem bideterminant_filling_eq_sum (hμ : μ.colLen 0 ≤ n) (S : ColumnStrictFilling N μ) :
    bideterminant R μ hμ S.filling =
      ∑ U, tensorEmbedding R N μ S U • bideterminant R μ hμ (ssytFilling U) := by
  have h := congrArg Subtype.val ((standardBasis R N (n := μ.colLen 0) le_rfl).sum_repr
    ⟨bideterminant R μ le_rfl S.filling, bideterminant_mem_dualWeylModule R μ le_rfl _⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_standardBasis] at h
  rw [← rename_bideterminant R μ le_rfl hμ, ← h, map_sum]
  simp only [map_smul, rename_bideterminant, tensorEmbedding_apply]

/-- **The tensor embedding evaluates the bideterminants of column-strict fillings**: at a matrix
`z` with `n ≥ μ.colLen 0` columns, `Π_S(z) = (ι *ᵥ ev_z) S`, with `ev_z` the evaluation vector
of `z`. -/
theorem tensorEmbedding_mulVec_evalVector_apply (hμ : μ.colLen 0 ≤ n)
    (z : Matrix (Fin N) (Fin n) R) (S : ColumnStrictFilling N μ) :
    (tensorEmbedding R N μ *ᵥ evalVector μ hμ z) S =
      eval (fun p ↦ z p.1 p.2) (bideterminant R μ hμ S.filling) := by
  simp [bideterminant_filling_eq_sum hμ, mulVec, dotProduct, smul_eval]

/-- **Uniqueness of the tensor embedding.** For any number `n ≥ μ.colLen 0` of columns of the
matrix of variables, the tensor embedding is the only matrix `A` with `Π_S = ∑ U, A S U • b_U` for
every column-strict filling `S`. -/
theorem tensorEmbedding_eq_iff (hμ : μ.colLen 0 ≤ n)
    {A : Matrix (ColumnStrictFilling N μ) (BoundedSSYT N μ) R} :
    tensorEmbedding R N μ = A ↔ ∀ S, bideterminant R μ hμ S.filling =
      ∑ U, A S U • bideterminant R μ hμ (ssytFilling U) := by
  refine ⟨fun h S ↦ h ▸ bideterminant_filling_eq_sum hμ S, fun h ↦ ?_⟩
  ext S U
  refine congrFun
    ((linearIndependent_bideterminant_ssytFilling R N μ hμ).fintypeLinearCombination_injective ?_) U
  simp only [Fintype.linearCombination_apply, ← bideterminant_filling_eq_sum hμ, ← h S]

/-- **Base change.** The tensor embedding commutes with every homomorphism of commutative rings
`φ : R → S`, applied entrywise. In particular its entries are integers: it is the image of the
tensor embedding over `ℤ`. -/
theorem tensorEmbedding_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (tensorEmbedding R N μ).map φ = tensorEmbedding S N μ := by
  symm
  rw [tensorEmbedding_eq_iff le_rfl]
  intro T
  have h := congrArg (MvPolynomial.map φ) (bideterminant_filling_eq_sum (R := R) le_rfl T)
  rw [map_bideterminant, map_sum] at h
  simpa only [smul_eq_C_mul, map_mul, map_C, map_bideterminant, Matrix.map_apply] using h

/-- The tensor embedding has integer entries, so its conjugate transpose equals its transpose
over every commutative star ring. -/
@[simp]
theorem conjTranspose_tensorEmbedding [StarRing R] :
    (tensorEmbedding R N μ)ᴴ = (tensorEmbedding R N μ)ᵀ := by
  rw [← tensorEmbedding_map (Int.castRingHom R)]
  exact Matrix.conjTranspose_map_intCast _

/-- **The rows of the semistandard tableaux form the identity matrix.** The bideterminant of the
column-strict filling of a semistandard tableau `U` is the standard bideterminant `b_U`. -/
@[simp]
theorem submatrix_tensorEmbedding_ofBoundedSSYT [DecidableEq (BoundedSSYT N μ)] :
    (tensorEmbedding R N μ).submatrix ofBoundedSSYT id = 1 := by
  ext U V
  have h : (⟨bideterminant R μ le_rfl (ofBoundedSSYT U).filling,
      bideterminant_mem_dualWeylModule R μ le_rfl _⟩ :
        dualWeylModule R N fun s : Fin (μ.colLen 0) ↦ μ.rowLen s) =
      standardBasis R N le_rfl U :=
    Subtype.ext (by rw [coe_standardBasis, filling_ofBoundedSSYT])
  rw [submatrix_apply, id_eq, tensorEmbedding_apply, h, Module.Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- Restricting an embedded tensor to its semistandard rows recovers its Weyl coordinates. -/
@[simp]
theorem tensorEmbedding_mulVec_ofBoundedSSYT (v : BoundedSSYT N μ → R) (U : BoundedSSYT N μ) :
    (tensorEmbedding R N μ *ᵥ v) (ofBoundedSSYT U) = v U := by
  classical
  simpa only [submatrix_id_id, submatrix_tensorEmbedding_ofBoundedSSYT, one_mulVec] using
    (submatrix_mulVec_apply (tensorEmbedding R N μ) ofBoundedSSYT id v U).symm

/-- **The tensor embedding is injective**: it has the left inverse that keeps the rows of the
semistandard tableaux. -/
theorem tensorEmbedding_mulVec_injective :
    Function.Injective (tensorEmbedding R N μ).mulVec := by
  intro v w hvw
  funext U
  simpa only [tensorEmbedding_mulVec_ofBoundedSSYT] using congrFun hvw (ofBoundedSSYT U)

/-- Left cancellation for matrix multiplication by `tensorEmbedding R N μ`. -/
theorem tensorEmbedding_mul_left_cancel {ι : Type*}
    {A B : Matrix (BoundedSSYT N μ) ι R}
    (h : tensorEmbedding R N μ * A = tensorEmbedding R N μ * B) : A = B :=
  Matrix.mul_left_cancel_of_mulVec_injective tensorEmbedding_mulVec_injective h

/-! ### The action on tensors -/

variable (μ) in
/-- The action of a matrix `g : Matrix (Fin N') (Fin N) R` on the tensors over the columns of `μ`:
the entry at the column-strict fillings `S` (in `N'` letters) and `T` (in `N` letters) is the
product over the columns `j` of `μ` of the minors of `g` on the rows `S j` and the columns `T j`,
the matrix of `⨂ⱼ ⋀^{μ.colLen j} g` in the basis tensors. -/
noncomputable def tensorCompound (g : Matrix (Fin N') (Fin N) R) :
    Matrix (ColumnStrictFilling N' μ) (ColumnStrictFilling N μ) R :=
  Matrix.of fun S T ↦ ∏ j : Fin (μ.rowLen 0), g.compound (μ.colLen j) (S j) (T j)

theorem tensorCompound_apply (g : Matrix (Fin N') (Fin N) R) (S : ColumnStrictFilling N' μ)
    (T : ColumnStrictFilling N μ) :
    tensorCompound μ g S T = ∏ j : Fin (μ.rowLen 0), g.compound (μ.colLen j) (S j) (T j) :=
  (rfl)

/-- The tensor compound `Λ(g)` is the Kronecker product over the columns of `μ` of the column
compounds `g.compound (μ.colLen j)`. -/
theorem tensorCompound_eq_kroneckerPi (g : Matrix (Fin N') (Fin N) R) :
    tensorCompound μ g =
      Matrix.kroneckerPi fun j : Fin (μ.rowLen 0) ↦ g.compound (μ.colLen j) := by
  ext S T
  simp [tensorCompound_apply, Matrix.kroneckerPi_apply]

/-- **Base change.** The action on tensors commutes with every homomorphism of commutative rings
`φ : R → S`, applied entrywise. -/
theorem tensorCompound_map {S : Type*} [CommRing S] (φ : R →+* S) (g : Matrix (Fin N') (Fin N) R) :
    tensorCompound μ (g.map φ) = (tensorCompound μ g).map φ := by
  ext T U
  simp only [tensorCompound_apply, compound_map, Matrix.map_apply, map_prod]

/-- The identity matrix acts on the tensors as the identity. -/
@[simp]
theorem tensorCompound_one [DecidableEq (ColumnStrictFilling N μ)] :
    tensorCompound μ (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  ext S T
  simp [tensorCompound_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- A diagonal matrix acts diagonally on the tensors, by the product of its entries over all
columns of the filling. -/
@[simp]
theorem tensorCompound_diagonal [DecidableEq (ColumnStrictFilling N μ)] (d : Fin N → R) :
    tensorCompound μ (diagonal d) =
      diagonal fun S : ColumnStrictFilling N μ ↦
        ∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin N)), d i := by
  classical
  rw [tensorCompound_eq_kroneckerPi]
  simp_rw [Matrix.compound_diagonal]
  convert Matrix.kroneckerPi_diagonal (fun j : Fin (μ.rowLen 0) ↦
    fun s : Set.powersetCard (Fin N) (μ.colLen j) ↦ ∏ i ∈ (s : Finset (Fin N)), d i)

/-- **The action on tensors is multiplicative**, for rectangular matrices too: by the Cauchy–Binet
formula `Matrix.compound_mul` in each column. -/
@[simp]
theorem tensorCompound_mul {N'' : ℕ} (g : Matrix (Fin N'') (Fin N') R)
    (h : Matrix (Fin N') (Fin N) R) :
    tensorCompound μ (g * h) = tensorCompound μ g * tensorCompound μ h := by
  ext S T
  simp only [tensorCompound_apply, compound_mul, Matrix.mul_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib]

/-- The action on tensors commutes with transposition. -/
@[simp]
theorem tensorCompound_transpose (g : Matrix (Fin N') (Fin N) R) :
    (tensorCompound μ g)ᵀ = tensorCompound μ gᵀ := by
  ext T S
  simp only [transpose_apply, tensorCompound_apply, ← compound_transpose g]

/-- The tensor action commutes with conjugate transposition. -/
@[simp]
theorem tensorCompound_conjTranspose [StarRing R] (g : Matrix (Fin N') (Fin N) R) :
    (tensorCompound μ g)ᴴ = tensorCompound μ gᴴ := by
  simp only [tensorCompound_eq_kroneckerPi, conjTranspose_kroneckerPi, compound_conjTranspose]

/-- **Substitution in the bideterminant of a column-strict filling.** For the `N × n` matrix of
variables `y`, `n ≥ μ.colLen 0`: `Π_S(g * y) = ∑ T, Λ(g) S T • Π_T(y)`, by the Cauchy–Binet
formula in each column. -/
theorem mvPolynomialMulLeft_bideterminant_filling (hμ : μ.colLen 0 ≤ n)
    (g : Matrix (Fin N') (Fin N) R) (S : ColumnStrictFilling N' μ) :
    mvPolynomialMulLeft g (bideterminant R μ hμ S.filling) =
      ∑ T, tensorCompound μ g S T • bideterminant R μ hμ T.filling := by
  simp only [bideterminant_filling, map_prod, mvPolynomialMulLeft_mvPolynomialMinor_eq_sum,
    prod_univ_sum, Fintype.piFinset_univ, tensorCompound_apply, smul_eq_C_mul, map_prod,
    prod_mul_distrib, compound_apply]

/-- **The tensor embedding intertwines the Schur matrices with the action on tensors**:
`ι * S(g) = Λ(g) * ι` for every rectangular matrix `g`. -/
theorem tensorEmbedding_mul_schurMatrix (g : Matrix (Fin N') (Fin N) R) :
    tensorEmbedding R N' μ * schurMatrix μ g = tensorCompound μ g * tensorEmbedding R N μ := by
  ext S V
  refine congrFun ((linearIndependent_bideterminant_ssytFilling R N μ
    (le_refl (μ.colLen 0))).fintypeLinearCombination_injective ?_) V
  have h₁ := congrArg (mvPolynomialMulLeft g)
    (bideterminant_filling_eq_sum (R := R) (le_refl (μ.colLen 0)) S)
  rw [mvPolynomialMulLeft_bideterminant_filling, map_sum] at h₁
  simp only [map_smul, mvPolynomialMulLeft_bideterminant μ le_rfl g,
    bideterminant_filling_eq_sum le_rfl, Finset.smul_sum, smul_smul] at h₁
  rw [Finset.sum_comm] at h₁
  conv_rhs at h₁ => rw [Finset.sum_comm]
  simp only [← Finset.sum_smul] at h₁
  simp only [Fintype.linearCombination_apply, Matrix.mul_apply, h₁]

end DualWeylModule

end TauCeti
