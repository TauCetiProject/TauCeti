/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation

/-!
# The Gram matrix of a Weyl module

Let `R` be a commutative ring, `μ` a Young diagram and `y` the `N × n` matrix of variables, with
`n ≥ μ.colLen 0`. The standard bideterminants `b_U`, over the semistandard tableaux `U` of shape
`μ` in the letters `0, …, N - 1`, form a basis of the dual Weyl module
(`TauCeti.DualWeylModule.standardBasis`); the Weyl module is `R ^ BoundedSSYT N μ`, read as the
linear functionals on it, and a matrix acts on it through its Schur matrix
(`TauCeti.DualWeylModule.schurMatrix`). This file puts an integral, symmetric, positive definite
and contravariant form on the Weyl module.

**The tensor embedding.** A *column-strict filling* `S` of `μ` (`ColumnStrictFilling N μ`) assigns
to each column `j` of `μ` a set `S j` of `μ.colLen j` letters, listed increasingly down the column.
These index the basis tensors of the tensor product over the columns `j` of the exterior powers
`⋀^{μ.colLen j} R^N`. The bideterminant `Π_S` of such a filling is the product over the columns of
the minors of `y` on the rows `S j` and the first `μ.colLen j` columns. Its coordinates in the
standard basis form the **tensor embedding**
`ι = TauCeti.DualWeylModule.tensorEmbedding R N μ`: `Π_S = ∑ U, ι S U • b_U`. The entries are
integers, the same over every ring. Semistandard tableaux have strictly increasing columns, and
their rows of `ι` are the rows of the identity matrix, so `ι` is injective. A matrix `g` acts on
the tensors by the product over the columns of its compound matrices
(`TauCeti.DualWeylModule.tensorCompound μ g`), and the Cauchy–Binet formula gives
`ι * S(g) = Λ(g) * ι`.

**The Gram matrix.** The **Weyl kernel** `K(x, y)` of two `N × n` matrices is the product over the
columns `j` of `μ` of the leading `μ.colLen j` minors of `yᵀ * x`. By the Cauchy–Binet formula it
is `∑ S, Π_S(x) * Π_S(y)`; expanding each `Π_S` in the standard basis gives
`K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)` for the **Gram matrix** `G = ιᵀ * ι`
(`TauCeti.DualWeylModule.gramMatrix R N μ`), `ev_x` the values of the standard bideterminants at
`x` (`TauCeti.DualWeylModule.evalVector`). Over an infinite integral domain, `ℤ` for instance,
`G` is the only matrix with this property. It is symmetric, positive definite over `ℤ`, `ℚ`, `ℝ`
and `ℂ` (indeed over every ordered star ring in which `star x * x > 0` for `x ≠ 0`), and it makes
`g` and its
transpose adjoint: `G * S(g) = S(gᵀ)ᵀ * G`, for rectangular `g` too.

## Main definitions

* `TauCeti.DualWeylModule.ColumnStrictFilling N μ`: the column-strict fillings of `μ`, recorded by
  the sets of letters of their columns, and `TauCeti.DualWeylModule.ColumnStrictFilling.filling`,
  the filling itself.
* `TauCeti.DualWeylModule.tensorEmbedding R N μ`: the coordinates of the bideterminants of
  column-strict fillings in the standard basis.
* `TauCeti.DualWeylModule.tensorCompound μ g`: the action of `g` on the tensors, the product over
  the columns of its compound matrices.
* `TauCeti.DualWeylModule.weylKernel μ hμ x y`: the Weyl kernel.
* `TauCeti.DualWeylModule.gramMatrix R N μ`: the Gram matrix `ιᵀ * ι`.

## Main results

* `TauCeti.DualWeylModule.bideterminant_filling_eq_sum` and
  `TauCeti.DualWeylModule.tensorEmbedding_eq_iff`: the expansion that defines the tensor
  embedding, and its uniqueness.
* `TauCeti.DualWeylModule.span_range_bideterminant_filling`: the bideterminants of column-strict
  fillings span the dual Weyl module.
* `TauCeti.DualWeylModule.tensorEmbedding_map`: base change; the entries are integers.
* `TauCeti.DualWeylModule.submatrix_tensorEmbedding_ofBoundedSSYT` and
  `TauCeti.DualWeylModule.mulVec_injective_tensorEmbedding`: the rows of the semistandard
  tableaux form the identity matrix, so the embedding is injective.
* `TauCeti.DualWeylModule.tensorEmbedding_mul_schurMatrix`: `ι * S(g) = Λ(g) * ι`.
* `TauCeti.DualWeylModule.weylKernel_eq_sum`: the Cauchy–Binet expansion of the Weyl kernel.
* `TauCeti.DualWeylModule.weylKernel_eq_dotProduct_gramMatrix_mulVec` and
  `TauCeti.DualWeylModule.gramMatrix_eq_iff`: the Gram matrix expands the Weyl kernel, and is the
  only matrix that does over an infinite integral domain.
* `TauCeti.DualWeylModule.isSymm_gramMatrix`, `TauCeti.DualWeylModule.gramMatrix_map` and
  `TauCeti.DualWeylModule.posDef_gramMatrix`: the Gram matrix is symmetric, integral and positive
  definite.
* `TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`: `G * S(g) = S(gᵀ)ᵀ * G`.

## References

* K. Akin, D. A. Buchsbaum, J. Weyman, *Schur functors and Schur complexes*, Adv. Math. **44**
  (1982), 207-278: the embedding of the Weyl module into tensor products of exterior powers.
* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): the contravariant form on Weyl modules.

The construction of the Gram matrix as `ιᵀ * ι` through the Cauchy–Binet expansion of the kernel,
and the derivation of its properties from it, follow the route of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), which proves
these statements in `src/Lib/GLn/SchurModule/TensorModel.lean`
(`New.fillingMatrix`, `New.minorsMatrix`, `New.fillingMatrixOver_mul_schur`,
`New.exists_fillingMatrix_leftInverse`) and `src/Lib/GLn/SchurModule/WeylKernel.lean`
(`New.weylKernel`, `New.weylGram`, `New.fillingMatrix_transpose_mul_self`,
`New.weylGramOver_posDef`, `New.weylGramOver_mul_schur`), where it is set up for the
semi-invariants of a Borel subgroup and a basis that is not identified with the semistandard
tableaux.
-/

public section

open MvPolynomial Matrix Finset Set.powersetCard

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ : YoungDiagram}

/-! ### Column-strict fillings -/

/-- A **column-strict filling** of the Young diagram `μ` by the letters `0, …, N - 1`, recorded by
its columns: the set `S j` of the `μ.colLen j` letters of each column `j` of `μ`. Listed in
increasing order down each column, they give a filling whose columns increase strictly
(`TauCeti.DualWeylModule.ColumnStrictFilling.filling`). They index the basis tensors of the tensor
product over the columns `j` of the exterior powers `⋀^{μ.colLen j} R^N`. -/
abbrev ColumnStrictFilling (N : ℕ) (μ : YoungDiagram) : Type :=
  ∀ j : Fin (μ.rowLen 0), Set.powersetCard (Fin N) (μ.colLen j)

namespace ColumnStrictFilling

/-- The filling of `μ` by letters of a column-strict filling: the cell `(i, j)` holds the `i`-th
smallest letter of the column set `S j`. -/
def filling (S : ColumnStrictFilling N μ) (i j : ℕ) (h : (i, j) ∈ μ) : Fin N :=
  ofFinEmbEquiv.symm
    (S ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))⟩)
    ⟨i, YoungDiagram.mem_iff_lt_colLen.mp h⟩

@[simp]
theorem filling_apply (S : ColumnStrictFilling N μ) (j : Fin (μ.rowLen 0))
    (a : Fin (μ.colLen j)) (h : ((a : ℕ), (j : ℕ)) ∈ μ) :
    S.filling a j h = ofFinEmbEquiv.symm (S j) a :=
  (rfl)

/-- The column sets of a semistandard tableau, whose columns increase strictly. -/
def ofBoundedSSYT (U : BoundedSSYT N μ) : ColumnStrictFilling N μ := fun j ↦
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun a : Fin (μ.colLen j) ↦ ssytFilling U a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
    fun a b hab ↦ Fin.lt_def.mpr (by
      simpa only [val_ssytFilling] using
        U.val.col_strict hab (YoungDiagram.mem_iff_lt_colLen.mpr b.isLt)))

/-- The column sets of a semistandard tableau, listed increasingly, give back the tableau. -/
@[simp]
theorem filling_ofBoundedSSYT (U : BoundedSSYT N μ) :
    (ofBoundedSSYT U).filling = ssytFilling U := by
  funext i j h
  simp only [filling, ofBoundedSSYT, Equiv.symm_apply_apply]
  -- The order embedding of the column evaluates to the column, as in
  -- `OrderEmbedding.coe_ofStrictMono`; its column index `⟨j, _⟩` blocks rewriting with it.
  rfl

end ColumnStrictFilling

open ColumnStrictFilling

/-- The bideterminant of a column-strict filling is the product over the columns `j` of `μ` of the
minors of the matrix of variables on the rows `S j` and the first `μ.colLen j` columns. -/
theorem bideterminant_filling (hμ : μ.colLen 0 ≤ n) (S : ColumnStrictFilling N μ) :
    bideterminant R μ hμ S.filling = ∏ j : Fin (μ.rowLen 0),
      mvPolynomialMinor R (ofFinEmbEquiv.symm (S j))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ)) := by
  rw [bideterminant_eq_prod_range R μ hμ _ le_rfl, Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [columnMinor_def, filling_apply]

/-- The value of the bideterminant of a column-strict filling at a matrix `x`: the product over the
columns `j` of `μ` of the minors of `x` on the rows `S j` and the first `μ.colLen j` columns. -/
theorem eval_bideterminant_filling (hμ : μ.colLen 0 ≤ n) (S : ColumnStrictFilling N μ)
    (x : Matrix (Fin N) (Fin n) R) :
    eval (fun p ↦ x p.1 p.2) (bideterminant R μ hμ S.filling) = ∏ j : Fin (μ.rowLen 0),
      (x.submatrix (ofFinEmbEquiv.symm (S j))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det := by
  simp [bideterminant_filling, ← coe_aeval_eq_eval]

/-- **The bideterminants of column-strict fillings span the dual Weyl module**: the standard
bideterminant `b_U` of a semistandard tableau `U` is the bideterminant of its column sets. -/
theorem span_range_bideterminant_filling (hμ : μ.colLen 0 ≤ n) :
    Submodule.span R (Set.range fun S : ColumnStrictFilling N μ ↦ bideterminant R μ hμ S.filling) =
      dualWeylModule R N fun s : Fin n ↦ μ.rowLen s :=
  le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun S ↦
      bideterminant_mem_dualWeylModule R μ hμ S.filling))
    ((span_bideterminant_ssytFilling_eq R N hμ).symm.le.trans (Submodule.span_mono
      (Set.range_subset_iff.mpr fun U ↦ ⟨ofBoundedSSYT U, congrArg _ (filling_ofBoundedSSYT U)⟩)))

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

/-- **Uniqueness of the tensor embedding.** For any number `n ≥ μ.colLen 0` of columns of the
matrix of variables, the tensor embedding is the only matrix `A` with `Π_S = ∑ U, A S U • b_U` for
every column-strict filling `S`. -/
theorem tensorEmbedding_eq_iff (hμ : μ.colLen 0 ≤ n)
    {A : Matrix (ColumnStrictFilling N μ) (BoundedSSYT N μ) R} :
    tensorEmbedding R N μ = A ↔ ∀ S, bideterminant R μ hμ S.filling =
      ∑ U, A S U • bideterminant R μ hμ (ssytFilling U) := by
  refine ⟨fun h S ↦ h ▸ bideterminant_filling_eq_sum hμ S, fun h ↦ ?_⟩
  ext S U
  have h_sub : ∑ V, (tensorEmbedding R N μ S V - A S V) •
      bideterminant R μ hμ (ssytFilling V) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← bideterminant_filling_eq_sum hμ, ← h S,
      sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (linearIndependent_bideterminant_ssytFilling R N μ hμ) _ h_sub U)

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

/-- **The rows of the semistandard tableaux form the identity matrix.** The bideterminant of the
column sets of a semistandard tableau `U` is the standard bideterminant `b_U`. -/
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

/-- **The tensor embedding is injective**: it has the left inverse that keeps the rows of the
semistandard tableaux. -/
theorem mulVec_injective_tensorEmbedding :
    Function.Injective (tensorEmbedding R N μ).mulVec := by
  classical
  intro v w hvw
  have h (u : BoundedSSYT N μ → R) : u = (tensorEmbedding R N μ *ᵥ u) ∘ ofBoundedSSYT := by
    have h₁ := submatrix_mulVec_equiv (tensorEmbedding R N μ) u ofBoundedSSYT (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id,
      submatrix_tensorEmbedding_ofBoundedSSYT, one_mulVec] at h₁
    exact h₁
  rw [h v, h w, hvw]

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

/-- The action on tensors commutes with transposition. -/
@[simp]
theorem tensorCompound_transpose (g : Matrix (Fin N') (Fin N) R) :
    (tensorCompound μ g)ᵀ = tensorCompound μ gᵀ := by
  ext T S
  simp only [transpose_apply, tensorCompound_apply, ← compound_transpose g]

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
  have h_sub : ∑ W, ((tensorEmbedding R N' μ * schurMatrix μ g) S W -
      (tensorCompound μ g * tensorEmbedding R N μ) S W) •
        bideterminant R μ (le_refl (μ.colLen 0)) (ssytFilling W) = 0 := by
    have h₁ := congrArg (mvPolynomialMulLeft g)
      (bideterminant_filling_eq_sum (R := R) (le_refl (μ.colLen 0)) S)
    rw [mvPolynomialMulLeft_bideterminant_filling, map_sum] at h₁
    simp only [map_smul, mvPolynomialMulLeft_bideterminant μ le_rfl g,
      bideterminant_filling_eq_sum le_rfl, Finset.smul_sum, smul_smul] at h₁
    rw [Finset.sum_comm] at h₁
    conv_rhs at h₁ => rw [Finset.sum_comm]
    simp only [← Finset.sum_smul] at h₁
    simp only [sub_smul, Finset.sum_sub_distrib, Matrix.mul_apply, h₁, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (linearIndependent_bideterminant_ssytFilling R N μ le_rfl) _ h_sub V)

/-! ### The Weyl kernel -/

variable (μ) in
/-- The **Weyl kernel** of two `N × n` matrices `x` and `y`, `n ≥ μ.colLen 0`: the product over the
columns `j` of `μ` of the leading `μ.colLen j` minors of the `n × n` matrix `yᵀ * x`. -/
noncomputable def weylKernel (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) : R :=
  ∏ j : Fin (μ.rowLen 0), ((yᵀ * x).submatrix
    (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))
    (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det

theorem weylKernel_def (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = ∏ j : Fin (μ.rowLen 0), ((yᵀ * x).submatrix
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det :=
  (rfl)

/-- **The Cauchy–Binet expansion of the Weyl kernel**: `K(x, y) = ∑ S, Π_S(x) * Π_S(y)`, the sum
over the column-strict fillings of `μ`. -/
theorem weylKernel_eq_sum (hμ : μ.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = ∑ S : ColumnStrictFilling N μ,
      eval (fun p ↦ x p.1 p.2) (bideterminant R μ hμ S.filling) *
        eval (fun p ↦ y p.1 p.2) (bideterminant R μ hμ S.filling) := by
  have hj (j : Fin (μ.rowLen 0)) : ((yᵀ * x).submatrix
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))
      (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det =
      ∑ T : Set.powersetCard (Fin N) (μ.colLen j),
        (x.submatrix (ofFinEmbEquiv.symm T)
          (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det *
        (y.submatrix (ofFinEmbEquiv.symm T)
          (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ))).det := by
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      det_mul_eq_sum_det_submatrix_mul_det_submatrix]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [submatrix_submatrix, submatrix_submatrix, Function.comp_id, Function.id_comp, mul_comm,
      ← det_transpose (yᵀ.submatrix _ _), transpose_submatrix, transpose_transpose]
  simp only [weylKernel_def, hj, prod_univ_sum, Fintype.piFinset_univ,
    eval_bideterminant_filling, prod_mul_distrib]

/-! ### The Gram matrix -/

variable (R N μ) in
/-- The **Gram matrix** of the Weyl module, `ιᵀ * ι` for the tensor embedding `ι`: the matrix of
the coefficients of the expansion of the Weyl kernel in the standard bideterminants
(`TauCeti.DualWeylModule.weylKernel_eq_dotProduct_gramMatrix_mulVec`). -/
noncomputable def gramMatrix : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R :=
  (tensorEmbedding R N μ)ᵀ * tensorEmbedding R N μ

theorem gramMatrix_def : gramMatrix R N μ = (tensorEmbedding R N μ)ᵀ * tensorEmbedding R N μ :=
  (rfl)

/-- The Gram matrix is symmetric. -/
theorem isSymm_gramMatrix : (gramMatrix R N μ).IsSymm := by
  rw [IsSymm, gramMatrix_def, transpose_mul, transpose_transpose]

/-- **Base change.** The Gram matrix commutes with every homomorphism of commutative rings
`φ : R → S`, applied entrywise. In particular its entries are integers: it is the image of the
Gram matrix over `ℤ`. -/
theorem gramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (gramMatrix R N μ).map φ = gramMatrix S N μ := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.map_mul, transpose_map, tensorEmbedding_map]

/-- **The Gram matrix expands the Weyl kernel**: `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`, with `ev_x` the
values of the standard bideterminants at `x`. -/
theorem weylKernel_eq_dotProduct_gramMatrix_mulVec (hμ : μ.colLen 0 ≤ n)
    (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel μ hμ x y = evalVector μ hμ x ⬝ᵥ (gramMatrix R N μ *ᵥ evalVector μ hμ y) := by
  have h (z : Matrix (Fin N) (Fin n) R) (S : ColumnStrictFilling N μ) :
      eval (fun p ↦ z p.1 p.2) (bideterminant R μ hμ S.filling) =
        (tensorEmbedding R N μ *ᵥ evalVector μ hμ z) S := by
    simp [bideterminant_filling_eq_sum hμ, mulVec, dotProduct, smul_eval]
  rw [weylKernel_eq_sum, gramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [h, dotProduct]

/-- **Uniqueness of the Gram matrix.** Over an infinite integral domain, for instance `ℤ`, the
Gram matrix is the only matrix `A` with `K(x, y) = ev_x ⬝ᵥ (A *ᵥ ev_y)` for all `N × n` matrices
`x` and `y`: the evaluation vectors span the Weyl module over the field of fractions. -/
theorem gramMatrix_eq_iff [IsDomain R] [Infinite R] (hμ : μ.colLen 0 ≤ n)
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R} :
    gramMatrix R N μ = A ↔ ∀ x y : Matrix (Fin N) (Fin n) R,
      weylKernel μ hμ x y = evalVector μ hμ x ⬝ᵥ (A *ᵥ evalVector μ hμ y) := by
  classical
  refine ⟨fun h x y ↦ h ▸ weylKernel_eq_dotProduct_gramMatrix_mulVec hμ x y, fun h ↦ ?_⟩
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  -- The evaluations at the points with coordinates in `R` span the Weyl module over the field
  -- of fractions, and each of them is the image of an evaluation vector over `R`.
  have hspan := span_range_eval_bideterminant_eq_top (N := N) μ hμ
    (s := fun _ ↦ Set.range φ) (fun _ ↦ Set.infinite_range_of_injective hφ) (g := 1) one_ne_zero
  have hv (x : {x ∈ Set.pi Set.univ fun _ : Fin N × Fin n ↦ Set.range φ |
      eval x (1 : MvPolynomial (Fin N × Fin n) (FractionRing R)) ≠ 0}) :
      ∃ x' : Matrix (Fin N) (Fin n) R, (fun T : BoundedSSYT N μ ↦
        eval x.val (bideterminant (FractionRing R) μ hμ (ssytFilling T))) =
          φ ∘ evalVector μ hμ x' := by
    choose x' hx' using fun p ↦ Set.mem_univ_pi.mp x.prop.1 p
    refine ⟨Matrix.of fun a b ↦ x' (a, b), ?_⟩
    rw [← evalVector_map]
    funext T
    rw [evalVector_apply]
    congr 2
    funext p
    exact (hx' p).symm
  suffices hA : (A - gramMatrix R N μ).map φ = 0 by
    rw [eq_comm, ← sub_eq_zero]
    exact (Matrix.map_injective hφ) (hA.trans (Matrix.map_zero φ (map_zero φ)).symm)
  refine (Matrix.toLinearMap₂' (FractionRing R)).injective (LinearMap.ext_on_range hspan
    fun x ↦ LinearMap.ext_on_range hspan fun y ↦ ?_)
  obtain ⟨x', hx'⟩ := hv x
  obtain ⟨y', hy'⟩ := hv y
  have hD : evalVector μ hμ x' ⬝ᵥ ((A - gramMatrix R N μ) *ᵥ evalVector μ hμ y') = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← h, ← weylKernel_eq_dotProduct_gramMatrix_mulVec, sub_self]
  have hmap : (A - gramMatrix R N μ).map φ *ᵥ (φ ∘ evalVector μ hμ y') =
      φ ∘ ((A - gramMatrix R N μ) *ᵥ evalVector μ hμ y') :=
    funext fun T ↦ (RingHom.map_mulVec φ _ _ T).symm
  simp only [hx', hy', toLinearMap₂'_apply', map_zero, LinearMap.zero_apply]
  rw [hmap, ← RingHom.map_dotProduct, hD, map_zero]

/-- **The Gram matrix is positive definite** over every star ring with a translation-invariant
partial order in which `star x * x` is positive for every nonzero `x`: over `ℤ`, `ℚ` and `ℝ`
(`mul_self_pos`), over `ℂ` and every star-ordered ring with a proper star
(`star_mul_self_pos_iff`), and over ordered rings that are not star-ordered, such as `ℤ[X]` ordered
by the sign of the leading coefficient. It is `ιᵀ * ι` for an injective `ι` with integer entries,
so that `star v ⬝ᵥ (G *ᵥ v)` is the sum over the column-strict fillings `S` of
`star (ι *ᵥ v) S * (ι *ᵥ v) S`. -/
theorem posDef_gramMatrix [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) : (gramMatrix R N μ).PosDef := by
  have hι : (tensorEmbedding R N μ)ᴴ = (tensorEmbedding R N μ)ᵀ := by
    rw [← tensorEmbedding_map (Int.castRingHom R)]
    ext S U
    simp
  rw [gramMatrix_def, ← hι]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_self _) fun v hv ↦ ?_
  obtain ⟨S, hS⟩ := Function.ne_iff.mp
    ((mulVec_injective_tensorEmbedding (R := R) (N := N) (μ := μ)).ne hv)
  rw [mulVec_zero] at hS
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  refine Finset.sum_pos' (fun T _ ↦ ?_) ⟨S, Finset.mem_univ S, h _ hS⟩
  obtain hT | hT := eq_or_ne ((tensorEmbedding R N μ *ᵥ v) T) 0
  · simp [hT]
  · exact (h _ hT).le

/-- **The Gram form makes a matrix and its transpose adjoint**: `G * S(g) = S(gᵀ)ᵀ * G` for every
rectangular matrix `g`. -/
theorem gramMatrix_mul_schurMatrix (g : Matrix (Fin N') (Fin N) R) :
    gramMatrix R N' μ * schurMatrix μ g = (schurMatrix μ gᵀ)ᵀ * gramMatrix R N μ := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.mul_assoc, tensorEmbedding_mul_schurMatrix,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, tensorEmbedding_mul_schurMatrix,
    transpose_mul, tensorCompound_transpose, transpose_transpose, Matrix.mul_assoc]

end DualWeylModule

end TauCeti
