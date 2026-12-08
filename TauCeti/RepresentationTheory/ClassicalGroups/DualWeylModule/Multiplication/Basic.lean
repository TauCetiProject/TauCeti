/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Module
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Kronecker.TensorCoordinates

/-!
# Multiplication of dual Weyl vectors

Let `μ`, `μ'` and `ν` be Young diagrams whose rows add up, `ν.rowLen i = μ.rowLen i + μ'.rowLen i`
for every `i`, and let `R` be a commutative ring. The dual Weyl modules form a graded monoid, so
the product of a standard bideterminant `b_p` of shape `μ` and a standard bideterminant `b_{p'}`
of shape `μ'` lies in the dual Weyl module of shape `ν`. Its coordinates in the standard basis
form the **multiplication matrix** `TauCeti.DualWeylModule.mulMatrix R N h`, with rows indexed by
the pairs of semistandard tableaux of shapes `μ` and `μ'` and columns by those of shape `ν`, all
in `N` letters:

`b_p * b_{p'} = ∑ U, mulMatrix R N h (p, p') U • b_U`.

Read on the Weyl modules `W(μ) = R^{BoundedSSYT N μ}`, the duals of the dual Weyl modules, it is
the integral embedding of `W(ν)` into `W(μ) ⊗ W(μ')`, the Cartan component of the tensor product,
dual to the multiplication of semi-invariants. This file proves:

* it multiplies linear combinations of standard bideterminants: the product of the combinations
  with coefficients `a` and `b` has coordinates `(a ⊗ b) ᵥ* C`
  (`TauCeti.DualWeylModule.sum_vecMul_mulMatrix_smul_bideterminant`);
* its entries are integers: it commutes with every change of coefficients
  (`TauCeti.DualWeylModule.mulMatrix_map`);
* it sends the evaluation vector of a matrix `y` for `ν` to the tensor product of the evaluation
  vectors of `y` for `μ` and `μ'` (`TauCeti.DualWeylModule.mulMatrix_mulVec_evalVector`);
* it intertwines the Schur matrices, `(S_μ(z) ⊗ S_{μ'}(z)) * C_N = C_{N'} * S_ν(z)` for every
  `N' × N` matrix `z`, `C_N` and `C_{N'}` the multiplication matrices in `N` and in `N'` letters
  (`TauCeti.DualWeylModule.schurMatrix_kronecker_schurMatrix_mul_mulMatrix`);
* it has a left inverse over every commutative ring, in particular over `ℤ`
  (`TauCeti.DualWeylModule.exists_mul_mulMatrix_eq_one`);
* it sends the image of the highest-weight vector of `ν` under a Schur matrix to the tensor
  product of the corresponding images for `μ` and `μ'`
  (`TauCeti.DualWeylModule.mulMatrix_mulVec_schurMatrix_mulVec_single_highestWeight`).

All of these come from the uniqueness of coordinates in the standard basis. The left inverse
rests on the factorisation of bideterminants
(`TauCeti.DualWeylModule.exists_bideterminant_eq_mul`): the columns of `ν` are the columns of `μ`
and of `μ'` together (`YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add`), so the bideterminant
of a filling of `ν`, the product of its column minors, is the product of a bideterminant of
shape `μ` and one of shape `μ'`. Expanding the two factors in the standard bases gives, for each
standard bideterminant of shape `ν`, a row of a matrix `L` with `L * mulMatrix R N h = 1`.

## Main definitions

* `TauCeti.DualWeylModule.mulMatrix`: the multiplication matrix of standard bideterminants.

## References

* W. Fulton, J. Harris, *Representation theory*, Grad. Texts in Math. **129**, Springer (1991),
  §15.5 (the Cartan component of a tensor product).
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.

The statements follow grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), file `grh/src/Lib/GLn/SchurModule/GramMatrix.lean`: `New.GL.comulMatrix`,
`New.GL.comulMatrix_mulVec_weylEval`, `New.GL.comulMatrix_equivariant` and
`New.GL.hasLeftInv_comulMatrix`, there for products of general linear groups in a multi-coloured
model; here in the one-coloured model of the standard bideterminant basis. The proof of the left
inverse (`TauCeti.DualWeylModule.exists_mul_mulMatrix_eq_one`), factoring each bideterminant of
shape `ν` and expanding the two factors in the standard bases, is adapted from the proof of
`New.GL.hasLeftInv_comulMatrix` in the same file.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

open scoped Kronecker

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ μ' ν : YoungDiagram}

/-! ### The multiplication matrix -/

variable (R N) in
/-- The **multiplication matrix** of the standard bideterminants. If the rows of `ν` are those of
`μ` and `μ'` added up, its row at a pair `(p, p')` of semistandard tableaux of shapes `μ` and `μ'`
in `N` letters holds the coordinates of the product `b_p * b_{p'}` of their standard
bideterminants in the standard basis of shape `ν`:
`b_p * b_{p'} = ∑ U, mulMatrix R N h (p, p') U • b_U`
(`TauCeti.DualWeylModule.bideterminant_mul_bideterminant_eq_sum`). It is read off in the matrix
of variables with `ν.colLen 0` columns; by `TauCeti.DualWeylModule.mulMatrix_eq_iff` any number
`n ≥ ν.colLen 0` of columns gives the same matrix. -/
noncomputable def mulMatrix (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) :
    Matrix (BoundedSSYT N μ × BoundedSSYT N μ') (BoundedSSYT N ν) R :=
  ((standardBasis R N (n := ν.colLen 0) le_rfl).toMatrix fun p =>
    ⟨_, bideterminant_mul_bideterminant_mem_dualWeylModule R (fun i => h i)
      (YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0)
      (YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0)
      (ssytFilling p.1) (ssytFilling p.2)⟩)ᵀ

variable (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)

/-- **The entries of the multiplication matrix are coordinates in the standard basis.** The entry
of the multiplication matrix at a pair `(p, p')` of tableaux of shapes `μ` and `μ'` and at a
tableau `U` of shape `ν` is the coordinate at `b_U` of the product `b_p * b_{p'}` in the standard
basis of the dual Weyl module of shape `ν` of the matrix of variables with `ν.colLen 0` columns. -/
theorem mulMatrix_apply (p : BoundedSSYT N μ × BoundedSSYT N μ') (U : BoundedSSYT N ν) :
    mulMatrix R N h p U = (standardBasis R N (n := ν.colLen 0) le_rfl).repr
      ⟨_, bideterminant_mul_bideterminant_mem_dualWeylModule R (fun i => h i)
        (YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0)
        (YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0)
        (ssytFilling p.1) (ssytFilling p.2)⟩ U := by
  rw [mulMatrix, transpose_apply, Module.Basis.toMatrix_apply]

/-- The expansion that defines the multiplication matrix, in the matrix of variables with
`ν.colLen 0` columns. -/
private theorem bideterminant_mul_bideterminant_eq_sum_colLen
    (p : BoundedSSYT N μ × BoundedSSYT N μ') :
    bideterminant R μ (YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0) (ssytFilling p.1) *
      bideterminant R μ' (YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0) (ssytFilling p.2) =
      ∑ U, mulMatrix R N h p U • bideterminant R ν (le_refl (ν.colLen 0)) (ssytFilling U) := by
  simp only [mulMatrix_apply]
  exact (sum_standardBasis_repr_smul le_rfl _).symm

/-- **The multiplication matrix expands products of standard bideterminants.** For semistandard
tableaux `p` and `p'` of shapes `μ` and `μ'` in `N` letters and the `N × n` matrix of variables,
`n ≥ ν.colLen 0`: `b_p * b_{p'} = ∑ U, mulMatrix R N h (p, p') U • b_U`, the sum running over the
tableaux of shape `ν` in `N` letters. -/
theorem bideterminant_mul_bideterminant_eq_sum (hν : ν.colLen 0 ≤ n)
    (p : BoundedSSYT N μ × BoundedSSYT N μ') :
    bideterminant R μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν)
        (ssytFilling p.1) *
      bideterminant R μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν)
        (ssytFilling p.2) =
      ∑ U, mulMatrix R N h p U • bideterminant R ν hν (ssytFilling U) := by
  have hren := congrArg (rename (Prod.map id (Fin.castLE hν)))
    (bideterminant_mul_bideterminant_eq_sum_colLen (R := R) h p)
  simpa only [map_mul, map_sum, map_smul, rename_bideterminant] using hren

/-- **Multiplication of linear combinations of standard bideterminants.** Over every commutative
ring `R`, multiplying the bideterminant combinations with coefficients `a` (shape `μ`) and `b`
(shape `μ'`) produces the combination of shape `ν` with coordinates `(a ⊗ b) ᵥ* mulMatrix R N h`. -/
theorem sum_vecMul_mulMatrix_smul_bideterminant (hν : ν.colLen 0 ≤ n)
    (a : BoundedSSYT N μ → R) (b : BoundedSSYT N μ' → R) :
    ∑ U, ((fun p : BoundedSSYT N μ × BoundedSSYT N μ' ↦ a p.fst * b p.snd) ᵥ*
        mulMatrix R N h) U • bideterminant R ν hν (ssytFilling U) =
      (∑ p, a p • bideterminant R μ
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) (ssytFilling p)) *
        (∑ q, b q • bideterminant R μ'
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) (ssytFilling q)) := by
  rw [Finset.sum_mul_sum]
  calc _ = ∑ p : BoundedSSYT N μ × BoundedSSYT N μ', (a p.fst * b p.snd) •
          ∑ U, mulMatrix R N h p U • bideterminant R ν hν (ssytFilling U) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [← Finset.sum_smul]
        simp only [vecMul, dotProduct]
    _ = _ := by
        simp_rw [← bideterminant_mul_bideterminant_eq_sum (R := R) h hν, ← smul_mul_smul_comm]
        exact Fintype.sum_prod_type _

/-- **Uniqueness of the multiplication matrix.** For any number `n ≥ ν.colLen 0` of columns of the
matrix of variables, the multiplication matrix is the only matrix `A` with
`b_p * b_{p'} = ∑ U, A (p, p') U • b_U` for all tableaux `p` and `p'`. -/
theorem mulMatrix_eq_iff (hν : ν.colLen 0 ≤ n)
    {A : Matrix (BoundedSSYT N μ × BoundedSSYT N μ') (BoundedSSYT N ν) R} :
    mulMatrix R N h = A ↔ ∀ p,
      bideterminant R μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν)
          (ssytFilling p.1) *
        bideterminant R μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν)
          (ssytFilling p.2) =
        ∑ U, A p U • bideterminant R ν hν (ssytFilling U) := by
  refine ⟨fun hA p => hA ▸ bideterminant_mul_bideterminant_eq_sum h hν p, fun hA => ?_⟩
  exact matrix_eq_of_sum_smul_bideterminant_eq hν fun p =>
    (bideterminant_mul_bideterminant_eq_sum h hν p).symm.trans (hA p)

/-- **The entries of the multiplication matrix are integers.** The multiplication matrix commutes
with every homomorphism of commutative rings `φ : R → S`, applied entrywise; for `R = ℤ` the
multiplication matrix over `S` is the image of the one over `ℤ`. -/
@[simp]
theorem mulMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (mulMatrix R N h).map φ = mulMatrix S N h := by
  refine ((mulMatrix_eq_iff h le_rfl).mpr fun p => ?_).symm
  have hmap := congrArg (MvPolynomial.map φ) (bideterminant_mul_bideterminant_eq_sum (R := R) h
    le_rfl p)
  simpa only [map_mul, map_bideterminant, map_sum, smul_eq_C_mul, map_C, Matrix.map_apply]
    using hmap

/-- The multiplication matrix has integer entries, so its conjugate transpose equals its transpose
over every commutative star ring. -/
@[simp]
theorem conjTranspose_mulMatrix [StarRing R] :
    (mulMatrix R N h)ᴴ = (mulMatrix R N h)ᵀ := by
  rw [← mulMatrix_map h (Int.castRingHom R)]
  exact Matrix.conjTranspose_map_intCast _

/-- **The multiplication matrix on evaluation vectors.** For a matrix `y` with `n ≥ ν.colLen 0`
columns, the multiplication matrix sends the evaluation vector of `y` for `ν` to the tensor
product of the evaluation vectors of `y` for `μ` and `μ'`:
`(C *ᵥ ev_y) (p, p') = ev_y p * ev_y p'`. -/
theorem mulMatrix_mulVec_evalVector (hν : ν.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R) :
    mulMatrix R N h *ᵥ evalVector ν hν y = fun p =>
      evalVector μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) y p.1 *
        evalVector μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) y p.2 := by
  ext p
  simp only [evalVector_apply, ← map_mul, bideterminant_mul_bideterminant_eq_sum h hν p, map_sum,
    smul_eval, mulVec, dotProduct]

/-- **The multiplication matrix intertwines the Schur matrices.** For every `N' × N` matrix `z`,
`(S_μ(z) ⊗ S_{μ'}(z)) * C_N = C_{N'} * S_ν(z)`, `C_N` and `C_{N'}` the multiplication matrices in
`N` and in `N'` letters. -/
theorem schurMatrix_kronecker_schurMatrix_mul_mulMatrix (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ z ⊗ₖ schurMatrix μ' z) * mulMatrix R N h =
      mulMatrix R N' h * schurMatrix ν z := by
  have hμ := YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0
  have hμ' := YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0
  refine matrix_eq_of_sum_smul_bideterminant_eq (le_refl (ν.colLen 0)) fun p => ?_
  -- both sides expand `b_p(z * y) * b_{p'}(z * y)` in the standard bideterminants `b_V(y)`
  calc _ = ∑ q : BoundedSSYT N μ × BoundedSSYT N μ', (schurMatrix μ z ⊗ₖ schurMatrix μ' z) p q •
          (bideterminant R μ hμ (ssytFilling q.1) * bideterminant R μ' hμ' (ssytFilling q.2)) := by
        rw [Matrix.sum_mul_apply_smul]
        simp only [bideterminant_mul_bideterminant_eq_sum (R := R) h le_rfl]
    _ = mvPolynomialMulLeft z (bideterminant R μ hμ (ssytFilling p.1)) *
          mvPolynomialMulLeft z (bideterminant R μ' hμ' (ssytFilling p.2)) := by
        rw [mvPolynomialMulLeft_bideterminant μ hμ, mvPolynomialMulLeft_bideterminant μ' hμ',
          Finset.sum_mul_sum, Fintype.sum_prod_type]
        simp only [kroneckerMap_apply, smul_mul_smul_comm]
    _ = mvPolynomialMulLeft z (∑ V, mulMatrix R N' h p V •
          bideterminant R ν le_rfl (ssytFilling V)) := by
        rw [← map_mul, bideterminant_mul_bideterminant_eq_sum (R := R) h le_rfl]
    _ = _ := by
        rw [Matrix.sum_mul_apply_smul]
        simp only [map_sum, map_smul, mvPolynomialMulLeft_bideterminant ν le_rfl]

/-- **The multiplication matrix has a left inverse** over every commutative ring. Over `ℤ` the
left inverse has integer entries, so the multiplication matrix embeds the Weyl lattice of shape
`ν` as a direct summand of the tensor product of those of shapes `μ` and `μ'`. -/
theorem exists_mul_mulMatrix_eq_one [DecidableEq (BoundedSSYT N ν)] :
    ∃ L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ') R,
      L * mulMatrix R N h = 1 := by
  have hμ := YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0
  have hμ' := YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0
  -- factor the standard bideterminant of each tableau `T` of shape `ν` as `b_F * b_F'`
  choose F F' hF using fun T : BoundedSSYT N ν =>
    exists_bideterminant_eq_mul R h (le_refl (ν.colLen 0)) (ssytFilling T)
  -- the coordinates of the two factors in the standard bases
  let a : BoundedSSYT N ν → BoundedSSYT N μ → R := fun T =>
    (standardBasis R N hμ).repr ⟨_, bideterminant_mem_dualWeylModule R μ hμ (F T)⟩
  let a' : BoundedSSYT N ν → BoundedSSYT N μ' → R := fun T =>
    (standardBasis R N hμ').repr ⟨_, bideterminant_mem_dualWeylModule R μ' hμ' (F' T)⟩
  have ha : ∀ T, ∑ q, a T q • bideterminant R μ hμ (ssytFilling q) = bideterminant R μ hμ (F T) :=
    fun T => sum_standardBasis_repr_smul hμ _
  have ha' : ∀ T, ∑ q, a' T q • bideterminant R μ' hμ' (ssytFilling q) =
      bideterminant R μ' hμ' (F' T) := fun T => sum_standardBasis_repr_smul hμ' _
  obtain ⟨L, hL⟩ : ∃ L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ') R,
      ∀ T q, L T q = a T q.1 * a' T q.2 := ⟨Matrix.of fun T q => a T q.1 * a' T q.2, fun _ _ => rfl⟩
  refine ⟨L, matrix_eq_of_sum_smul_bideterminant_eq (le_refl (ν.colLen 0)) fun T => ?_⟩
  rw [Matrix.sum_mul_apply_smul]
  calc _ = ∑ q : BoundedSSYT N μ × BoundedSSYT N μ', L T q •
          (bideterminant R μ hμ (ssytFilling q.1) * bideterminant R μ' hμ' (ssytFilling q.2)) := by
        simp only [bideterminant_mul_bideterminant_eq_sum (R := R) h le_rfl]
    _ = bideterminant R ν le_rfl (ssytFilling T) := by
        rw [hF T, ← ha T, ← ha' T, Finset.sum_mul_sum, Fintype.sum_prod_type]
        simp only [hL, smul_mul_smul_comm]
    _ = _ := by simp [Matrix.one_apply]

/-- The multiplication matrix sends the image of the highest-weight vector of `ν` under the Schur
matrix of `z` to the pure tensor of the corresponding images for `μ` and `μ'`. -/
theorem mulMatrix_mulVec_schurMatrix_mulVec_single_highestWeight
    [DecidableEq (BoundedSSYT N μ)] [DecidableEq (BoundedSSYT N μ')]
    [DecidableEq (BoundedSSYT N ν)] (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (hN : ν.colLen 0 ≤ N) (z : Matrix (Fin N) (Fin N) R) :
    mulMatrix R N h *ᵥ (schurMatrix ν z *ᵥ Pi.single (BoundedSSYT.highestWeight ν hN) 1) =
      fun p ↦ (schurMatrix μ z *ᵥ Pi.single (BoundedSSYT.highestWeight μ
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hN)) 1) p.1 *
        (schurMatrix μ' z *ᵥ Pi.single (BoundedSSYT.highestWeight μ'
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hN)) 1) p.2 := by
  rw [mulVec_mulVec, ← schurMatrix_kronecker_schurMatrix_mul_mulMatrix, ← mulVec_mulVec,
    ← evalVector_one_eq_single_highestWeight, mulMatrix_mulVec_evalVector,
    kronecker_mulVec_pureTensor, evalVector_one_eq_single_highestWeight,
    evalVector_one_eq_single_highestWeight]

end DualWeylModule

end TauCeti
