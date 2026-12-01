/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.Young.Sum
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix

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

* its entries are integers: it commutes with every change of coefficients
  (`TauCeti.DualWeylModule.mulMatrix_map`);
* it sends the evaluation vector of a matrix `y` for `ν` to the tensor product of the evaluation
  vectors of `y` for `μ` and `μ'` (`TauCeti.DualWeylModule.mulMatrix_mulVec_evalVector`);
* it intertwines the Schur matrices, `(S_μ(z) ⊗ S_{μ'}(z)) * C = C * S_ν(z)` for every
  rectangular matrix `z` (`TauCeti.DualWeylModule.kronecker_schurMatrix_mul_mulMatrix`);
* it has a left inverse over every commutative ring, in particular over `ℤ`
  (`TauCeti.DualWeylModule.exists_mul_mulMatrix_eq_one`).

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
Anthropic PBC), file `src/Lib/GLn/SchurModule/GramMatrix.lean`: `New.GL.comulMatrix`,
`New.GL.comulMatrix_mulVec_weylEval`, `New.GL.comulMatrix_equivariant` and
`New.GL.hasLeftInv_comulMatrix`, there for products of general linear groups in a multi-coloured
model; here in the one-coloured model of the standard bideterminant basis.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

open scoped Kronecker

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N N' n : ℕ} {μ μ' ν : YoungDiagram}

/-! ### Factorisation of bideterminants -/

/-- The minor of a filling of `μ` at its column `j` is the minor of a filling of `ν` at a column
`c` of the same height carrying the same rows. -/
private theorem columnMinor_eq_of_colLen_eq (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    {F : ∀ i j : ℕ, (i, j) ∈ μ → Fin N} {G : ∀ i j : ℕ, (i, j) ∈ ν → Fin N} {j c : ℕ}
    (hjc : μ.colLen j = ν.colLen c)
    (hFG : ∀ i (hi : (i, j) ∈ μ) (hi' : (i, c) ∈ ν), F i j hi = G i c hi') :
    columnMinor R μ hμ F j = columnMinor R ν hν G c := by
  rw [columnMinor_def, columnMinor_def, mvPolynomialMinor_eq_det_submatrix,
    mvPolynomialMinor_eq_det_submatrix, ← det_reindex_self (finCongr hjc)]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, mvPolynomialX_apply]
  refine congrArg (X (R := R) : Fin N × Fin n → MvPolynomial (Fin N × Fin n) R) (Prod.ext ?_ ?_)
  · exact hFG _ _ _
  · exact Fin.ext rfl

/-- **Bideterminants of a sum of shapes factor.** If the rows of `ν` are those of `μ` and `μ'`
added up, the bideterminant of every filling of `ν` is the product of the bideterminant of a
filling of `μ` and the bideterminant of a filling of `μ'`: these are the columns of the filling
of `ν`, sorted into those matched with the columns of `μ` and those matched with the columns of
`μ'`. -/
theorem exists_bideterminant_eq_mul (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (hν : ν.colLen 0 ≤ n) (G : ∀ i j : ℕ, (i, j) ∈ ν → Fin N) :
    ∃ (F : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (F' : ∀ i j : ℕ, (i, j) ∈ μ' → Fin N),
      bideterminant R ν hν G =
        bideterminant R μ ((YoungDiagram.colLen_le_of_le
          (YoungDiagram.le_of_rowLen_eq_add_left h) 0).trans hν) F *
        bideterminant R μ' ((YoungDiagram.colLen_le_of_le
          (YoungDiagram.le_of_rowLen_eq_add_right h) 0).trans hν) F' := by
  obtain ⟨e, he, he'⟩ := YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add h
  -- a cell `(i, j)` of `μ` lies in the column `j < μ.rowLen 0`, and `(i, e j)` is a cell of `ν`
  have hlt : ∀ {κ : YoungDiagram} {i j : ℕ}, (i, j) ∈ κ → j < κ.rowLen 0 := fun {κ} _ _ hc =>
    (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (YoungDiagram.rowLen_anti κ 0 _ (Nat.zero_le _))
  have hmem : ∀ {i j : ℕ} (hc : (i, j) ∈ μ), (i, (e (.inl ⟨j, hlt hc⟩) : ℕ)) ∈ ν := fun hc => by
    rw [YoungDiagram.mem_iff_lt_colLen, he]
    exact YoungDiagram.mem_iff_lt_colLen.mp hc
  have hmem' : ∀ {i j : ℕ} (hc : (i, j) ∈ μ'), (i, (e (.inr ⟨j, hlt hc⟩) : ℕ)) ∈ ν := fun hc => by
    rw [YoungDiagram.mem_iff_lt_colLen, he']
    exact YoungDiagram.mem_iff_lt_colLen.mp hc
  refine ⟨fun i j hc => G i _ (hmem hc), fun i j hc => G i _ (hmem' hc), ?_⟩
  -- split the product over the columns of `ν` along `e`
  rw [bideterminant_eq_prod_range R ν hν G le_rfl, bideterminant_eq_prod_range R μ _ _ le_rfl,
    bideterminant_eq_prod_range R μ' _ _ le_rfl, ← Fin.prod_univ_eq_prod_range,
    ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range, ← e.prod_comp,
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => (columnMinor_eq_of_colLen_eq _ _ (he j).symm ?_).symm
    intro i _ _
    rfl
  · refine Finset.prod_congr rfl fun j _ => (columnMinor_eq_of_colLen_eq _ _ (he' j).symm ?_).symm
    intro i _ _
    rfl

/-- A dual Weyl vector is the combination of the standard bideterminants with its coordinates in
the standard basis. -/
private theorem sum_standardBasis_repr_smul (hμ : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R} (hf : f ∈ dualWeylModule R N fun s : Fin n => μ.rowLen s) :
    ∑ q, (standardBasis R N hμ).repr ⟨f, hf⟩ q • bideterminant R μ hμ (ssytFilling q) = f := by
  simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_standardBasis] using
    congrArg Subtype.val ((standardBasis R N hμ).sum_repr ⟨f, hf⟩)

/-! ### The multiplication matrix -/

/-- The product of a bideterminant of shape `μ` and a bideterminant of shape `μ'` lies in the dual
Weyl module of the sum `ν` of the two shapes. -/
theorem bideterminant_mul_bideterminant_mem_dualWeylModule
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) (hμ : μ.colLen 0 ≤ n)
    (hμ' : μ'.colLen 0 ≤ n) (F : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (F' : ∀ i j : ℕ, (i, j) ∈ μ' → Fin N) :
    bideterminant R μ hμ F * bideterminant R μ' hμ' F' ∈
      dualWeylModule R N fun s : Fin n => ν.rowLen s := by
  have hd : ((fun s : Fin n => μ.rowLen s) + fun s : Fin n => μ'.rowLen s) =
      fun s : Fin n => ν.rowLen s := funext fun s => (h s).symm
  exact hd ▸ SetLike.mul_mem_graded (bideterminant_mem_dualWeylModule R μ hμ F)
    (bideterminant_mem_dualWeylModule R μ' hμ' F')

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
  Matrix.of fun p U => (standardBasis R N (n := ν.colLen 0) le_rfl).repr
    ⟨_, bideterminant_mul_bideterminant_mem_dualWeylModule h
      (YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_left h) 0)
      (YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_right h) 0)
      (ssytFilling p.1) (ssytFilling p.2)⟩ U

variable (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)

/-- The expansion that defines the multiplication matrix, in the matrix of variables with
`ν.colLen 0` columns. -/
private theorem bideterminant_mul_bideterminant_eq_sum_colLen
    (p : BoundedSSYT N μ × BoundedSSYT N μ') :
    bideterminant R μ (YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_left h) 0)
        (ssytFilling p.1) *
      bideterminant R μ' (YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_right h) 0)
        (ssytFilling p.2) =
      ∑ U, mulMatrix R N h p U • bideterminant R ν (le_refl (ν.colLen 0)) (ssytFilling U) := by
  exact (sum_standardBasis_repr_smul le_rfl _).symm

/-- **The multiplication matrix expands products of standard bideterminants.** For semistandard
tableaux `p` and `p'` of shapes `μ` and `μ'` in `N` letters and the `N × n` matrix of variables,
`n ≥ ν.colLen 0`: `b_p * b_{p'} = ∑ U, mulMatrix R N h (p, p') U • b_U`, the sum running over the
tableaux of shape `ν` in `N` letters. -/
theorem bideterminant_mul_bideterminant_eq_sum (hν : ν.colLen 0 ≤ n)
    (p : BoundedSSYT N μ × BoundedSSYT N μ') :
    bideterminant R μ ((YoungDiagram.colLen_le_of_le
        (YoungDiagram.le_of_rowLen_eq_add_left h) 0).trans hν) (ssytFilling p.1) *
      bideterminant R μ' ((YoungDiagram.colLen_le_of_le
        (YoungDiagram.le_of_rowLen_eq_add_right h) 0).trans hν) (ssytFilling p.2) =
      ∑ U, mulMatrix R N h p U • bideterminant R ν hν (ssytFilling U) := by
  have hren := congrArg (rename (Prod.map id (Fin.castLE hν)))
    (bideterminant_mul_bideterminant_eq_sum_colLen (R := R) h p)
  simpa only [map_mul, map_sum, map_smul, rename_bideterminant] using hren

/-- Coordinates in the standard bideterminants of shape `ν` are unique: two matrices whose rows
give the same combinations of the standard bideterminants are equal. -/
private theorem matrix_eq_of_sum_smul_bideterminant_eq {ι : Type*} (hν : ν.colLen 0 ≤ n)
    {A B : Matrix ι (BoundedSSYT N ν) R}
    (hAB : ∀ p, ∑ U, A p U • bideterminant R ν hν (ssytFilling U) =
      ∑ U, B p U • bideterminant R ν hν (ssytFilling U)) :
    A = B := by
  ext p U
  exact Fintype.linearIndependent_iffₛ.mp (linearIndependent_bideterminant_ssytFilling R N ν hν)
    _ _ (hAB p) U

/-- **Uniqueness of the multiplication matrix.** For any number `n ≥ ν.colLen 0` of columns of the
matrix of variables, the multiplication matrix is the only matrix `A` with
`b_p * b_{p'} = ∑ U, A (p, p') U • b_U` for all tableaux `p` and `p'`. -/
theorem mulMatrix_eq_iff (hν : ν.colLen 0 ≤ n)
    {A : Matrix (BoundedSSYT N μ × BoundedSSYT N μ') (BoundedSSYT N ν) R} :
    mulMatrix R N h = A ↔ ∀ p,
      bideterminant R μ ((YoungDiagram.colLen_le_of_le
          (YoungDiagram.le_of_rowLen_eq_add_left h) 0).trans hν) (ssytFilling p.1) *
        bideterminant R μ' ((YoungDiagram.colLen_le_of_le
          (YoungDiagram.le_of_rowLen_eq_add_right h) 0).trans hν) (ssytFilling p.2) =
        ∑ U, A p U • bideterminant R ν hν (ssytFilling U) := by
  refine ⟨fun hA p => hA ▸ bideterminant_mul_bideterminant_eq_sum h hν p, fun hA => ?_⟩
  exact matrix_eq_of_sum_smul_bideterminant_eq hν fun p =>
    (bideterminant_mul_bideterminant_eq_sum h hν p).symm.trans (hA p)

/-- **The entries of the multiplication matrix are integers.** The multiplication matrix commutes
with every homomorphism of commutative rings `φ : R → S`, applied entrywise; for `R = ℤ` the
multiplication matrix over `S` is the image of the one over `ℤ`. -/
theorem mulMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (mulMatrix R N h).map φ = mulMatrix S N h := by
  refine ((mulMatrix_eq_iff h le_rfl).mpr fun p => ?_).symm
  have hmap := congrArg (MvPolynomial.map φ) (bideterminant_mul_bideterminant_eq_sum (R := R) h
    le_rfl p)
  simpa only [map_mul, map_bideterminant, map_sum, smul_eq_C_mul, map_C, Matrix.map_apply]
    using hmap

/-- **The multiplication matrix on evaluation vectors.** For a matrix `y` with `n ≥ ν.colLen 0`
columns, the multiplication matrix sends the evaluation vector of `y` for `ν` to the tensor
product of the evaluation vectors of `y` for `μ` and `μ'`:
`(C *ᵥ ev_y) (p, p') = ev_y p * ev_y p'`. -/
theorem mulMatrix_mulVec_evalVector (hν : ν.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R) :
    mulMatrix R N h *ᵥ evalVector ν hν y = fun p =>
      evalVector μ ((YoungDiagram.colLen_le_of_le
          (YoungDiagram.le_of_rowLen_eq_add_left h) 0).trans hν) y p.1 *
        evalVector μ' ((YoungDiagram.colLen_le_of_le
          (YoungDiagram.le_of_rowLen_eq_add_right h) 0).trans hν) y p.2 := by
  ext p
  simp only [evalVector_apply, ← map_mul, bideterminant_mul_bideterminant_eq_sum h hν p, map_sum,
    smul_eval, mulVec, dotProduct]

omit [CommRing R] in
/-- The combination of a family of vectors with the coefficients of a row of a matrix product. -/
private theorem sum_mul_apply_smul [CommSemiring R] {ι κ υ M : Type*} [Fintype κ] [Fintype υ]
    [AddCommMonoid M] [Module R M] (A : Matrix ι κ R) (B : Matrix κ υ R) (v : υ → M) (p : ι) :
    ∑ U, (A * B) p U • v U = ∑ k, A p k • ∑ U, B k U • v U := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **The multiplication matrix intertwines the Schur matrices.** For every `N' × N` matrix `z`,
`(S_μ(z) ⊗ S_{μ'}(z)) * C_N = C_{N'} * S_ν(z)`, `C_N` and `C_{N'}` the multiplication matrices in
`N` and in `N'` letters. -/
theorem kronecker_schurMatrix_mul_mulMatrix (z : Matrix (Fin N') (Fin N) R) :
    (schurMatrix μ z ⊗ₖ schurMatrix μ' z) * mulMatrix R N h =
      mulMatrix R N' h * schurMatrix ν z := by
  have hμ := YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_left h) 0
  have hμ' := YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_right h) 0
  refine matrix_eq_of_sum_smul_bideterminant_eq (le_refl (ν.colLen 0)) fun p => ?_
  -- both sides expand `b_p(z * y) * b_{p'}(z * y)` in the standard bideterminants `b_V(y)`
  calc _ = ∑ q : BoundedSSYT N μ × BoundedSSYT N μ', (schurMatrix μ z ⊗ₖ schurMatrix μ' z) p q •
          (bideterminant R μ hμ (ssytFilling q.1) * bideterminant R μ' hμ' (ssytFilling q.2)) := by
        rw [sum_mul_apply_smul]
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
        rw [sum_mul_apply_smul]
        simp only [map_sum, map_smul, mvPolynomialMulLeft_bideterminant ν le_rfl]

/-- **The multiplication matrix has a left inverse** over every commutative ring. Over `ℤ` the
left inverse has integer entries, so the multiplication matrix embeds the Weyl lattice of shape
`ν` as a direct summand of the tensor product of those of shapes `μ` and `μ'`. -/
theorem exists_mul_mulMatrix_eq_one [DecidableEq (BoundedSSYT N ν)] :
    ∃ L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT N μ') R,
      L * mulMatrix R N h = 1 := by
  have hμ := YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_left h) 0
  have hμ' := YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_rowLen_eq_add_right h) 0
  -- factor the standard bideterminant of each tableau `T` of shape `ν` as `b_F * b_F'`
  choose F F' hF using fun T : BoundedSSYT N ν =>
    exists_bideterminant_eq_mul (R := R) h (le_refl (ν.colLen 0)) (ssytFilling T)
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
  rw [sum_mul_apply_smul]
  calc _ = ∑ q : BoundedSSYT N μ × BoundedSSYT N μ', L T q •
          (bideterminant R μ hμ (ssytFilling q.1) * bideterminant R μ' hμ' (ssytFilling q.2)) := by
        simp only [bideterminant_mul_bideterminant_eq_sum (R := R) h le_rfl]
    _ = bideterminant R ν le_rfl (ssytFilling T) := by
        rw [hF T, ← ha T, ← ha' T, Finset.sum_mul_sum, Fintype.sum_prod_type]
        simp only [hL, smul_mul_smul_comm]
    _ = _ := by simp [Matrix.one_apply]

end DualWeylModule

end TauCeti
