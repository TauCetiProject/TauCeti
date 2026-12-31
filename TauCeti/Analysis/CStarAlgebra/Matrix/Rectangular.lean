/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.LinearAlgebra.Matrix.ScalarMulMul
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Algebra.Order.GroupWithZero.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Norms of rectangular matrices over a C⋆-algebra

`CStarMatrix m n A` carries the operator norm for every pair of finite index types, and is a
C⋆-algebra when `m = n`. This file proves the rectangular forms of the C⋆-algebra facts about that
norm: it is submultiplicative, invariant under the conjugate transpose, satisfies the C⋆-identity,
is preserved by injective star homomorphisms applied entrywise, and is the maximum over the blocks
of a block-diagonal matrix.

## Main declarations

* `CStarMatrix.norm_mul_le`: `‖M N‖ ≤ ‖M‖ ‖N‖`.
* `CStarMatrix.norm_conjTranspose`, `CStarMatrix.norm_conjTranspose_mul_self`,
  `CStarMatrix.norm_mul_conjTranspose_self`: `‖Mᴴ‖ = ‖M‖`, `‖Mᴴ M‖ = ‖M‖ ‖M‖` and
  `‖M Mᴴ‖ = ‖M‖ ‖M‖`.
* `CStarMatrix.norm_ofMatrix_smul`, `CStarMatrix.norm_ofMatrix_neg`: `‖c x‖ = ‖c‖ ‖x‖` and
  `‖-x‖ = ‖x‖`, in the simp normal form of `ofMatrix`.
* `CStarMatrix.norm_map_le`, `CStarMatrix.norm_map_of_injective`: a star homomorphism
  applied entrywise does not increase norms, and preserves them when it is injective.
* `CStarMatrix.norm_ofMatrix_fromBlocks_zero₁₂_zero₂₁`: `‖x ⊕ y‖ = max ‖x‖ ‖y‖`.
* `CStarMatrix.norm_ofMatrix_scalarMulMul_le`: `‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖` for scalar matrices `α`
  and `β`. The algebra need not have a unit: the products are formed over its unitization.
* `CStarMatrix.norm_map_toSpanSingleton_le`: the entrywise image of a scalar matrix `x` under
  `z ↦ z • a` has norm at most `‖x‖ ‖a‖`.
* `CStarMatrix.norm_ofMatrix_sq_le_of_orthogonal_rows`: a scalar matrix with pairwise orthogonal
  rows of squared norm at most `c` has squared norm at most `c`. In particular the scalar matrix of
  an injective map of index types has norm at most `1`
  (`CStarMatrix.norm_ofMatrix_one_submatrix_left_le`,
  `CStarMatrix.norm_ofMatrix_one_submatrix_right_le`).
* `CStarMatrix.norm_ofMatrix_submatrix_le`, `CStarMatrix.norm_ofMatrix_submatrix_equiv`: passing
  to a submatrix does not increase norms, and reindexing preserves them.
* `CStarMatrix.norm_ofMatrix_kroneckerMap_swap`: exchanging the two factors of `[f (a i j) (b p q)]`
  preserves the norm.
* `CStarMatrix.norm_ofMatrix_of_unique`: the norm of a `1 × 1` matrix is the norm of its entry.
* `CStarMatrix.norm_ofMatrix_kronecker_one_le`: `‖α ⊗ 1‖ ≤ ‖α‖` for a scalar matrix `α`.

## Implementation notes

The proof of the rectangular C⋆-identity `norm_conjTranspose_mul_self` follows the proof of the
C⋆-identity for square matrices, `CStarMatrix.instCStarRing` in
`Mathlib.Analysis.CStarAlgebra.CStarMatrix`: it bounds `‖Mᴴ v‖²` by the inner product
`⟪v, Mᴴ M v⟫` and the operator norm of `Mᴴ M`.
-/

public section

open Matrix WithCStarModule CStarModule
open scoped InnerProductSpace ComplexOrder Kronecker

namespace CStarMatrix

variable {l m n p A : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [Fintype l] [PartialOrder A] [StarOrderedRing A] in
/-- Matrices act on row vectors, so the action of a product `M * N` is the action of `M`
followed by that of `N`. -/
theorem toCLM_mul_apply (M : CStarMatrix m n A) (N : CStarMatrix n l A) (v : C⋆ᵐᵒᵈ(A, m → A)) :
    toCLM (M * N) v = toCLM N (toCLM M v) := by
  ext j
  simp only [toCLM_apply_eq_sum, equiv_symm_pi_apply, mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

/-- The operator norm of rectangular matrices over a C⋆-algebra is submultiplicative. -/
protected theorem norm_mul_le (M : CStarMatrix m n A) (N : CStarMatrix n l A) :
    ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  rw [norm_def (M := M * N)]
  refine (toCLM (M * N)).opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [toCLM_mul_apply]
  calc ‖toCLM N (toCLM M v)‖ ≤ ‖N‖ * (‖M‖ * ‖v‖) :=
        ((toCLM N).le_opNorm _).trans (by gcongr; exacts [le_rfl, (toCLM M).le_opNorm v])
    _ = ‖M‖ * ‖N‖ * ‖v‖ := by ring

private theorem norm_conjTranspose_le (M : CStarMatrix m n A) : ‖M.conjTranspose‖ ≤ ‖M‖ := by
  refine norm_le_of_forall_inner_le (C := ‖M‖₊) fun v w ↦ ?_
  have h : ⟪w, toCLM M.conjTranspose v⟫_A = ⟪toCLM M w, v⟫_A :=
    inner_toCLM_conjTranspose_right (M := M) (v := w) (w := v)
  rw [h]
  calc ‖⟪toCLM M w, v⟫_A‖ ≤ ‖toCLM M w‖ * ‖v‖ := norm_inner_le _
    _ ≤ ‖M‖ * ‖w‖ * ‖v‖ := by gcongr; exact (toCLM M).le_opNorm w
    _ = _ := by simp only [coe_nnNorm]; ring

/-- The conjugate transpose preserves the norm of rectangular matrices over a C⋆-algebra. -/
@[simp]
theorem norm_conjTranspose (M : CStarMatrix m n A) : ‖M.conjTranspose‖ = ‖M‖ :=
  (norm_conjTranspose_le M).antisymm <| by
    simpa only [conjTranspose_conjTranspose] using norm_conjTranspose_le M.conjTranspose

/-- The C⋆-identity for rectangular matrices over a C⋆-algebra. -/
theorem norm_conjTranspose_mul_self (M : CStarMatrix m n A) :
    ‖M.conjTranspose * M‖ = ‖M‖ * ‖M‖ := by
  refine le_antisymm ((CStarMatrix.norm_mul_le _ _).trans_eq (by rw [norm_conjTranspose])) ?_
  suffices ‖M.conjTranspose‖ ≤ Real.sqrt ‖M.conjTranspose * M‖ by
    rw [norm_conjTranspose] at this
    simpa using mul_self_le_mul_self (norm_nonneg _) this
  rw [norm_def (M := M.conjTranspose)]
  refine (toCLM M.conjTranspose).opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (norm_nonneg _), norm_sq_eq A]
  have h : ⟪toCLM M.conjTranspose v, toCLM M.conjTranspose v⟫_A =
      ⟪v, toCLM (M.conjTranspose * M) v⟫_A := by
    rw [toCLM_mul_apply]
    exact inner_toCLM_conjTranspose_left (M := M) (v := v) (w := toCLM M.conjTranspose v)
  rw [h]
  calc _ ≤ ‖v‖ * ‖toCLM (M.conjTranspose * M) v‖ := norm_inner_le _
    _ ≤ ‖v‖ * (‖M.conjTranspose * M‖ * ‖v‖) := by
      gcongr
      exact (toCLM (M.conjTranspose * M)).le_opNorm v
    _ = _ := by ring

/-- The C⋆-identity for rectangular matrices over a C⋆-algebra, with the conjugate transpose on the
right. -/
theorem norm_mul_conjTranspose_self (M : CStarMatrix m n A) :
    ‖M * M.conjTranspose‖ = ‖M‖ * ‖M‖ := by
  simpa only [conjTranspose_conjTranspose, norm_conjTranspose] using
    norm_conjTranspose_mul_self M.conjTranspose

/-- The norm of a scalar multiple, with the scalar inside `ofMatrix` as in the simp normal form
`CStarMatrix.smul_of`. -/
@[simp]
theorem norm_ofMatrix_smul (c : ℂ) (x : Matrix m n A) :
    ‖ofMatrix (c • x)‖ = ‖c‖ * ‖ofMatrix x‖ := by
  rw [← smul_of, norm_smul]

/-- The norm of a negative, with the sign inside `ofMatrix` as in the simp normal form
`CStarMatrix.neg_of`. -/
@[simp]
theorem norm_ofMatrix_neg (x : Matrix m n A) : ‖ofMatrix (-x)‖ = ‖ofMatrix x‖ := by
  rw [← neg_of, norm_neg]

section StarHom

variable {F B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

omit [Fintype n] [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
private theorem map_conjTranspose_mul_self (π : F) (M : CStarMatrix m n A) :
    (M.map π).conjTranspose * M.map π = (M.conjTranspose * M).map π := by
  ext i j
  simp [mul_apply, map_sum, map_star]

/-- A star homomorphism of C⋆-algebras, applied entrywise, does not increase the norm of a
rectangular matrix. -/
theorem norm_map_le (π : F) (M : CStarMatrix m n A) : ‖M.map π‖ ≤ ‖M‖ := by
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [← norm_conjTranspose_mul_self, ← norm_conjTranspose_mul_self, map_conjTranspose_mul_self]
  exact NonUnitalStarAlgHom.norm_apply_le
    (mapₙₐ (n := n) (NonUnitalStarAlgHom.ofClass π : A →⋆ₙₐ[ℂ] B)) _

/-- An injective star homomorphism of C⋆-algebras, applied entrywise, preserves the norm of a
rectangular matrix. -/
theorem norm_map_of_injective (π : F) (hπ : Function.Injective π) (M : CStarMatrix m n A) :
    ‖M.map π‖ = ‖M‖ := by
  refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← norm_conjTranspose_mul_self, ← norm_conjTranspose_mul_self, map_conjTranspose_mul_self]
  exact NonUnitalStarAlgHom.norm_map
    (mapₙₐ (n := n) (NonUnitalStarAlgHom.ofClass π : A →⋆ₙₐ[ℂ] B)) (map_injective hπ) _

end StarHom

section Blocks

/-- The norm of a block-diagonal matrix over a C⋆-algebra, with rectangular blocks, is the
maximum of the norms of the blocks: `‖x ⊕ y‖ = max ‖x‖ ‖y‖`. -/
@[simp]
theorem norm_ofMatrix_fromBlocks_zero₁₂_zero₂₁ (x : Matrix m n A) (y : Matrix p l A) :
    ‖ofMatrix (fromBlocks x 0 0 y)‖ = max ‖ofMatrix x‖ ‖ofMatrix y‖ := by
  -- `φ` is the block-diagonal embedding of pairs of square matrices, read on `CStarMatrix`.
  let φ : CStarMatrix n n A × CStarMatrix l l A →⋆ₙₐ[ℂ] CStarMatrix (n ⊕ l) (n ⊕ l) A :=
    (NonUnitalStarAlgHom.ofClass (ofMatrixStarAlgEquiv (n := n ⊕ l) (A := A))).comp <|
      (fromBlocksNonUnitalStarAlgHom ℂ A n l).comp <|
        ((NonUnitalStarAlgHom.ofClass (ofMatrixStarAlgEquiv (n := n) (A := A)).symm).comp
          (.fst ℂ _ _)).prod
        ((NonUnitalStarAlgHom.ofClass (ofMatrixStarAlgEquiv (n := l) (A := A)).symm).comp
          (.snd ℂ _ _))
  have hφ : Function.Injective φ :=
    ofMatrixStarAlgEquiv.injective.comp <| (fromBlocksNonUnitalStarAlgHom_injective ℂ A n l).comp <|
      (ofMatrixStarAlgEquiv (n := n) (A := A)).symm.injective.prodMap
        (ofMatrixStarAlgEquiv (n := l) (A := A)).symm.injective
  have key : (ofMatrix (fromBlocks x 0 0 y)).conjTranspose * ofMatrix (fromBlocks x 0 0 y) =
      φ ((ofMatrix x).conjTranspose * ofMatrix x, (ofMatrix y).conjTranspose * ofMatrix y) :=
    ofMatrix.symm.injective <| by
      simp [φ, ofMatrixStarAlgEquiv_apply, fromBlocks_conjTranspose, fromBlocks_multiply]
  refine (mul_self_inj (norm_nonneg _) (by positivity)).1 ?_
  rw [← norm_conjTranspose_mul_self, key, NonUnitalStarAlgHom.norm_map φ hφ, Prod.norm_def]
  simp only [norm_conjTranspose_mul_self]
  rcases le_total ‖ofMatrix x‖ ‖ofMatrix y‖ with h | h
  · rw [max_eq_right h, max_eq_right (mul_self_le_mul_self (norm_nonneg _) h)]
  · rw [max_eq_left h, max_eq_left (mul_self_le_mul_self (norm_nonneg _) h)]

end Blocks

/-- Multiplying a matrix over a C⋆-algebra on both sides by scalar matrices,
`‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖`. The algebra need not have a unit. -/
theorem norm_ofMatrix_scalarMulMul_le (α : Matrix l m ℂ) (x : Matrix m n A) (β : Matrix n p ℂ) :
    ‖ofMatrix (scalarMulMul α x β)‖ ≤ ‖ofMatrix α‖ * ‖ofMatrix x‖ * ‖ofMatrix β‖ := by
  let ι : A →⋆ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalStarAlgHom ℂ A
  have hι : Function.Injective ι := Unitization.inr_injective
  let σ : ℂ →⋆ₙₐ[ℂ] Unitization ℂ A :=
    (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
  have key : (ofMatrix (scalarMulMul α x β)).map ι =
      (ofMatrix α).map σ * (ofMatrix x).map ι * (ofMatrix β).map σ := by
    ext i j : 1
    simp only [map_apply, ofMatrix_apply, scalarMulMul_apply, map_sum, map_smul, mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hσ (z : ℂ) : σ z = algebraMap ℂ (Unitization ℂ A) z := by simp [σ]
    rw [hσ, hσ, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]
  rw [← norm_map_of_injective ι hι, key, ← norm_map_of_injective ι hι (ofMatrix x)]
  refine (CStarMatrix.norm_mul_le _ _).trans (mul_le_mul ((CStarMatrix.norm_mul_le _ _).trans ?_)
    (norm_map_le σ _) (norm_nonneg _) (by positivity))
  gcongr
  exact norm_map_le σ _

/-- The entrywise image of the scalar matrix `x` under `z ↦ z • a` has norm at most `‖x‖ ‖a‖`:
it is the product of `x` and the diagonal matrix `diag(a, …, a)`. -/
theorem norm_map_toSpanSingleton_le (a : A) (x : CStarMatrix m n ℂ) :
    ‖x.map (LinearMap.toSpanSingleton ℂ A a)‖ ≤ ‖x‖ * ‖a‖ := by
  classical
  have h : x.map (LinearMap.toSpanSingleton ℂ A a) = ofMatrix (scalarMulMul (ofMatrix.symm x)
      (diagonal fun _ : n ↦ a) (ofMatrix.symm (1 : CStarMatrix n n ℂ))) := by
    ext i j
    simp [scalarMulMul_apply, diagonal_apply, Matrix.one_apply]
  rw [h]
  refine (norm_ofMatrix_scalarMulMul_le _ _ _).trans ?_
  rw [norm_ofMatrix_diagonal, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  calc _ ≤ ‖x‖ * ‖a‖ * 1 := by
        gcongr
        exacts [pi_norm_const_le (ι := n) a, CStarRing.norm_one_le]
    _ = _ := mul_one _

/-- A scalar matrix whose rows are pairwise orthogonal vectors of squared norm at most `c` has
squared operator norm at most `c`: its product with its conjugate transpose is the diagonal matrix
of the squared norms of the rows. -/
theorem norm_ofMatrix_sq_le_of_orthogonal_rows {α : Matrix l m ℂ} {c : ℝ} (hc : 0 ≤ c)
    (horth : ∀ i j, i ≠ j → ∑ k, α i k * star (α j k) = 0) (hrow : ∀ i, ∑ k, ‖α i k‖ ^ 2 ≤ c) :
    ‖ofMatrix α‖ ^ 2 ≤ c := by
  classical
  have h : ofMatrix α * (ofMatrix α).conjTranspose =
      ofMatrix (diagonal fun i ↦ ((∑ k, ‖α i k‖ ^ 2 : ℝ) : ℂ)) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_apply, RCLike.mul_conj]
    · simpa [mul_apply, hij] using horth i j hij
  rw [sq, ← norm_mul_conjTranspose_self, h, norm_ofMatrix_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).2 fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact hrow i

/-- The scalar matrix `[δ (e i) j]` of an injective map `e` of index types has norm at most `1`:
its rows are distinct standard basis vectors. -/
theorem norm_ofMatrix_one_submatrix_left_le [DecidableEq m] {e : l → m}
    (he : Function.Injective e) : ‖ofMatrix ((1 : Matrix m m ℂ).submatrix e id)‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 <|
    norm_ofMatrix_sq_le_of_orthogonal_rows zero_le_one (fun i j hij ↦ ?_) fun i ↦ ?_
  · simp [Matrix.one_apply, he.ne hij]
  · simp [Matrix.one_apply, apply_ite norm, ite_pow]

/-- The scalar matrix `[δ i (e j)]` of an injective map `e` of index types has norm at most `1`:
its columns are distinct standard basis vectors. -/
theorem norm_ofMatrix_one_submatrix_right_le [DecidableEq m] {e : l → m}
    (he : Function.Injective e) : ‖ofMatrix ((1 : Matrix m m ℂ).submatrix id e)‖ ≤ 1 := by
  rw [← norm_conjTranspose]
  convert norm_ofMatrix_one_submatrix_left_le he using 2
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- Selecting distinct rows and distinct columns of a matrix over a C⋆-algebra does not increase
its norm. -/
theorem norm_ofMatrix_submatrix_le (x : Matrix m n A) {e : l → m} {f : p → n}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖ofMatrix (x.submatrix e f)‖ ≤ ‖ofMatrix x‖ := by
  classical
  rw [submatrix_eq_scalarMulMul (R := ℂ)]
  exact (norm_ofMatrix_scalarMulMul_le _ _ _).trans <|
    TauCeti.mul_mul_le_of_le_one (norm_nonneg _) (norm_nonneg _)
      (norm_ofMatrix_one_submatrix_left_le he) (norm_ofMatrix_one_submatrix_right_le hf)

/-- Reindexing a rectangular matrix over a C⋆-algebra preserves its norm. -/
@[simp]
theorem norm_ofMatrix_submatrix_equiv (x : Matrix m n A) (e : l ≃ m) (f : p ≃ n) :
    ‖ofMatrix (x.submatrix e f)‖ = ‖ofMatrix x‖ :=
  (norm_ofMatrix_submatrix_le x e.injective f.injective).antisymm <| by
    simpa using norm_ofMatrix_submatrix_le (x.submatrix e f) e.symm.injective f.symm.injective

/-- Exchanging the two factors of the matrix `[f (a i j) (b p q)]` over a C⋆-algebra, with rows
`(i, p)` and columns `(j, q)`, preserves its norm. -/
theorem norm_ofMatrix_kroneckerMap_swap {α β : Type*} (f : α → β → A) (a : Matrix m n α)
    (b : Matrix l p β) :
    ‖ofMatrix (kroneckerMap (fun y x ↦ f x y) b a)‖ = ‖ofMatrix (kroneckerMap f a b)‖ := by
  have h : kroneckerMap (fun y x ↦ f x y) b a =
      (kroneckerMap f a b).submatrix (Equiv.prodComm l m) (Equiv.prodComm p n) := by
    ext
    simp
  rw [h, norm_ofMatrix_submatrix_equiv]

/-- The norm of a `1 × 1` matrix over a C⋆-algebra is the norm of its entry. -/
@[simp]
theorem norm_ofMatrix_of_unique [Unique m] [Unique n] (x : Matrix m n A) :
    ‖ofMatrix x‖ = ‖x default default‖ := by
  have h : ofMatrix (x.submatrix (Equiv.ofUnique (Fin 1) m) (Equiv.ofUnique (Fin 1) n)) =
      toOneByOne (Fin 1) ℂ A (x default default) := by
    ext
    simp [Subsingleton.elim _ (default : m), Subsingleton.elim _ (default : n)]
  rw [← norm_ofMatrix_submatrix_equiv x (Equiv.ofUnique (Fin 1) m) (Equiv.ofUnique (Fin 1) n), h]
  -- `toOneByOne` uses the `Fintype` instance of a type with one element, not that of `Fin 1`
  convert norm_toOneByOne (ι := Fin 1) (x default default)

/-- The Kronecker product of a scalar matrix with an identity matrix has norm at most that of the
matrix: `‖α ⊗ 1‖ ≤ ‖α‖`. -/
theorem norm_ofMatrix_kronecker_one_le {k : Type*} [Fintype k] [DecidableEq k]
    (α : Matrix m n ℂ) : ‖ofMatrix (α ⊗ₖ (1 : Matrix k k ℂ))‖ ≤ ‖ofMatrix α‖ := by
  classical
  let φ : CStarMatrix n n ℂ →⋆ₐ[ℂ] CStarMatrix (n × k) (n × k) ℂ :=
    (ofMatrixStarAlgEquiv.toStarAlgHom.comp (kroneckerOneStarAlgHom ℂ k)).comp
      ofMatrixStarAlgEquiv.symm.toStarAlgHom
  have h : (ofMatrix (α ⊗ₖ (1 : Matrix k k ℂ))).conjTranspose *
      ofMatrix (α ⊗ₖ (1 : Matrix k k ℂ)) = φ ((ofMatrix α).conjTranspose * ofMatrix α) :=
    ofMatrix.symm.injective <| by
      simp [φ, ofMatrixStarAlgEquiv_apply, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul]
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [← norm_conjTranspose_mul_self, ← norm_conjTranspose_mul_self, h]
  exact NonUnitalStarAlgHom.norm_apply_le φ _

end CStarMatrix
