/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product

/-!
# Coefficient matrices of tensor powers of a comodule

Let `V` be a finitely generated right comodule over a bialgebra `C`, with a basis `b` indexed by
`ι`. The tensor power `tensorPow V n` has the monomial basis `FGComoduleCat.tensorPowBasis b n`,
indexed by the words `Fin n → ι`. If `c` is the coefficient matrix of `b`, the entry of the
coefficient matrix of `tensorPowBasis b n` at the words `v` and `w` is the ordered product
`c (v 0) (w 0) * c (v 1) (w 1) * ⋯`. When `C` is commutative this is the `n`-th Kronecker power of
the coefficient matrix of `b`.

Together with `Module.Basis.map_coact_iff_coefficientMatrix`, which says that a linear map is a
morphism of comodules exactly when its matrix intertwines the coefficient matrices, this turns
questions about morphisms between tensor powers of `V` into questions about scalar matrices
intertwining Kronecker powers of one matrix.

## Main definitions

* `TauCeti.FGComoduleCat.tensorPowBasis`: the monomial basis of a tensor power.

## Main results

* `TauCeti.Comodule.coefficientMatrix_reindex`, `TauCeti.Comodule.coefficientMatrix_trivial` and
  `TauCeti.Comodule.coefficientMatrix_tensorProduct_apply`: the coefficient matrices of a
  reindexed basis, of a trivial comodule and of a tensor product.
* `TauCeti.FGComoduleCat.coefficientMatrix_tensorPowBasis_apply`: the entries of the coefficient
  matrix of a tensor power are ordered products.
* `TauCeti.FGComoduleCat.coefficientMatrix_tensorPowBasis`: over a commutative bialgebra the
  coefficient matrix of a tensor power is a Kronecker power.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for the coefficients of a tensor product of
  comodules.
-/

public section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace TauCeti

universe u v

namespace Comodule

section Coalgebra

variable {R C M ι κ : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- Reindexing a basis reindexes the rows and columns of its coefficient matrix. -/
@[simp]
theorem coefficientMatrix_reindex [Comodule R C M] (b : Basis ι R M) (e : ι ≃ κ) :
    coefficientMatrix (C := C) (b.reindex e) =
      (coefficientMatrix (C := C) b).submatrix e.symm e.symm := by
  ext i j
  have h : (b.reindex e).coord i = b.coord (e.symm i) := by
    ext m
    simp
  rw [Matrix.submatrix_apply, coefficientMatrix_apply, coefficientMatrix_apply, h,
    Basis.reindex_apply]

end Coalgebra

section Bialgebra

variable {R C M N ι κ : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The coefficient matrix of a trivial comodule in any basis is the identity matrix. -/
theorem coefficientMatrix_trivial [DecidableEq ι] (b : Basis ι R M) :
    letI := trivial (R := R) (C := C) (M := M)
    coefficientMatrix (C := C) b = 1 := by
  let _ := trivial (R := R) (C := C) (M := M)
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_def, trivial_coact_apply]
  simp [Matrix.one_apply, Finsupp.single_apply]

/-- The entries of the coefficient matrix of a tensor product of comodules, in the product of two
bases, are the products of the entries of the two coefficient matrices, in this order. -/
theorem coefficientMatrix_tensorProduct_apply [Comodule R C M] [Comodule R C N]
    (b : Basis ι R M) (c : Basis κ R N) (i j : ι × κ) :
    letI := tensor R C M N
    coefficientMatrix (C := C) (b.tensorProduct c) i j =
      coefficientMatrix (C := C) b i.1 j.1 * coefficientMatrix (C := C) c i.2 j.2 := by
  let _ := tensor R C M N
  obtain ⟨i, i'⟩ := i
  have h : (b.tensorProduct c).coord (i, i') =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ[R] c.coord i') := by
    ext m n
    simp [mul_comm]
  rw [coefficientMatrix_apply, coefficientMatrix_apply, coefficientMatrix_apply, h,
    Basis.tensorProduct_apply', matrixCoefficient_tensor]

end Bialgebra

end Comodule

namespace FGComoduleCat

variable {R : Type u} [CommSemiring R] {C : Type v} {ι : Type*}

section Semiring

variable [Semiring C] [Bialgebra R C] {V : FGComoduleCat.{u, v, u} R C}

/-- The monomial basis of the tensor power `tensorPow V n` attached to a basis of `V`, indexed by
the words of length `n` in the index type. -/
noncomputable def tensorPowBasis (b : Basis ι R V) :
    (n : ℕ) → Basis (Fin n → ι) R ↥(tensorPow V n)
  | 0 => (Basis.singleton (Fin 0 → ι) R : Basis (Fin 0 → ι) R R)
  | n + 1 => (Basis.tensorProduct b (tensorPowBasis b n) : Basis (ι × (Fin n → ι)) R
      (V ⊗[R] ↥(tensorPow V n))).reindex (Fin.consEquiv fun _ ↦ ι)

/-- The monomial basis of the zeroth tensor power consists of `1`. -/
theorem tensorPowBasis_zero_apply (b : Basis ι R V) (w : Fin 0 → ι) :
    tensorPowBasis b 0 w = (1 : R) :=
  Basis.singleton_apply _ _ _

/-- The monomial basis vector of a word is the tensor product of the basis vector of its first
letter and the monomial basis vector of the remaining word. -/
theorem tensorPowBasis_succ_apply (b : Basis ι R V) (n : ℕ) (w : Fin (n + 1) → ι) :
    tensorPowBasis b (n + 1) w = b (w 0) ⊗ₜ[R] tensorPowBasis b n (Fin.tail w) :=
  (Basis.reindex_apply _ _ _).trans (Basis.tensorProduct_apply' _ _ _)

/-- The coordinates of a pure tensor in the monomial basis. -/
theorem tensorPowBasis_succ_repr_tmul (b : Basis ι R V) (n : ℕ) (x : V) (y : ↥(tensorPow V n))
    (w : Fin (n + 1) → ι) :
    (tensorPowBasis b (n + 1)).repr (x ⊗ₜ[R] y : V ⊗[R] ↥(tensorPow V n)) w =
      b.repr x (w 0) * (tensorPowBasis b n).repr y (Fin.tail w) := by
  have h : (tensorPowBasis b (n + 1)).repr (x ⊗ₜ[R] y : V ⊗[R] ↥(tensorPow V n)) w =
      (Basis.tensorProduct b (tensorPowBasis b n)).repr (x ⊗ₜ[R] y) (w 0, Fin.tail w) :=
    Basis.repr_reindex_apply ..
  exact h.trans ((Basis.tensorProduct_repr_tmul_apply _ _ x y (w 0) (Fin.tail w)).trans
    (mul_comm _ _))

/-- The entry of the coefficient matrix of a tensor power at two words is the ordered product of
the entries of the coefficient matrix at their letters. The coefficient bialgebra need not be
commutative. -/
theorem coefficientMatrix_tensorPowBasis_apply (b : Basis ι R V) :
    ∀ (n : ℕ) (v w : Fin n → ι),
      Comodule.coefficientMatrix (C := C) (tensorPowBasis b n) v w =
        (List.ofFn fun i ↦ Comodule.coefficientMatrix (C := C) b (v i) (w i)).prod
  | 0, v, w => by
    classical
    have h := congrFun₂ (Comodule.coefficientMatrix_trivial (C := C)
      (Basis.singleton (Fin 0 → ι) R)) v w
    rw [Subsingleton.elim v w, Matrix.one_apply_eq] at h
    rw [List.ofFn_zero, List.prod_nil, Subsingleton.elim v w]
    exact h
  | n + 1, v, w => by
    have h := (congrFun₂ (Comodule.coefficientMatrix_reindex (C := C)
      (M := ↥(V ⊗ tensorPow V n)) (Basis.tensorProduct b (tensorPowBasis b n))
      (Fin.consEquiv fun _ ↦ ι)) v w).trans
      (Comodule.coefficientMatrix_tensorProduct_apply (C := C) b (tensorPowBasis b n)
        ((Fin.consEquiv fun _ ↦ ι).symm v) ((Fin.consEquiv fun _ ↦ ι).symm w))
    rw [List.ofFn_succ, List.prod_cons]
    refine h.trans (congrArg (Comodule.coefficientMatrix (C := C) b (v 0) (w 0) * ·) ?_)
    exact coefficientMatrix_tensorPowBasis_apply b n (fun i ↦ v i.succ) fun i ↦ w i.succ

end Semiring

variable [CommSemiring C] [Bialgebra R C] {V : FGComoduleCat.{u, v, u} R C}

/-- Over a commutative bialgebra the coefficient matrix of the `n`-th tensor power of a comodule,
in the monomial basis, is the `n`-th Kronecker power of the coefficient matrix. -/
theorem coefficientMatrix_tensorPowBasis (b : Basis ι R V) (n : ℕ) :
    Comodule.coefficientMatrix (C := C) (tensorPowBasis b n) =
      (Comodule.coefficientMatrix (C := C) b).kroneckerPower (Fin n) := by
  ext v w
  rw [coefficientMatrix_tensorPowBasis_apply, Matrix.kroneckerPower_apply, List.prod_ofFn]

end FGComoduleCat

end TauCeti
