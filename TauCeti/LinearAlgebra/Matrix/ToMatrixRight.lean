/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Matrices of linear maps between based modules over a noncommutative ring

Over a possibly noncommutative ring `R`, Mathlib's `LinearMap.toMatrixRight'` identifies the
`R`-linear maps `(ι → R) → (κ → R)` of left modules of row vectors with the `ι × κ` matrices, a
matrix `A` acting by `x ↦ x A` (`Matrix.vecMul`). In this convention the matrix of a composite
`g ∘ f` is the product `A_f A_g`, in this order. This file transports the identification to left
`R`-modules with finite bases: for bases `b` of `M` and `c` of `N`, the matrix
`LinearMap.toMatrixRight b c f` of `f : M →ₗ[R] N` has as its `i`-th row the coordinates in `c` of
`f (b i)`. Its invertible counterpart `LinearEquiv.toMatrixRightGL` is the matrix of a linear
equivalence between modules with bases indexed by the same type.

Mathlib's `LinearMap.toMatrix` instead writes the coordinates of `f (b j)` in the `j`-th column,
and requires the ring to be commutative. The row convention is the one in which the torsion of a
based chain complex over a group ring `ℤ[π]`, and the change of basis between two bases of a free
module, are usually written, as in Milnor's *Whitehead torsion*.

## Main definitions

* `LinearMap.toMatrixRight`: the matrix, acting on row vectors, of a linear map between modules
  with finite bases.
* `LinearEquiv.toMatrixRightGL`: the invertible matrix of a linear equivalence in bases indexed by
  the same type.

## Main results

* `LinearMap.toMatrixRight_apply`: the `(i, j)` entry of the matrix of `f` is the `j`-th coordinate
  of `f (b i)`.
* `LinearMap.vecMul_toMatrixRight`, `LinearMap.repr_toMatrixRight_symm_apply`: the matrix acts on
  coordinate row vectors as the linear map acts on `M`.
* `LinearMap.toMatrixRight_comp`: the matrix of `g ∘ₗ f` is the product of the matrix of `f` and
  that of `g`.
* `LinearMap.toMatrixRight_reindex`: reindexing the bases relabels rows and columns.
* `LinearMap.toMatrixRight_prodMap`: the matrix of `f × g` in product bases is block diagonal.
* `LinearEquiv.toMatrixRightGL_trans`, `LinearEquiv.inv_toMatrixRightGL`: the invertible matrices
  are multiplicative.
* `LinearEquiv.toMatrixRightGL_refl_reindex`: the matrix of the identity from a reindexed basis to
  the original basis is a permutation matrix.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426, §3.
-/

public section

noncomputable section

open Matrix Module

variable {R : Type*} [Semiring R]
variable {ι κ μ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable {M N P M' N' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

namespace LinearMap

/-- The matrix of a linear map `f : M →ₗ[R] N` in finite bases `b` of `M` and `c` of `N`, **acting
on row vectors**: its `i`-th row is the coordinate vector of `f (b i)` in the basis `c`
(`LinearMap.toMatrixRight_apply`), so that `x ↦ x A` is `f` in coordinates
(`LinearMap.vecMul_toMatrixRight`). This is the based form of `LinearMap.toMatrixRight'`, and makes
sense over a noncommutative ring. -/
def toMatrixRight [Finite κ] (b : Basis ι R M) (c : Basis κ R N) :
    (M →ₗ[R] N) ≃+ Matrix ι κ R where
  toFun f := toMatrixRight' (c.equivFun.toLinearMap ∘ₗ f ∘ₗ b.equivFun.symm.toLinearMap)
  invFun A := c.equivFun.symm.toLinearMap ∘ₗ A.toLinearMapRight' ∘ₗ b.equivFun.toLinearMap
  left_inv f := LinearMap.ext fun x ↦ by
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  right_inv A := by
    have h : c.equivFun.toLinearMap ∘ₗ (c.equivFun.symm.toLinearMap ∘ₗ A.toLinearMapRight' ∘ₗ
        b.equivFun.toLinearMap) ∘ₗ b.equivFun.symm.toLinearMap = A.toLinearMapRight' :=
      LinearMap.ext fun v ↦ by
        simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact (congrArg toMatrixRight' h).trans (toMatrixRight'.apply_symm_apply A)
  map_add' f g := by
    simp only [add_comp, comp_add, map_add]

/-- Multiplying the coordinate row vector of `x` by the matrix of `f` gives the coordinate row
vector of `f x`. -/
@[simp]
theorem vecMul_toMatrixRight [Finite κ] (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N)
    (x : M) : b.repr x ᵥ* toMatrixRight b c f = c.repr (f x) := by
  rw [← b.equivFun_apply, ← c.equivFun_apply]
  simp only [toMatrixRight, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← Matrix.toLinearMapRight'_apply, LinearEquiv.symm_apply_apply]
  simp

/-- The linear map with matrix `A` sends `x` to the vector whose coordinate row vector is the
coordinate row vector of `x` multiplied by `A`. -/
@[simp]
theorem repr_toMatrixRight_symm_apply [Finite κ] (b : Basis ι R M) (c : Basis κ R N)
    (A : Matrix ι κ R) (x : M) : c.repr ((toMatrixRight b c).symm A x) = b.repr x ᵥ* A := by
  rw [← vecMul_toMatrixRight b c, AddEquiv.apply_symm_apply]

/-- The `(i, j)` entry of the matrix of `f` is the `j`-th coordinate of `f (b i)`. -/
@[simp]
theorem toMatrixRight_apply [Finite κ] (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N)
    (i : ι) (j : κ) : toMatrixRight b c f i j = c.repr (f (b i)) j := by
  have hb : b.equivFun (b i) = Pi.single i 1 := by
    ext k
    simp [Pi.single_apply, eq_comm]
  rw [← Matrix.row_apply (toMatrixRight b c f) i j, ← single_one_vecMul, ← hb,
    Basis.equivFun_apply, vecMul_toMatrixRight]

/-- In the standard bases of coordinate vectors, the matrix of `f` is `LinearMap.toMatrixRight' f`.
-/
@[simp]
theorem toMatrixRight_pi_basisFun [Finite κ] (f : (ι → R) →ₗ[R] κ → R) :
    toMatrixRight (Pi.basisFun R ι) (Pi.basisFun R κ) f = toMatrixRight' f := by
  ext i j
  rw [toMatrixRight_apply, Pi.basisFun_apply, Pi.basisFun_repr, ← vecMul_toMatrixRight',
    single_one_vecMul, Matrix.row_apply]

/-- **The matrix of a composite is the product of the matrices**, in the order of the row
convention: the matrix of `g ∘ₗ f` is the matrix of `f` times the matrix of `g`. -/
theorem toMatrixRight_comp [Fintype κ] [DecidableEq κ] [Finite μ] (b : Basis ι R M)
    (c : Basis κ R N) (d : Basis μ R P) (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    toMatrixRight b d (g ∘ₗ f) = toMatrixRight b c f * toMatrixRight c d g := by
  simp only [toMatrixRight, AddEquiv.coe_mk, Equiv.coe_fn_mk, ← toMatrixRight'_comp]
  congr 1
  ext x
  simp

/-- The matrix of the identity in a single basis is the identity matrix. -/
@[simp]
theorem toMatrixRight_id (b : Basis ι R M) : toMatrixRight b b (LinearMap.id : M →ₗ[R] M) = 1 := by
  ext i j
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- Reindexing the bases along `σ` and `τ` relabels the rows along `σ` and the columns along `τ`. -/
theorem toMatrixRight_reindex [Finite κ] [Finite κ'] (b : Basis ι R M) (c : Basis κ R N)
    (σ : ι ≃ ι') (τ : κ ≃ κ') (f : M →ₗ[R] N) :
    toMatrixRight (b.reindex σ) (c.reindex τ) f =
      (toMatrixRight b c f).submatrix σ.symm τ.symm := by
  ext i j
  simp

/-- **The matrix of a product map in product bases is block diagonal**, with the matrices of the
two factors as its diagonal blocks. -/
theorem toMatrixRight_prodMap [Finite κ] [Finite κ'] (b : Basis ι R M) (b' : Basis ι' R M')
    (c : Basis κ R N) (c' : Basis κ' R N') (f : M →ₗ[R] N) (g : M' →ₗ[R] N') :
    toMatrixRight (b.prod b') (c.prod c') (f.prodMap g) =
      fromBlocks (toMatrixRight b c f) 0 0 (toMatrixRight b' c' g) := by
  ext (i | i) (j | j) <;> simp [Basis.prod_repr_inl, Basis.prod_repr_inr]

end LinearMap

namespace LinearEquiv

/-- The invertible matrix, acting on row vectors, of a linear equivalence `e : M ≃ₗ[R] N` in bases
`b` of `M` and `c` of `N` indexed by the same finite type: the matrix
`LinearMap.toMatrixRight b c e`, whose inverse is the matrix of `e.symm`. -/
def toMatrixRightGL (b : Basis ι R M) (c : Basis ι R N) (e : M ≃ₗ[R] N) : GL ι R where
  val := LinearMap.toMatrixRight b c e
  inv := LinearMap.toMatrixRight c b e.symm
  val_inv := by
    rw [← LinearMap.toMatrixRight_comp, ← coe_trans, self_trans_symm, refl_toLinearMap,
      LinearMap.toMatrixRight_id]
  inv_val := by
    rw [← LinearMap.toMatrixRight_comp, ← coe_trans, symm_trans_self, refl_toLinearMap,
      LinearMap.toMatrixRight_id]

/-- The invertible matrix of `e` is `LinearMap.toMatrixRight b c e`. -/
@[simp]
theorem coe_toMatrixRightGL (b : Basis ι R M) (c : Basis ι R N) (e : M ≃ₗ[R] N) :
    (e.toMatrixRightGL b c : Matrix ι ι R) = LinearMap.toMatrixRight b c e :=
  (rfl)

/-- The inverse of the matrix of `e` is the matrix of `e.symm`. -/
@[simp]
theorem inv_toMatrixRightGL (b : Basis ι R M) (c : Basis ι R N) (e : M ≃ₗ[R] N) :
    (e.toMatrixRightGL b c)⁻¹ = e.symm.toMatrixRightGL c b :=
  Units.ext (rfl)

/-- **The matrix of a composite is the product of the matrices**, in the order of the row
convention. -/
theorem toMatrixRightGL_trans (b : Basis ι R M) (c : Basis ι R N) (d : Basis ι R P)
    (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P) :
    (e.trans e').toMatrixRightGL b d = e.toMatrixRightGL b c * e'.toMatrixRightGL c d :=
  Units.ext (by
    rw [Units.val_mul, coe_toMatrixRightGL, coe_toMatrixRightGL, coe_toMatrixRightGL, coe_trans,
      LinearMap.toMatrixRight_comp b c d])

/-- The matrix of the identity in a single basis is `1`. -/
@[simp]
theorem toMatrixRightGL_refl (b : Basis ι R M) : (refl R M).toMatrixRightGL b b = 1 :=
  Units.ext (by rw [coe_toMatrixRightGL, refl_toLinearMap, LinearMap.toMatrixRight_id,
    Units.val_one])

/-- Reindexing both bases along the same `σ` reindexes the invertible matrix along `σ`. -/
theorem toMatrixRightGL_reindex (b : Basis ι R M) (c : Basis ι R N) (σ : ι ≃ ι') (e : M ≃ₗ[R] N) :
    e.toMatrixRightGL (b.reindex σ) (c.reindex σ) = σ.reindexGL R (e.toMatrixRightGL b c) :=
  Units.ext (by
    rw [coe_toMatrixRightGL, LinearMap.toMatrixRight_reindex, Equiv.coe_reindexGL,
      coe_toMatrixRightGL])

/-- The matrix of the identity from the basis `b` reindexed along a permutation `π` to `b` itself
is the permutation matrix `TauCeti.permutationGL π`. -/
theorem toMatrixRightGL_refl_reindex (b : Basis ι R M) (π : Equiv.Perm ι) :
    (refl R M).toMatrixRightGL (b.reindex π) b = TauCeti.permutationGL π :=
  Units.ext (by
    ext i j
    simp [Finsupp.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm])

end LinearEquiv
