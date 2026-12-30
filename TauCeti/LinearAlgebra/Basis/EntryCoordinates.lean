/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.Basis.Pi
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.TensorProduct.Free

/-!
# Coordinates of the entries of a matrix

Let `C` be an algebra over a commutative ring `R` with a finite basis `b` indexed by `κ`. Writing
every entry of an `ι × ι'` matrix over `C` in the basis `b` gives an `(ι × κ) × ι'` matrix over `R`.
On columns this is `Module.Basis.piEquivFun`. Left multiplication by a square matrix `M` over `C`
becomes left multiplication by the block matrix whose blocks are the matrices of multiplication by
the entries of `M`. For algebras of the form `C = S ⊗[k] B` with the basis induced by a basis of
`B`, both constructions are natural in `S`.

## Main declarations

* `Module.Basis.matrixEquivFun`: the coordinates of the entries of a matrix;
* `Module.Basis.matrixEquivFun_mul`: the coordinates of a product of matrices;
* `Module.Basis.matrixEquivFun_map_rTensor`, `Module.Basis.comp_map_leftMulMatrix_map_rTensor`:
  naturality in `S` for the algebras `S ⊗[k] B`.
-/

public section

open Matrix
open scoped TensorProduct

noncomputable section

namespace Module.Basis

section Coordinates

variable {R M κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Finite κ]

/-- The coordinates in a finite basis `b` of the entries of an `ι × ι'` matrix, as a matrix with
rows indexed by `ι × κ`. The columns are the coordinates `Module.Basis.piEquivFun` of the columns of
the given matrix. -/
def matrixEquivFun (b : Module.Basis κ R M) (ι ι' : Type*) :
    Matrix ι ι' M ≃ Matrix (ι × κ) ι' R where
  toFun h := of fun x j ↦ b.piEquivFun ι (h.col j) x
  invFun Y := of fun i j ↦ (b.piEquivFun ι).symm (Y.col j) i
  left_inv h := Matrix.ext fun i j ↦ congrFun ((b.piEquivFun ι).symm_apply_apply (h.col j)) i
  right_inv Y := Matrix.ext fun x j ↦ congrFun ((b.piEquivFun ι).apply_symm_apply (Y.col j)) x

variable (b : Module.Basis κ R M) {ι ι' : Type*}

@[simp]
theorem matrixEquivFun_apply (h : Matrix ι ι' M) (x : ι × κ) (j : ι') :
    b.matrixEquivFun ι ι' h x j = b.repr (h x.1 j) x.2 :=
  b.piEquivFun_apply (h.col j) x

@[simp]
theorem repr_matrixEquivFun_symm_apply (Y : Matrix (ι × κ) ι' R) (i : ι) (j : ι') (l : κ) :
    b.repr ((b.matrixEquivFun ι ι').symm Y i j) l = Y (i, l) j :=
  b.repr_piEquivFun_symm_apply (Y.col j) i l

end Coordinates

/-- Multiplying a matrix `h` over `C` on the left by `M` multiplies the coordinates of its entries
by the block matrix of the left multiplications by the entries of `M`. This is
`Algebra.comp_map_leftMulMatrix_mulVec_piEquivFun` for each column. -/
theorem matrixEquivFun_mul {R C κ ι ι' ι'' : Type*} [CommSemiring R] [Semiring C] [Algebra R C]
    [Fintype κ] [DecidableEq κ] [Fintype ι'] (b : Module.Basis κ R C) (M : Matrix ι ι' C)
    (h : Matrix ι' ι'' C) :
    b.matrixEquivFun ι ι'' (M * h) =
      comp ι ι' κ κ R (M.map (Algebra.leftMulMatrix b)) * b.matrixEquivFun ι' ι'' h :=
  Matrix.ext fun x j ↦
    (congrFun (Algebra.comp_map_leftMulMatrix_mulVec_piEquivFun b M (h.col j)) x).symm

section TensorProduct

variable {k S T B ι ι' κ : Type*} [CommSemiring k] [CommSemiring S] [Algebra k S] [CommSemiring T]
  [Algebra k T] [Semiring B] [Algebra k B] (b : Module.Basis κ k B) (f : S →ₐ[k] T)

/-- The coordinates of the entries of a matrix over `S ⊗[k] B` are natural in `S`. -/
theorem matrixEquivFun_map_rTensor [Finite κ] (h : Matrix ι ι' (S ⊗[k] B)) :
    (Algebra.TensorProduct.basis T b).matrixEquivFun ι ι'
        (h.map (Algebra.TensorProduct.rTensor B f)) =
      ((Algebra.TensorProduct.basis S b).matrixEquivFun ι ι' h).map f := by
  ext x j
  rw [Matrix.map_apply, matrixEquivFun_apply, matrixEquivFun_apply]
  -- `h.map g x.1 j` is `g (h x.1 j)` by definition, and on elements the algebra map `rTensor B f`
  -- is the linear map `f.toLinearMap.rTensor B`.
  exact Algebra.TensorProduct.basis_repr_rTensor b f _ _

/-- The block matrix of the left multiplications by the entries of a matrix over `S ⊗[k] B` is
natural in `S`. -/
theorem comp_map_leftMulMatrix_map_rTensor [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι' (S ⊗[k] B)) :
    comp ι ι' κ κ T ((M.map (Algebra.TensorProduct.rTensor B f)).map
        (Algebra.leftMulMatrix (Algebra.TensorProduct.basis T b))) =
      (comp ι ι' κ κ S (M.map (Algebra.leftMulMatrix (Algebra.TensorProduct.basis S b)))).map f :=
  Matrix.ext fun x y ↦
    congrFun₂ (TauCeti.Algebra.leftMulMatrix_rTensor b f (M x.1 y.1)) x.2 y.2

end TensorProduct

end Module.Basis
