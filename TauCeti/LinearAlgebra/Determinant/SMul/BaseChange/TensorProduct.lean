/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange

/-!
# The determinant after base change of the scalar action on a tensor product

Let `E` and `k` be commutative algebras over a commutative ring `F`, with `k` free of finite rank
over `F`, and let `E` act on `k ⊗_F E` through the right factor
(`Algebra.TensorProduct.rightAlgebra`) and `k` through the left factor. For a commutative
`F`-algebra `R`, the determinant over `E ⊗_F R` of `a ∈ k ⊗_F R` acting on
`(E ⊗_F R) ⊗_E (k ⊗_F E)` (`TauCeti.smulDetBaseChange`) is the norm of `a` over `R`, written in
`R ⊗_F k` through `Algebra.TensorProduct.comm` and mapped to `E ⊗_F R` by `r ↦ 1 ⊗ r`
(`TauCeti.smulDetBaseChange_tensorProduct`). On `R = F` this is
`TauCeti.smulDet_tensorProduct`, `det_E(a | k ⊗_F E) = Nm_{k/F}(a)`.

## Main results

* `TauCeti.toMatrix_lsmul_tensorProduct`: in the basis `κ_i ⊗ 1` of `k ⊗_F E` over `E`, the
  matrix of `x ∈ k` is the matrix of multiplication by `x` in the basis `κ` of `k`.
* `TauCeti.smulDetBaseChange_tensorProduct`: the determinant after base change is the norm.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [Algebra F E]
  {k : Type*} [CommRing k] [Algebra F k] {R : Type*} [CommRing R] [Algebra F R]

-- `E` acts on `k ⊗_F E` through the right factor, commuting with the action of `k`.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- In the basis `κ_i ⊗ 1` of `k ⊗_F E` over `E`, the matrix of `x ∈ k` acting through the left
factor is the matrix of multiplication by `x` in the basis `κ` of `k`, mapped to `E`. -/
theorem toMatrix_lsmul_tensorProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Module.Basis ι F k) (x : k) :
    LinearMap.toMatrix ((Algebra.TensorProduct.basis E κ).map
        (Algebra.TensorProduct.commRight F E k).toLinearEquiv)
      ((Algebra.TensorProduct.basis E κ).map
        (Algebra.TensorProduct.commRight F E k).toLinearEquiv) (Algebra.lsmul F E (k ⊗[F] E) x) =
      (Algebra.leftMulMatrix κ x).map (algebraMap F E) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr]
  simp [Algebra.leftMulMatrix_eq_repr_mul, TensorProduct.smul_tmul']

/-- **The determinant after base change on `k ⊗_F E` is the norm.** For `k` free of finite rank
over `F` and a commutative `F`-algebra `R`, the determinant over `E ⊗_F R` of `a ∈ k ⊗_F R`
acting on `(E ⊗_F R) ⊗_E (k ⊗_F E)` is `1 ⊗ Nm_{R ⊗_F k / R}(a)`. -/
theorem smulDetBaseChange_tensorProduct [Module.Free F k] [Module.Finite F k]
    (a : k ⊗[F] R) :
    smulDetBaseChange F E k (k ⊗[F] E) R a =
      (1 : E) ⊗ₜ Algebra.norm R (Algebra.TensorProduct.comm F k R a) := by
  classical
  -- Both sides are determinants of matrices indexed by a basis `κ` of `k` over `F`: on the left
  -- in the basis `1 ⊗ (κ_i ⊗ 1)`, on the right in the basis `1 ⊗ κ_i` of `R ⊗_F k` over `R`.
  let κ := Module.Free.chooseBasis F k
  let b := (Algebra.TensorProduct.basis E κ).map
    (Algebra.TensorProduct.commRight F E k).toLinearEquiv
  let bR := Algebra.TensorProduct.basis (E ⊗[F] R) b
  rw [smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R κ),
    ← Algebra.TensorProduct.includeRight_apply, AlgHom.map_det]
  congr 1
  induction a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x r =>
    rw [toMatrix_baseChangeSMulAlgHom_tmul, toMatrix_lsmul_tensorProduct]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHomCompTriple.comp_apply, mul_ite, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Algebra.TensorProduct.comm_tmul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.TensorProduct.includeRight_apply]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_comm,
      Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    simp

end TauCeti
