/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.Projector

/-!
# Bimodules as matrix representations

Let `V` be a right `S`-module with finitely many vectors `vᵢ` and right-linear functionals
`fᵢ : V → S` such that `x = ∑ vᵢ fᵢ(x)` for all `x`. Such a dual basis exists exactly when `V` is
finitely generated and projective. The vectors need not be linearly independent. A right-linear map
`φ : V → W` to another such module has a matrix `(gⱼ(φ(vᵢ)))ⱼᵢ`, and composition of maps becomes
multiplication of matrices. The matrix of the identity is the idempotent
`TauCeti.BimoduleRightDual.projector`, in general not the identity matrix.

If `V` is an `(A, S)`-bimodule, the matrices of the left multiplications by elements of `A` give a
homomorphism of nonunital algebras from `A` to matrices over `S`. For an `(A, S)`-bimodule `V` and
an `(S, T)`-bimodule `W`, the tensors `vᵢ ⊗ wⱼ` and the functionals `x ⊗ y ↦ gⱼ(fᵢ(x) y)` are a dual
basis of `V ⊗_S W`, in which `A` acts by the block matrices obtained by applying the homomorphism of
`W` to the entries of that of `V`.

## Main definitions

* `TauCeti.BimoduleRightDual.coordMatrix`: the matrix of a right-linear map.
* `TauCeti.BimoduleRightDual.matrixHom`: the homomorphism to matrices given by a bimodule.
* `TauCeti.BimoduleRightDual.tensorFunctional`: the functional `x ⊗ y ↦ g (f x • y)`.

## Main results

* `TauCeti.BimoduleRightDual.coordMatrix_mul_coordMatrix`: composition is matrix multiplication.
* `TauCeti.BimoduleRightDual.sum_op_tensorFunctional_smul_tmul`: the dual basis of a balanced tensor
  product.
* `TauCeti.BimoduleRightDual.matrixHom_tensor`: the homomorphism of a tensor product of bimodules.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, §§2B, 18.
-/

public section

open MulOpposite

namespace TauCeti.BimoduleRightDual

section CoordMatrix

variable {S V W X ι κ l : Type*} [Semiring S] [AddCommMonoid V] [Module Sᵐᵒᵖ V]
  [AddCommMonoid W] [Module Sᵐᵒᵖ W] [AddCommMonoid X] [Module Sᵐᵒᵖ X]

/-- The matrix `(gⱼ(φ(vᵢ)))ⱼᵢ` of a right-linear map `φ`, for vectors `vᵢ` of its source and
functionals `gⱼ` on its target. -/
def coordMatrix (v : ι → V) (g : κ → BimoduleRightDual S W) (φ : V →ₗ[Sᵐᵒᵖ] W) : Matrix κ ι S :=
  .of fun j i ↦ g j (φ (v i))

@[simp]
theorem coordMatrix_apply (v : ι → V) (g : κ → BimoduleRightDual S W) (φ : V →ₗ[Sᵐᵒᵖ] W) (j : κ)
    (i : ι) : coordMatrix v g φ j i = g j (φ (v i)) :=
  (rfl)

/-- The matrix of the identity is the projector of the vectors and functionals. -/
@[simp]
theorem coordMatrix_id (v : ι → V) (f : ι → BimoduleRightDual S V) :
    coordMatrix v f .id = projector v f := by
  ext; simp

/-- **Matrices of right-linear maps multiply as the maps compose**, if the vectors and functionals
used for the module in the middle are a dual basis of it. -/
theorem coordMatrix_mul_coordMatrix [Fintype κ] (v : ι → V) (w : κ → W)
    (g : κ → BimoduleRightDual S W) (hw : ∀ y, ∑ j, op (g j y) • w j = y)
    (p : l → BimoduleRightDual S X) (ψ : W →ₗ[Sᵐᵒᵖ] X) (φ : V →ₗ[Sᵐᵒᵖ] W) :
    coordMatrix w p ψ * coordMatrix v g φ = coordMatrix v p (ψ ∘ₗ φ) := by
  ext a i
  simpa [Matrix.mul_apply] using congrArg (p a ∘ₗ ψ) (hw (φ (v i)))

end CoordMatrix

section MatrixHom

variable (R : Type*) {A S V ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring S]
  [Algebra R S] [AddCommMonoid V] [Module R V] [Module A V] [Module Sᵐᵒᵖ V] [SMulCommClass A Sᵐᵒᵖ V]
  [IsScalarTower R A V] [IsScalarTower R Sᵐᵒᵖ V] [Fintype ι]

variable (A) in
/-- **The homomorphism to matrices given by a bimodule.** For an `(A, S)`-bimodule `V` with a dual
basis `(vᵢ, fᵢ)` as a right module, it sends `a` to the matrix `(fᵢ(a vⱼ))ᵢⱼ` of the left
multiplication by `a`. It need not be unital: see `TauCeti.BimoduleRightDual.matrixHom_one`. -/
def matrixHom (v : ι → V) (f : ι → BimoduleRightDual S V) (h : ∀ x, ∑ i, op (f i x) • v i = x) :
    A →ₙₐ[R] Matrix ι ι S where
  toFun a := coordMatrix v f (DistribSMul.toLinearMap Sᵐᵒᵖ V a)
  map_smul' r a := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_smul]
  map_mul' a b := by
    rw [coordMatrix_mul_coordMatrix v v f h f]
    ext
    simp [mul_smul]

theorem matrixHom_apply (v : ι → V) (f : ι → BimoduleRightDual S V)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) (a : A) :
    matrixHom R A v f h a = coordMatrix v f (DistribSMul.toLinearMap Sᵐᵒᵖ V a) :=
  (rfl)

@[simp]
theorem matrixHom_apply_apply (v : ι → V) (f : ι → BimoduleRightDual S V)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) (a : A) (i j : ι) :
    matrixHom R A v f h a i j = f i (a • v j) :=
  (rfl)

/-- The homomorphism given by a bimodule sends `1` to the projector of the dual basis. -/
theorem matrixHom_one (v : ι → V) (f : ι → BimoduleRightDual S V)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) : matrixHom R A v f h 1 = projector v f := by
  ext; simp

end MatrixHom

section Tensor

variable (R : Type*) {A S T V W ι κ : Type*} [CommRing R] [Semiring A] [Algebra R A] [Semiring S]
  [Algebra R S] [Ring T] [Algebra R T] [AddCommGroup V] [Module R V] [Module A V] [Module Sᵐᵒᵖ V]
  [SMulCommClass A Sᵐᵒᵖ V] [IsScalarTower R A V] [IsScalarTower R Sᵐᵒᵖ V] [AddCommGroup W]
  [Module R W] [Module S W] [Module Tᵐᵒᵖ W] [SMulCommClass S Tᵐᵒᵖ W] [IsScalarTower R S W]
  [IsScalarTower R Tᵐᵒᵖ W]

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

private def tensorPairing (f : BimoduleRightDual S V) (g : BimoduleRightDual T W) :
    V →ₗ[R] W →ₗ[R] T :=
  .mk₂ R (fun x y ↦ g (f x • y)) (by simp [add_smul]) (by simp) (by simp)
    (by simp [smul_comm _ (_ : R)])

omit [SMulCommClass S Tᵐᵒᵖ W] in
private theorem tensorPairing_apply (f : BimoduleRightDual S V) (g : BimoduleRightDual T W) (x : V)
    (y : W) : tensorPairing R f g x y = g (f x • y) :=
  (rfl)

omit [SMulCommClass S Tᵐᵒᵖ W] in
private theorem tensorPairing_op_smul (f : BimoduleRightDual S V) (g : BimoduleRightDual T W)
    (s : S) (x : V) (y : W) : tensorPairing R f g (op s • x) y = tensorPairing R f g x (s • y) := by
  simp [tensorPairing_apply, mul_smul]

/-- The functional `x ⊗ y ↦ g (f x • y)` on the tensor product of an `S`-module `V` and an
`(S, T)`-bimodule `W`, for a functional `f` on `V` and a functional `g` on `W`. -/
def tensorFunctional (f : BimoduleRightDual S V) (g : BimoduleRightDual T W) :
    BimoduleRightDual T (BalancedTensorProduct R S V W) where
  __ := (BalancedTensorProduct.lift _ (tensorPairing_op_smul R f g)).toAddHom
  map_smul' t z := BalancedTensorProduct.lift_smul_right Tᵐᵒᵖ _ _
    (fun t x y ↦ by simp [tensorPairing_apply, smul_comm _ t]) t z

@[simp]
theorem tensorFunctional_tmul (f : BimoduleRightDual S V) (g : BimoduleRightDual T W) (x : V)
    (y : W) : tensorFunctional R f g (BalancedTensorProduct.tmul R S x y) = g (f x • y) :=
  BalancedTensorProduct.lift_tmul ..

variable [Fintype ι] [Fintype κ]

/-- **The dual basis of a balanced tensor product**, formed by the tensors `vᵢ ⊗ wⱼ` and the
functionals `x ⊗ y ↦ gⱼ (fᵢ x • y)`. -/
theorem sum_op_tensorFunctional_smul_tmul (v : ι → V) (f : ι → BimoduleRightDual S V)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) (w : κ → W) (g : κ → BimoduleRightDual T W)
    (h' : ∀ y, ∑ j, op (g j y) • w j = y) (z : BalancedTensorProduct R S V W) :
    ∑ p : ι × κ, op (tensorFunctional R (f p.1) (g p.2) z) •
      BalancedTensorProduct.tmul R S (v p.1) (w p.2) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    simp only [tensorFunctional_tmul, BalancedTensorProduct.smul_tmul_right,
      Fintype.sum_prod_type, ← BalancedTensorProduct.tmul_sum, h', ← BalancedTensorProduct.balance,
      ← BalancedTensorProduct.sum_tmul, h]
  | ha x y hx hy =>
    simp only [map_add, op_add, add_smul, Finset.sum_add_distrib, hx, hy]

/-- **The homomorphism to matrices of a balanced tensor product** of bimodules is that of the first
factor, with the homomorphism of the second factor applied to the entries. -/
theorem matrixHom_tensor (v : ι → V) (f : ι → BimoduleRightDual S V)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) (w : κ → W) (g : κ → BimoduleRightDual T W)
    (h' : ∀ y, ∑ j, op (g j y) • w j = y) :
    matrixHom R A (fun p : ι × κ ↦ BalancedTensorProduct.tmul R S (v p.1) (w p.2))
        (fun p ↦ tensorFunctional R (f p.1) (g p.2))
        (sum_op_tensorFunctional_smul_tmul R v f h w g h') =
      (Matrix.compAlgEquiv ι κ T R).toNonUnitalAlgHom.comp
        ((matrixHom R S w g h').mapMatrix.comp (matrixHom R A v f h)) := by
  ext a p q
  simp

end Tensor

end TauCeti.BimoduleRightDual
