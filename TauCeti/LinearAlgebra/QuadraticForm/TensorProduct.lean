/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct.Isometries
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Tensor products and quadratic forms

This file shows that tensor products preserve isometric equivalences and equivalence of quadratic
forms, including Mathlib's heterobasic tensor products whose left factor is a form over an
`R`-algebra `A`. It complements Mathlib's tensor product of quadratic-form isometries.
It also characterizes the pullback of a quadratic map to a scalar extension by its values
on pure tensors with first factor one.

## Main definitions

* `QuadraticMap.IsometryEquiv.tmul`: the tensor product of two isometric equivalences.
* `QuadraticMap.Equivalent.tmul`: tensor products preserve equivalence of quadratic forms.
* `QuadraticForm.smul_tmul`: scaling the left form scales the tensor product.
* `QuadraticMap.rankOneTensorIsometry`: tensoring with `a • sq` scales the other form by `a`.
* `QuadraticForm.IsometryEquiv.tmulProd`: tensor product distributes over orthogonal product.
* `QuadraticForm.basisRepr_tmul_tensorProduct`: in the tensor product of orthogonal bases, the
  tensor product of two quadratic forms is the diagonal form of the products of their values.
* `QuadraticForm.tmul_weightedSumSquares_equivalent`: the tensor product of two weighted sums of
  squares is the weighted sum of squares with the product weights.
-/

public section

namespace TauCeti

open scoped TensorProduct
open QuadraticMap

/-- Pullback along the base-change equivalence is determined by the values on `1 ⊗ₜ x`. -/
theorem _root_.IsBaseChange.eq_comp_quadraticMap_iff
    {R A M U D : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid U] [Module R U] [Module A U]
    [IsScalarTower R A U] [AddCancelCommMonoid D] [Module A D]
    {f : M →ₗ[R] U} (hf : IsBaseChange A f) (q : QuadraticMap A U D)
    (q' : QuadraticMap A (A ⊗[R] M) D) :
    q' = q.comp hf.equiv.toLinearMap ↔ ∀ x : M, q' (1 ⊗ₜ[R] x) = q (f x) := by
  have apply_tmul (x : M) : (q.comp hf.equiv.toLinearMap) (1 ⊗ₜ[R] x) = q (f x) := by simp
  simp only [← apply_tmul]
  exact ⟨fun h x ↦ DFunLike.congr_fun h _,
    QuadraticMap.ext_of_span_range_eq_top _ (TensorProduct.isBaseChange R M A).span_range_eq_top⟩

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Scaling the left form scales the tensor product of two quadratic forms. -/
@[simp]
theorem _root_.QuadraticForm.smul_tmul
    {A M₁ M₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁]
    [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂]
    (a : A) (Q₁ : QuadraticForm A M₁) (Q₂ : QuadraticForm R M₂) :
    QuadraticForm.tmul (a • Q₁) Q₂ = a • QuadraticForm.tmul Q₁ Q₂ := by
  rw [← map_smul, TensorProduct.smul_tmul']

/-- Tensoring a form with the quadratic line `a • sq` is isometric to scaling by `a`.
The isometry is the left unit equivalence of the tensor product. -/
def _root_.QuadraticMap.rankOneTensorIsometry
    {V : Type*} [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (a : R) :
    (QuadraticForm.tmul (a • (QuadraticMap.sq : QuadraticForm R R)) Q).IsometryEquiv (a • Q) where
  toLinearEquiv := TensorProduct.lid R V
  map_app' x := by simp

/-- The rank-one tensor isometry sends a pure tensor to scalar multiplication. -/
@[simp]
theorem _root_.QuadraticMap.rankOneTensorIsometry_tmul
    {V : Type*} [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (a r : R) (v : V) :
    rankOneTensorIsometry Q a (r ⊗ₜ[R] v) = r • v :=
  TensorProduct.lid_tmul v r

/-- The inverse rank-one tensor isometry sends a vector to its unit pure tensor. -/
@[simp]
theorem _root_.QuadraticMap.rankOneTensorIsometry_symm_apply
    {V : Type*} [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) (a : R) (v : V) :
    (rankOneTensorIsometry Q a).symm v = (1 : R) ⊗ₜ[R] v :=
  TensorProduct.lid_symm_apply v

/-- Tensor product of isometric equivalences of quadratic forms. As for `QuadraticForm.tmul`, the
left factors may be forms over an `R`-algebra `A`. -/
def _root_.QuadraticMap.IsometryEquiv.tmul
    {A M₁ M₂ N₁ N₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {Q₁ : QuadraticForm A M₁} {Q₂ : QuadraticForm A M₂}
    {S₁ : QuadraticForm R N₁} {S₂ : QuadraticForm R N₂}
    (e : Q₁.IsometryEquiv Q₂) (f : S₁.IsometryEquiv S₂) :
    (Q₁.tmul S₁).IsometryEquiv (Q₂.tmul S₂) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv
  map_app' x := by
    let : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    have h : (Q₂.tmul S₂).comp
        (TensorProduct.AlgebraTensorModule.congr e.toLinearEquiv f.toLinearEquiv).toLinearMap =
          Q₁.tmul S₁ := by
      refine (associated_rightInverse A).injective ?_
      ext m n m' n'
      simp [QuadraticForm.associated_tmul, associated_apply, ← map_add, IsometryEquiv.map_app]
    exact congr($h x)

/-- The tensor product of two isometric equivalences acts componentwise on pure tensors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.tmul_tmul
    {A M₁ M₂ N₁ N₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {Q₁ : QuadraticForm A M₁} {Q₂ : QuadraticForm A M₂}
    {S₁ : QuadraticForm R N₁} {S₂ : QuadraticForm R N₂}
    (e : Q₁.IsometryEquiv Q₂) (f : S₁.IsometryEquiv S₂) (x : M₁) (y : N₁) :
    e.tmul f (x ⊗ₜ[R] y) = e x ⊗ₜ[R] f y :=
  TensorProduct.AlgebraTensorModule.congr_tmul e.toLinearEquiv f.toLinearEquiv x y

/-- Tensor product preserves equivalence of quadratic forms. -/
theorem _root_.QuadraticMap.Equivalent.tmul
    {A M₁ M₂ N₁ N₂ : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {Q₁ : QuadraticForm A M₁} {Q₂ : QuadraticForm A M₂}
    {S₁ : QuadraticForm R N₁} {S₂ : QuadraticForm R N₂}
    (hQ : Q₁.Equivalent Q₂) (hS : S₁.Equivalent S₂) :
    (Q₁.tmul S₁).Equivalent (Q₂.tmul S₂) :=
  Nonempty.map2 QuadraticMap.IsometryEquiv.tmul hQ hS

/-- Tensor product distributes over the orthogonal product of quadratic forms. -/
def _root_.QuadraticForm.IsometryEquiv.tmulProd
    {A M N P : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (Q : QuadraticForm A M) (S : QuadraticForm R N) (T : QuadraticForm R P) :
    (Q.tmul (S.prod T)).IsometryEquiv ((Q.tmul S).prod (Q.tmul T)) where
  toLinearEquiv := TensorProduct.prodRight R A M N P
  map_app' x := by
    let : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    have h : ((Q.tmul S).prod (Q.tmul T)).comp
        (TensorProduct.prodRight R A M N P).toLinearMap = Q.tmul (S.prod T) := by
      refine (associated_rightInverse A).injective ?_
      ext <;> simp [QuadraticMap.associated_prod, QuadraticForm.associated_tmul]
    exact congr($h x)

/-- The distributivity isometry acts on a pure tensor by projecting its product-valued
factor. -/
@[simp]
theorem _root_.QuadraticForm.IsometryEquiv.tmulProd_tmul
    {A M N P : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (Q : QuadraticForm A M) (S : QuadraticForm R N) (T : QuadraticForm R P)
    (m : M) (np : N × P) :
    QuadraticForm.IsometryEquiv.tmulProd Q S T (m ⊗ₜ[R] np) =
      (m ⊗ₜ[R] np.1, m ⊗ₜ[R] np.2) :=
  TensorProduct.prodRight_tmul R A M N P m np

/-- The inverse distributivity isometry combines a pair of pure tensors with the same first
factor into a pure tensor with product-valued second factor. -/
@[simp]
theorem _root_.QuadraticForm.IsometryEquiv.tmulProd_symm_tmul
    {A M N P : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (Q : QuadraticForm A M) (S : QuadraticForm R N) (T : QuadraticForm R P)
    (m : M) (n : N) (p : P) :
    (QuadraticForm.IsometryEquiv.tmulProd Q S T).symm (m ⊗ₜ[R] n, m ⊗ₜ[R] p) =
      m ⊗ₜ[R] (n, p) :=
  TensorProduct.prodRight_symm_tmul R A M N P m n p

section Basis

variable {M₁ M₂ ι κ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The tensor product of two quadratic forms on a vector of a tensor product basis. -/
theorem _root_.QuadraticForm.tmul_tensorProduct_apply (Q₁ : QuadraticForm R M₁)
    (Q₂ : QuadraticForm R M₂) (v : Module.Basis ι R M₁) (w : Module.Basis κ R M₂) (p : ι × κ) :
    Q₁.tmul Q₂ (v.tensorProduct w p) = Q₁ (v p.1) * Q₂ (w p.2) := by
  rw [Module.Basis.tensorProduct_apply', QuadraticForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The tensor product of orthogonal bases is orthogonal for the tensor product of the quadratic
forms. -/
theorem _root_.QuadraticForm.isOrthoᵢ_associated_tmul_tensorProduct {Q₁ : QuadraticForm R M₁}
    {Q₂ : QuadraticForm R M₂} {v : Module.Basis ι R M₁} {w : Module.Basis κ R M₂}
    (hv : (associated Q₁).IsOrthoᵢ v) (hw : (associated Q₂).IsOrthoᵢ w) :
    (associated (Q₁.tmul Q₂)).IsOrthoᵢ (v.tensorProduct w) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  rw [Function.onFun, QuadraticForm.associated_tmul, Module.Basis.tensorProduct_apply',
    Module.Basis.tensorProduct_apply', LinearMap.BilinForm.tensorDistrib_tmul]
  by_cases hij : i = j
  · rw [hw fun hkl ↦ hne (Prod.ext hij hkl), zero_smul]
  · rw [hv hij, smul_zero]

/-- In the tensor product of orthogonal bases, the tensor product of two quadratic forms is the
diagonal form whose coefficients are the products of the values of the factors on the bases. -/
theorem _root_.QuadraticForm.basisRepr_tmul_tensorProduct [Fintype ι] [Fintype κ]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂} {v : Module.Basis ι R M₁}
    {w : Module.Basis κ R M₂} (hv : (associated Q₁).IsOrthoᵢ v)
    (hw : (associated Q₂).IsOrthoᵢ w) :
    (Q₁.tmul Q₂).basisRepr (v.tensorProduct w) =
      weightedSumSquares R fun p : ι × κ ↦ Q₁ (v p.1) * Q₂ (w p.2) := by
  rw [basisRepr_eq_of_iIsOrtho _ _ (QuadraticForm.isOrthoᵢ_associated_tmul_tensorProduct hv hw)]
  simp only [QuadraticForm.tmul_tensorProduct_apply]

/-- The tensor product of two weighted sums of squares is the weighted sum of squares on the
product index type, whose weights are the products of the weights of the factors. -/
theorem _root_.QuadraticForm.tmul_weightedSumSquares_equivalent [Fintype ι] [Fintype κ]
    (u : ι → R) (w : κ → R) :
    (QuadraticForm.tmul (weightedSumSquares R u) (weightedSumSquares R w)).Equivalent
      (weightedSumSquares R fun p : ι × κ ↦ u p.1 * w p.2) := by
  classical
  have h := QuadraticForm.basisRepr_tmul_tensorProduct
    (v := Pi.basisFun R ι) (w := Pi.basisFun R κ)
    (isOrthoᵢ_associated_weightedSumSquares u) (isOrthoᵢ_associated_weightedSumSquares w)
  simp only [Pi.basisFun_apply, weightedSumSquares_apply_single, smul_eq_mul, mul_one] at h
  exact ⟨h ▸ (QuadraticForm.tmul (weightedSumSquares R u)
    (weightedSumSquares R w)).isometryEquivBasisRepr _⟩

end Basis

end TauCeti
