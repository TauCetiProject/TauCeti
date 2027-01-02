/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.MapValue
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Base change of endomorphisms of a scalar extension

Let `M` be a module over a commutative semiring `R`, and let `f : A →ₐ[R] B` be a morphism from an
`R`-algebra `A` to a commutative `R`-algebra `B`. The transport `LinearMap.mapValue` of linear maps
between scalar extensions along `f` (`TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.MapValue`)
restricts to endomorphisms `A ⊗[R] M → A ⊗[R] M`. This file records that on endomorphisms it is
multiplicative, so a ring homomorphism and a homomorphism of general linear groups. It also
records that the transport preserves scalar endomorphisms and polynomial evaluation, and the tensor
comparison `(A ⊗ M) ⊗[A] (A ⊗ N) ≃ A ⊗ (M ⊗ N)` needed for monoidal arguments. The
scalar-endomorphism, polynomial-evaluation, and tensor-comparison results additionally require `A`
to be commutative.

## Main declarations

* `TauCeti.rTensor_lcoeff_one_X_smul`: extracting the coefficient of `X` inverts multiplying
  the comparison map `A ⊗[R] M → A[X] ⊗[R] M` by `X`.
* `Module.End.mapValue_one`, `Module.End.mapValue_mul`: transport of endomorphisms is
  multiplicative.
* `Module.End.mapValue_algebraMap`: transport preserves scalar endomorphisms.
* `Module.End.mapValue_aeval`: polynomial evaluation commutes with transport;
  `Module.End.mapValue_aeval_base`: the same for polynomials over the base ring `R`.
* `Module.End.conj_cancelBaseChange_baseChange`: for a tower `R → A → B`, the transport along
  `A → B` is the scalar extension from `A` to `B`.
* `Module.End.mapValue_apply_sub_mem_baseChange`: if an endomorphism is the identity on the scalar
  extension of `P` modulo that of `Q`, so is its transport.
* `Module.End.mapValueRingHom`: the transport as a ring homomorphism.
* `Module.End.mapValueGL`: the transport on general linear groups.
* `Module.End.distribBaseChange_comp_mapValue`: transport preserves the tensor
  comparison.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B C M N : Type*} [CommSemiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

open Polynomial in
/-- The coefficient of `X` in `X • t`, for `t` in `A ⊗[R] M` viewed in `A[X] ⊗[R] M`, is `t`. -/
theorem rTensor_lcoeff_one_X_smul (t : A ⊗[R] M) :
    ((lcoeff A 1).restrictScalars R).rTensor M
      ((X : A[X]) • (IsScalarTower.toAlgHom R A A[X]).toLinearMap.rTensor M t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp_all [smul_add]

end TauCeti

namespace Module.End

open TauCeti
open Polynomial
open LinearMap (mapValue mapValue_tmul mapValue_linearMap_comp mapValue_linearMap_id mapValue_zero
  mapValue_add mapsTo_mapValue_baseChange)

variable {R A B C M N : Type*} [CommSemiring R]
variable [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

section Semiring

variable [Semiring A] [Algebra R A]

/-- Base change preserves the identity endomorphism. -/
@[simp]
theorem mapValue_one (f : A →ₐ[R] B) :
    mapValue f (1 : Module.End A (A ⊗[R] M)) = 1 :=
  mapValue_linearMap_id f

/-- Base change is multiplicative: it turns composition into composition. -/
@[simp]
theorem mapValue_mul (f : A →ₐ[R] B) (φ ψ : Module.End A (A ⊗[R] M)) :
    mapValue f (φ * ψ) = mapValue f φ * mapValue f ψ :=
  mapValue_linearMap_comp f φ ψ

/-- Base change of endomorphisms of a scalar extension, as a ring homomorphism. -/
noncomputable def mapValueRingHom (f : A →ₐ[R] B) :
    Module.End A (A ⊗[R] M) →+* Module.End B (B ⊗[R] M) where
  toFun := mapValue f
  map_one' := mapValue_one f
  map_mul' := mapValue_mul f
  map_zero' := mapValue_zero f
  map_add' := mapValue_add f

/-- The bundled base-change homomorphism acts by `mapValue`. -/
@[simp]
theorem mapValueRingHom_apply (f : A →ₐ[R] B) (φ : Module.End A (A ⊗[R] M)) :
    mapValueRingHom f φ = mapValue f φ := by
  simp [mapValueRingHom]

/-- If `φ x - x` lies in the scalar extension of `Q` for every `x` in that of `P`, then the base
change of `φ` along a morphism of value algebras has the same property. -/
theorem mapValue_apply_sub_mem_baseChange {A B : Type*} [Ring A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) {φ : Module.End A (A ⊗[R] M)} {P Q : Submodule R M}
    (h : ∀ x ∈ P.baseChange A, φ x - x ∈ Q.baseChange A) :
    ∀ x ∈ P.baseChange B, mapValue f φ x - x ∈ Q.baseChange B := by
  have e : mapValue f φ = mapValue f (φ - 1) + 1 := by
    simpa only [map_one, mapValueRingHom_apply] using
      eq_add_of_sub_eq (map_sub (mapValueRingHom f) φ 1).symm
  intro x hx
  rw [e, LinearMap.add_apply, one_apply_eq_self, add_sub_cancel_right]
  exact mapsTo_mapValue_baseChange f (φ := φ - 1) (P := P) (Q := Q) (fun y hy ↦ h y hy) hx

/-- Base change of automorphisms of a scalar extension, as a group homomorphism. -/
noncomputable def mapValueGL (f : A →ₐ[R] B) :
    LinearMap.GeneralLinearGroup A (A ⊗[R] M) →*
      LinearMap.GeneralLinearGroup B (B ⊗[R] M) :=
  Units.map (mapValueRingHom f).toMonoidHom

/-- The underlying endomorphism of a base-changed automorphism is the base-changed
endomorphism. -/
@[simp]
theorem mapValueGL_coe (f : A →ₐ[R] B) (φ : LinearMap.GeneralLinearGroup A (A ⊗[R] M)) :
    (mapValueGL f φ : Module.End B (B ⊗[R] M)) =
      mapValue f (φ : Module.End A (A ⊗[R] M)) := by
  simp [mapValueGL]

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- Scalar extension carries scalar endomorphisms to the corresponding scalar endomorphisms. -/
@[simp]
theorem mapValue_algebraMap (f : A →ₐ[R] B) (a : A) :
    mapValue f (algebraMap A (Module.End A (A ⊗[R] M)) a) =
      algebraMap B (Module.End B (B ⊗[R] M)) (f a) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b m
  simp only [mapValue_tmul, Module.algebraMap_end_apply, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm]

/-- Evaluating a polynomial at an endomorphism and then extending scalars is the same as mapping
the polynomial coefficients and evaluating at the extended endomorphism. -/
@[simp]
theorem mapValue_aeval (f : A →ₐ[R] B) (φ : Module.End A (A ⊗[R] M)) (p : A[X]) :
    mapValue f (aeval φ p) = aeval (mapValue f φ) (p.map f.toRingHom) := by
  have hcomp :
      (algebraMap B (Module.End B (B ⊗[R] M))).comp f.toRingHom =
        (mapValueRingHom f).comp
          (algebraMap A (Module.End A (A ⊗[R] M))) := by
    ext a
    simp
  simpa only [mapValueRingHom_apply] using
    Polynomial.map_aeval_eq_aeval_map hcomp p φ

/-- Evaluating a polynomial over the base ring `R` at an endomorphism commutes with extending
scalars. -/
@[simp]
theorem mapValue_aeval_base (f : A →ₐ[R] B) (φ : Module.End A (A ⊗[R] M)) (p : R[X]) :
    mapValue f (aeval φ p) = aeval (mapValue f φ) p := by
  rw [← aeval_map_algebraMap A, mapValue_aeval, Polynomial.map_map, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap, aeval_map_algebraMap]

/-- For a tower `R → A → B`, the scalar extension to `B` of an endomorphism of `A ⊗[R] M` is its
transport along `A → B`, under the isomorphism `B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
theorem conj_cancelBaseChange_baseChange [Algebra A B] [IsScalarTower R A B]
    (φ : Module.End A (A ⊗[R] M)) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).conj (φ.baseChange B) =
      mapValue (IsScalarTower.toAlgHom R A B) φ := by
  refine LinearMap.ext_one_tmul fun m ↦ ?_
  rw [LinearEquiv.conj_apply_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, mapValue_tmul]

/-- Base change preserves the tensor comparison: a tensor-compatibility square over `A`
transports to the corresponding square over `B`. -/
theorem distribBaseChange_comp_mapValue (f : A →ₐ[R] B)
    (φ : Module.End A (A ⊗[R] M)) (ψ : Module.End A (A ⊗[R] N))
    (χ : Module.End A (A ⊗[R] (M ⊗[R] N)))
    (h : (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap ∘ₗ
        TensorProduct.map φ ψ =
      χ ∘ₗ (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap ∘ₗ
        TensorProduct.map (mapValue f φ) (mapValue f ψ) =
      mapValue f χ ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap := by
  rw [← LinearMap.cancel_right
    (TensorProduct.AlgebraTensorModule.distribBaseChange R B M N).surjective]
  apply (LinearMap.liftBaseChangeEquiv B).symm.injective
  refine TensorProduct.ext' fun m n ↦ ?_
  have hmn := LinearMap.congr_fun h
    (((1 : A) ⊗ₜ[R] m) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n))
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul] at hmn
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.map_tmul, mapValue_tmul, one_smul,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul]
  rw [AlgHom.distribBaseChange_symm_rTensor_tmul, hmn]

end CommSemiring

end Module.End
