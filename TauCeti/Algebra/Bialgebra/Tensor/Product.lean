/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Bialgebra maps and base change for tensor products

This file packages the canonical inclusions into and projections out of a tensor product of
bialgebras as bialgebra morphisms, and records their action on pure tensors. The projections are
obtained by applying the counit to the other tensor factor. They retract the inclusions, which are
therefore injective. The exchange of the factors interchanges the two projections, and both
projections are natural in the two factors.

For a tensor `θ : B ⊗[k] A`, multiplicativity of `θ` in one variable for the comultiplication
passes to the image of `θ` under tensor products of morphisms (`comul_left_map`,
`comul_right_map`, and `comul_right_map_reverse` for the legs in the reversed order), and the
exchange of the factors turns one side into the other (`comul_left_comm_iff`).

Tensor products of bialgebra maps compose factorwise. They commute with the inclusions, and compose
to the identity exactly when both factors do, which is the input for transporting isomorphisms along
tensor products. A bialgebra map on a scalar extension of a tensor product is determined by its
restrictions to the scalar extensions of the two factors (`baseChange_bialgHom_ext`).
For a commutative bialgebra multiplication retracts each of the two inclusions, and the same
identities identify the restrictions of the product of two maps.

Scalar extension also commutes with tensor products of bialgebras. The resulting bialgebra
equivalence upgrades `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` and records its
action on pure tensors in both directions.

The underlying algebra equivalence upgrades Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`. The bialgebra comparison supplies the
product/base-change identification for coordinate rings of direct products of affine group schemes.

The tensor-product bialgebra structure and its unit isomorphisms are from Mathlib's
`Mathlib.RingTheory.Bialgebra.TensorProduct`.
-/

public section

open TensorProduct

namespace TauCeti

namespace Bialgebra.TensorProduct

universe u v w x

variable {R H₁ H₂ : Type*} [CommSemiring R]
variable [Semiring H₁] [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]

/-- The left inclusion `x ↦ x ⊗ₜ 1` of a bialgebra into a tensor product of bialgebras,
packaged as a bialgebra morphism. It is the unit `R →ₐc[R] H₂` tensored on the right with `H₁`,
precomposed with the right-unit isomorphism `H₁ ≃ₐc[R] H₁ ⊗[R] R`. -/
noncomputable def includeLeft : H₁ →ₐc[R] H₁ ⊗[R] H₂ :=
  (_root_.Bialgebra.TensorProduct.map (BialgHom.id R H₁) (_root_.Bialgebra.unitBialgHom R H₂)).comp
    (_root_.Bialgebra.TensorProduct.rid R R H₁).symm.toBialgHom

/-- The right inclusion `y ↦ 1 ⊗ₜ y` of a bialgebra into a tensor product of bialgebras,
packaged as a bialgebra morphism. It is the unit `R →ₐc[R] H₁` tensored on the left with `H₂`,
precomposed with the left-unit isomorphism `H₂ ≃ₐc[R] R ⊗[R] H₂`. -/
noncomputable def includeRight : H₂ →ₐc[R] H₁ ⊗[R] H₂ :=
  (_root_.Bialgebra.TensorProduct.map (_root_.Bialgebra.unitBialgHom R H₁) (BialgHom.id R H₂)).comp
    (_root_.Bialgebra.TensorProduct.lid R H₂).symm.toBialgHom

@[simp]
theorem includeLeft_apply (x : H₁) : includeLeft (H₂ := H₂) x = x ⊗ₜ[R] (1 : H₂) := by
  simp [includeLeft, _root_.Bialgebra.unitBialgHom, Algebra.ofId_apply]

@[simp]
theorem includeRight_apply (y : H₂) : includeRight (H₁ := H₁) y = (1 : H₁) ⊗ₜ[R] y := by
  simp [includeRight, _root_.Bialgebra.unitBialgHom, Algebra.ofId_apply]

@[simp]
theorem includeLeft_toAlgHom :
    (includeLeft : H₁ →ₐc[R] H₁ ⊗[R] H₂).toAlgHom = Algebra.TensorProduct.includeLeft := by
  ext x
  simp only [BialgHom.coe_toAlgHom, includeLeft_apply, Algebra.TensorProduct.includeLeft_apply]

@[simp]
theorem includeRight_toAlgHom :
    (includeRight : H₂ →ₐc[R] H₁ ⊗[R] H₂).toAlgHom = Algebra.TensorProduct.includeRight := by
  ext y
  simp only [BialgHom.coe_toAlgHom, includeRight_apply, Algebra.TensorProduct.includeRight_apply]

/-- The left projection `H₁ ⊗[R] H₂ → H₁`, given on pure tensors by
`x ⊗ₜ y ↦ ε(y) • x`, as a bialgebra morphism. -/
noncomputable def projectLeft : H₁ ⊗[R] H₂ →ₐc[R] H₁ :=
  (_root_.Bialgebra.TensorProduct.rid R R H₁).toBialgHom.comp <|
    _root_.Bialgebra.TensorProduct.map (BialgHom.id R H₁)
      (_root_.Bialgebra.counitBialgHom R H₂)

/-- The right projection `H₁ ⊗[R] H₂ → H₂`, given on pure tensors by
`x ⊗ₜ y ↦ ε(x) • y`, as a bialgebra morphism. -/
noncomputable def projectRight : H₁ ⊗[R] H₂ →ₐc[R] H₂ :=
  (_root_.Bialgebra.TensorProduct.lid R H₂).toBialgHom.comp <|
    _root_.Bialgebra.TensorProduct.map (_root_.Bialgebra.counitBialgHom R H₁)
      (BialgHom.id R H₂)

@[simp]
theorem projectLeft_tmul (x : H₁) (y : H₂) :
    projectLeft (R := R) (H₁ := H₁) (H₂ := H₂) (x ⊗ₜ[R] y) =
      Coalgebra.counit (R := R) (A := H₂) y • x := by
  simp [projectLeft]

@[simp]
theorem projectRight_tmul (x : H₁) (y : H₂) :
    projectRight (R := R) (H₁ := H₁) (H₂ := H₂) (x ⊗ₜ[R] y) =
      Coalgebra.counit (R := R) (A := H₁) x • y := by
  simp [projectRight]

/-- The left projection is a retraction of the left inclusion. -/
@[simp]
theorem projectLeft_comp_includeLeft :
    (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).comp includeLeft = BialgHom.id R H₁ := by
  ext x
  simp

/-- The right projection is a retraction of the right inclusion. -/
@[simp]
theorem projectRight_comp_includeRight :
    (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).comp includeRight = BialgHom.id R H₂ := by
  ext y
  simp

/-- The left projection is trivial on the right factor: it is the counit followed by the unit. -/
@[simp]
theorem projectLeft_comp_includeRight :
    (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).comp includeRight =
      (_root_.Bialgebra.unitBialgHom R H₁).comp (_root_.Bialgebra.counitBialgHom R H₂) := by
  ext
  simp [_root_.Bialgebra.unitBialgHom, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The right projection is trivial on the left factor: it is the counit followed by the unit. -/
@[simp]
theorem projectRight_comp_includeLeft :
    (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).comp includeLeft =
      (_root_.Bialgebra.unitBialgHom R H₂).comp (_root_.Bialgebra.counitBialgHom R H₁) := by
  ext
  simp [_root_.Bialgebra.unitBialgHom, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The left inclusion is injective, since the left projection retracts it. -/
theorem includeLeft_injective :
    Function.Injective (includeLeft (R := R) (H₁ := H₁) (H₂ := H₂)) :=
  Function.LeftInverse.injective (g := projectLeft)
    (DFunLike.congr_fun projectLeft_comp_includeLeft)

/-- The right inclusion is injective, since the right projection retracts it. -/
theorem includeRight_injective :
    Function.Injective (includeRight (R := R) (H₁ := H₁) (H₂ := H₂)) :=
  Function.LeftInverse.injective (g := projectRight)
    (DFunLike.congr_fun projectRight_comp_includeRight)

/-- The left projection is `rid ∘ (id ⊗ ε)` as a linear map. -/
theorem projectLeft_toLinearMap :
    (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toLinearMap =
      (_root_.TensorProduct.rid R H₁).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := H₂)).lTensor H₁ :=
  _root_.TensorProduct.ext' fun x y => by simp

/-- The right projection is `lid ∘ (ε ⊗ id)` as a linear map. -/
theorem projectRight_toLinearMap :
    (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toLinearMap =
      (_root_.TensorProduct.lid R H₂).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := H₁)).rTensor H₂ :=
  _root_.TensorProduct.ext' fun x y => by simp

/-- The left projection is a left inverse of the comultiplication: `(id ⊗ ε) (Δ a) = a`. -/
@[simp]
theorem projectLeft_comul {A : Type*} [Semiring A] [_root_.Bialgebra R A] (a : A) :
    projectLeft (R := R) (H₁ := A) (H₂ := A) (Coalgebra.comul a) = a := by
  simpa using LinearMap.congr_fun projectLeft_toLinearMap (Coalgebra.comul (R := R) a)

/-- The right projection is a left inverse of the comultiplication: `(ε ⊗ id) (Δ a) = a`. -/
@[simp]
theorem projectRight_comul {A : Type*} [Semiring A] [_root_.Bialgebra R A] (a : A) :
    projectRight (R := R) (H₁ := A) (H₂ := A) (Coalgebra.comul a) = a := by
  simpa using LinearMap.congr_fun projectRight_toLinearMap (Coalgebra.comul (R := R) a)

section Comp

variable {S A B C D E F : Type*} [CommSemiring S] [Algebra R S]
  [Semiring A] [Semiring B] [Semiring C] [Semiring D] [Semiring E] [Semiring F]
  [_root_.Bialgebra S A] [Algebra R A] [IsScalarTower R S A] [_root_.Bialgebra R B]
  [_root_.Bialgebra S C] [Algebra R C] [IsScalarTower R S C] [_root_.Bialgebra R D]
  [_root_.Bialgebra S E] [Algebra R E] [IsScalarTower R S E] [_root_.Bialgebra R F]

/-- Tensor products of bialgebra maps compose factorwise. -/
theorem map_comp (f₂ : C →ₐc[S] E) (f₁ : A →ₐc[S] C) (g₂ : D →ₐc[R] F) (g₁ : B →ₐc[R] D) :
    _root_.Bialgebra.TensorProduct.map (f₂.comp f₁) (g₂.comp g₁) =
      (_root_.Bialgebra.TensorProduct.map f₂ g₂).comp
        (_root_.Bialgebra.TensorProduct.map f₁ g₁) := by
  apply BialgHom.coe_toAlgHom_injective
  simp only [BialgHom.comp_toAlgHom, _root_.Bialgebra.TensorProduct.map_toAlgHom,
    Algebra.TensorProduct.map_comp]

/-- Tensoring with the identity on the left respects composition. For `A = S` this is
functoriality of scalar extension. -/
theorem map_id_comp (g₂ : D →ₐc[R] F) (g₁ : B →ₐc[R] D) :
    _root_.Bialgebra.TensorProduct.map (BialgHom.id S A) (g₂.comp g₁) =
      (_root_.Bialgebra.TensorProduct.map (BialgHom.id S A) g₂).comp
        (_root_.Bialgebra.TensorProduct.map (BialgHom.id S A) g₁) := by
  rw [← map_comp, BialgHom.id_comp]

variable (R S A B) in
/-- The tensor product of two identity maps is the identity. -/
@[simp]
theorem map_id :
    _root_.Bialgebra.TensorProduct.map (BialgHom.id S A) (BialgHom.id R B) =
      BialgHom.id S (A ⊗[R] B) := by
  apply BialgHom.coe_toAlgHom_injective
  simp only [_root_.Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom,
    Algebra.TensorProduct.map_id]

end Comp

/-- Tensor products of bialgebra maps commute with the left inclusions. -/
@[simp]
theorem map_comp_includeLeft {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C] [_root_.Bialgebra R D]
    (φ : A →ₐc[R] B) (ψ : C →ₐc[R] D) :
    (_root_.Bialgebra.TensorProduct.map φ ψ).comp includeLeft = includeLeft.comp φ := by
  apply BialgHom.coe_toAlgHom_injective
  simp only [BialgHom.comp_toAlgHom, _root_.Bialgebra.TensorProduct.map_toAlgHom,
    includeLeft_toAlgHom, Algebra.TensorProduct.map_comp_includeLeft]

/-- Tensor products of bialgebra maps commute with the right inclusions. -/
@[simp]
theorem map_comp_includeRight {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C] [_root_.Bialgebra R D]
    (φ : A →ₐc[R] B) (ψ : C →ₐc[R] D) :
    (_root_.Bialgebra.TensorProduct.map φ ψ).comp includeRight = includeRight.comp ψ := by
  apply BialgHom.coe_toAlgHom_injective
  simp only [BialgHom.comp_toAlgHom, _root_.Bialgebra.TensorProduct.map_toAlgHom,
    includeRight_toAlgHom, Algebra.TensorProduct.map_comp_includeRight]

/-- Two bialgebra maps on the scalar extension of `H₁ ⊗[R] H₂` are equal if their restrictions to
the scalar extensions of both factors are. -/
theorem baseChange_bialgHom_ext {S A : Type*} [CommSemiring S] [Algebra R S] [Semiring A]
    [_root_.Bialgebra S A] {f g : S ⊗[R] (H₁ ⊗[R] H₂) →ₐc[S] A}
    (hl : f.comp (_root_.Bialgebra.TensorProduct.map (.id S S) includeLeft) =
      g.comp (_root_.Bialgebra.TensorProduct.map (.id S S) includeLeft))
    (hr : f.comp (_root_.Bialgebra.TensorProduct.map (.id S S) includeRight) =
      g.comp (_root_.Bialgebra.TensorProduct.map (.id S S) includeRight)) : f = g := by
  let := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq' rfl
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring
    (Algebra.TensorProduct.ext (AlgHom.ext fun x ↦ ?_) (AlgHom.ext fun x ↦ ?_)))
  · simpa using DFunLike.congr_fun hl (1 ⊗ₜ x)
  · simpa using DFunLike.congr_fun hr (1 ⊗ₜ x)

/-- After the exchange of the tensor factors, the left projection is the right projection. -/
@[simp]
theorem projectLeft_comp_comm :
    (projectLeft (R := R) (H₁ := H₂) (H₂ := H₁)).toAlgHom.comp
        (Algebra.TensorProduct.comm R H₁ H₂).toAlgHom =
      (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom :=
  Algebra.TensorProduct.ext' fun x y ↦ by simp

/-- After the exchange of the tensor factors, the right projection is the left projection. -/
@[simp]
theorem projectRight_comp_comm :
    (projectRight (R := R) (H₁ := H₂) (H₂ := H₁)).toAlgHom.comp
        (Algebra.TensorProduct.comm R H₁ H₂).toAlgHom =
      (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom :=
  Algebra.TensorProduct.ext' fun x y ↦ by simp

/-- The left projection is natural. The map of the left factor can be any algebra morphism, and
the map of the right factor, to which the counit is applied, is a bialgebra morphism. -/
@[simp]
theorem projectLeft_comp_map {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C] [_root_.Bialgebra R D]
    (φ : A →ₐ[R] B) (ψ : C →ₐc[R] D) :
    (projectLeft (R := R) (H₁ := B) (H₂ := D)).toAlgHom.comp
        (Algebra.TensorProduct.map φ (ψ : C →ₐ[R] D)) =
      φ.comp (projectLeft (R := R) (H₁ := A) (H₂ := C)).toAlgHom :=
  Algebra.TensorProduct.ext' fun x y ↦ by simp

/-- The right projection is natural. The map of the right factor can be any algebra morphism, and
the map of the left factor, to which the counit is applied, is a bialgebra morphism. -/
@[simp]
theorem projectRight_comp_map {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C] [_root_.Bialgebra R D]
    (φ : A →ₐc[R] B) (ψ : C →ₐ[R] D) :
    (projectRight (R := R) (H₁ := B) (H₂ := D)).toAlgHom.comp
        (Algebra.TensorProduct.map (φ : A →ₐ[R] B) ψ) =
      ψ.comp (projectRight (R := R) (H₁ := A) (H₂ := C)).toAlgHom :=
  Algebra.TensorProduct.ext' fun x y ↦ by simp

/-- The left projection of a tensor with exchanged factors is its right projection. -/
@[simp]
theorem _root_.Bialgebra.TensorProduct.projectLeft_comm_apply (x : H₁ ⊗[R] H₂) :
    projectLeft (R := R) (Algebra.TensorProduct.comm R H₁ H₂ x) = projectRight (R := R) x :=
  AlgHom.congr_fun projectLeft_comp_comm x

/-- The right projection of a tensor with exchanged factors is its left projection. -/
@[simp]
theorem _root_.Bialgebra.TensorProduct.projectRight_comm_apply (x : H₁ ⊗[R] H₂) :
    projectRight (R := R) (Algebra.TensorProduct.comm R H₁ H₂ x) = projectLeft (R := R) x :=
  AlgHom.congr_fun projectRight_comp_comm x

/-- The left projection is natural, on elements. -/
@[simp]
theorem _root_.Bialgebra.TensorProduct.projectLeft_map_apply {A B C D : Type*}
    [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C] [_root_.Bialgebra R D]
    (φ : A →ₐ[R] B) (ψ : C →ₐc[R] D) (x : A ⊗[R] C) :
    projectLeft (R := R) (Algebra.TensorProduct.map φ (ψ : C →ₐ[R] D) x) =
      φ (projectLeft (R := R) x) :=
  AlgHom.congr_fun (projectLeft_comp_map φ ψ) x

/-- The right projection is natural, on elements. -/
@[simp]
theorem _root_.Bialgebra.TensorProduct.projectRight_map_apply {A B C D : Type*}
    [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C] [_root_.Bialgebra R D]
    (φ : A →ₐc[R] B) (ψ : C →ₐ[R] D) (x : A ⊗[R] C) :
    projectRight (R := R) (Algebra.TensorProduct.map (φ : A →ₐ[R] B) ψ x) =
      ψ (projectRight (R := R) x) :=
  AlgHom.congr_fun (projectRight_comp_map φ ψ) x

section MulBialgHom

variable {H : Type*} [CommSemiring H] [_root_.Bialgebra R H]

/-- Multiplication of the tensor factors restricts to the identity on the left factor. -/
@[simp]
theorem mulBialgHom_comp_includeLeft :
    (_root_.Bialgebra.mulBialgHom R H).comp includeLeft = BialgHom.id R H := by
  ext x
  simp [Bialgebra.coe_mulBialgHom]

/-- Multiplication of the tensor factors restricts to the identity on the right factor. -/
@[simp]
theorem mulBialgHom_comp_includeRight :
    (_root_.Bialgebra.mulBialgHom R H).comp includeRight = BialgHom.id R H := by
  ext x
  simp [Bialgebra.coe_mulBialgHom]

variable {A B : Type*} [Semiring A] [Semiring B] [_root_.Bialgebra R A] [_root_.Bialgebra R B]
  (f : A →ₐc[R] H) (g : B →ₐc[R] H)

/-- Multiplication after the tensor product of two bialgebra maps restricts to the first
map on the left factor. -/
theorem mulBialgHom_comp_map_comp_includeLeft :
    ((_root_.Bialgebra.mulBialgHom R H).comp
      (_root_.Bialgebra.TensorProduct.map f g)).comp includeLeft = f := by
  rw [BialgHom.comp_assoc, map_comp_includeLeft, ← BialgHom.comp_assoc]
  simp

/-- Multiplication after the tensor product of two bialgebra maps restricts to the second
map on the right factor. -/
theorem mulBialgHom_comp_map_comp_includeRight :
    ((_root_.Bialgebra.mulBialgHom R H).comp
      (_root_.Bialgebra.TensorProduct.map f g)).comp includeRight = g := by
  rw [BialgHom.comp_assoc, map_comp_includeRight, ← BialgHom.comp_assoc]
  simp

end MulBialgHom

/-- Tensor products of bialgebra maps compose to the identity exactly when both factors do. The
factors are recovered by restricting along the inclusions, which the counit projections retract. -/
theorem map_comp_map_eq_id_iff {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C]
    [Semiring D] [_root_.Bialgebra R A] [_root_.Bialgebra R B] [_root_.Bialgebra R C]
    [_root_.Bialgebra R D] {φ : A →ₐc[R] B} {φ' : B →ₐc[R] A} {ψ : C →ₐc[R] D}
    {ψ' : D →ₐc[R] C} :
    (_root_.Bialgebra.TensorProduct.map φ' ψ').comp (_root_.Bialgebra.TensorProduct.map φ ψ) =
        BialgHom.id R (A ⊗[R] C) ↔
      φ'.comp φ = BialgHom.id R A ∧ ψ'.comp ψ = BialgHom.id R C := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hφ, hψ⟩ ↦ ?_⟩
  · ext x
    simpa using congrArg (projectLeft (H₂ := C)) (DFunLike.congr_fun h (x ⊗ₜ[R] 1))
  · ext y
    simpa using congrArg (projectRight (H₁ := A)) (DFunLike.congr_fun h (1 ⊗ₜ[R] y))
  rw [← map_comp, hφ, hψ]
  apply BialgHom.coe_toAlgHom_injective
  simp only [_root_.Bialgebra.TensorProduct.map_toAlgHom, BialgHom.id_toAlgHom,
    Algebra.TensorProduct.map_id]

section BaseChange

variable (k : Type u) (K : Type w) [CommSemiring k] [CommSemiring K] [Algebra k K]
variable (H : Type v) (L : Type x) [Semiring H] [Semiring L]
variable [_root_.Bialgebra k H] [_root_.Bialgebra k L]

private theorem baseChangeTensorAlgEquiv_counit_comp :
    (Bialgebra.counitAlgHom K
        ((K ⊗[k] H) ⊗[K] (K ⊗[k] L))).comp
      (Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L).toAlgHom =
    Bialgebra.counitAlgHom K (K ⊗[k] (H ⊗[k] L)) := by
  ext h <;> simp [Algebra.smul_def]

private theorem baseChangeTensorAlgEquiv_map_comp_comul :
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L).toAlgHom
        (Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L).toAlgHom).comp
      (Bialgebra.comulAlgHom K (K ⊗[k] (H ⊗[k] L))) =
    (Bialgebra.comulAlgHom K ((K ⊗[k] H) ⊗[K] (K ⊗[k] L))).comp
      (Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext h l
  simp [← (Coalgebra.Repr.arbitrary k h).eq, ← (Coalgebra.Repr.arbitrary k l).eq,
    TensorProduct.tmul_sum, TensorProduct.sum_tmul]

/-- **Base change commutes with tensor products of bialgebras.**

The underlying algebra equivalence distributes scalar extension across a tensor product. This
bundling records that it also preserves the counit and comultiplication. For commutative Hopf
algebras, it is contravariantly the canonical identification `(G × H)_K ≅ G_K × H_K` of affine
groups. -/
noncomputable def baseChangeTensorBialgEquiv :
    K ⊗[k] (H ⊗[k] L) ≃ₐc[K]
      ((K ⊗[k] H) ⊗[K] (K ⊗[k] L)) :=
  BialgEquiv.ofAlgEquiv (Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L)
    (R := K) (A := K ⊗[k] (H ⊗[k] L))
    (B := (K ⊗[k] H) ⊗[K] (K ⊗[k] L))
    (baseChangeTensorAlgEquiv_counit_comp k K H L)
    (baseChangeTensorAlgEquiv_map_comp_comul k K H L)

/-- The algebra equivalence underlying the product/base-change bialgebra equivalence. -/
@[simp]
theorem baseChangeTensorBialgEquiv_toAlgEquiv :
    (baseChangeTensorBialgEquiv k K H L).toAlgEquiv =
      Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L :=
  (rfl)

/-- On a pure tensor, the product/base-change equivalence puts the scalar in the first
base-changed factor. -/
@[simp]
theorem baseChangeTensorBialgEquiv_tmul (s : K) (h : H) (l : L) :
    baseChangeTensorBialgEquiv k K H L (s ⊗ₜ[k] (h ⊗ₜ[k] l)) =
      (s ⊗ₜ[k] h) ⊗ₜ[K] (1 ⊗ₜ[k] l) := by
  rw [← BialgEquiv.coe_toAlgEquiv, baseChangeTensorBialgEquiv_toAlgEquiv]
  exact Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul k K H L s h l

/-- The inverse product/base-change equivalence multiplies the two scalar coefficients. -/
@[simp]
theorem baseChangeTensorBialgEquiv_symm_tmul
    (s t : K) (h : H) (l : L) :
    (baseChangeTensorBialgEquiv k K H L).symm
        ((s ⊗ₜ[k] h) ⊗ₜ[K] (t ⊗ₜ[k] l)) =
      (s * t) ⊗ₜ[k] (h ⊗ₜ[k] l) := by
  apply EquivLike.injective (baseChangeTensorBialgEquiv k K H L)
  rw [BialgEquiv.apply_symm_apply]
  simpa only [← BialgEquiv.coe_toAlgEquiv, baseChangeTensorBialgEquiv_toAlgEquiv] using
    (Algebra.TensorProduct.baseChangeTensorAlgEquiv k K H L).symm_apply_eq.mp
      (Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul k K H L s t h l)

end BaseChange

section Legs

variable {k A B A' B' : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Semiring A']
  [Semiring B']

/-- Exchanging the factors turns the condition on the comultiplication of `A` into the condition on
the left factor. -/
theorem comul_left_comm_iff [Bialgebra k A] [Algebra k B] {θ : B ⊗[k] A} :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k B)
          (Algebra.TensorProduct.comm k B A θ) =
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
            (AlgHom.id k B)
            (Algebra.TensorProduct.comm k B A θ) *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
              (AlgHom.id k B)
            (Algebra.TensorProduct.comm k B A θ) ↔
      Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
        Algebra.TensorProduct.map (AlgHom.id k B)
            (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) θ *
          Algebra.TensorProduct.map (AlgHom.id k B)
              (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) θ := by
  rw [← Algebra.TensorProduct.comm_comp_map_apply, ← Algebra.TensorProduct.comm_comp_map_apply,
    ← Algebra.TensorProduct.comm_comp_map_apply, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

/-- Multiplicativity in the left variable passes to the image under a bialgebra morphism of the left
factor and an algebra morphism of the right factor. -/
theorem comul_left_map [Algebra k A] [Algebra k A'] [Bialgebra k B] [Bialgebra k B']
    {θ : B ⊗[k] A}
    (h : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B) (AlgHom.id k A) θ =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B)
          (AlgHom.id k A) θ *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B)
            (AlgHom.id k A) θ)
    (f : B →ₐc[k] B') (g : A →ₐ[k] A') :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k B') (AlgHom.id k A')
        (Algebra.TensorProduct.map (f : B →ₐ[k] B') g θ) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : B' →ₐ[k] B' ⊗[k] B')
          (AlgHom.id k A')
          (Algebra.TensorProduct.map (f : B →ₐ[k] B') g θ) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : B' →ₐ[k] B' ⊗[k] B')
            (AlgHom.id k A')
          (Algebra.TensorProduct.map (f : B →ₐ[k] B') g θ) := by
  -- `f ⊗ f` commutes with the comultiplication and with both inclusions of the factors.
  have hΔ := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_left
    g (BialgHom.map_comp_comulAlgHom f)) θ
  have hl := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_left
    g (Algebra.TensorProduct.map_comp_includeLeft (f : B →ₐ[k] B') (f : B →ₐ[k] B'))) θ
  have hr := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_left
    g (Algebra.TensorProduct.map_comp_includeRight (f : B →ₐ[k] B') (f : B →ₐ[k] B'))) θ
  simp only [AlgHom.comp_apply] at hΔ hl hr
  rw [hΔ, h, map_mul, hl, hr]

/-- Multiplicativity in the right variable passes to the image under an algebra morphism of the left
factor and a bialgebra morphism of the right factor. -/
theorem comul_right_map [Bialgebra k A] [Bialgebra k A'] [Algebra k B] [Algebra k B']
    {θ : B ⊗[k] A}
    (h : Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
      Algebra.TensorProduct.map (AlgHom.id k B)
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) θ *
        Algebra.TensorProduct.map (AlgHom.id k B)
            (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) θ)
    (f : B →ₐ[k] B') (g : A →ₐc[k] A') :
    Algebra.TensorProduct.map (AlgHom.id k B') (Bialgebra.comulAlgHom k A')
        (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) =
      Algebra.TensorProduct.map (AlgHom.id k B')
          (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) *
        Algebra.TensorProduct.map (AlgHom.id k B')
            (Algebra.TensorProduct.includeRight : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) := by
  -- Exchange the factors in `comul_left_map`.
  have hθ := comul_left_map (comul_left_comm_iff.mpr h) g f
  rw [← Algebra.TensorProduct.comm_comp_map_apply f (g : A →ₐ[k] A') θ] at hθ
  exact comul_left_comm_iff.mp hθ

/-- The identity `(id ⊗ Δ) θ = θ₁₃ θ₁₂`, for `θ` in `B ⊗[k] A`, passes to the image of `θ` under an
algebra morphism of the left factor and a bialgebra morphism of the right factor. This is the order
of the legs in the axioms of an R-matrix; the version with the other order is
`TauCeti.Bialgebra.TensorProduct.comul_right_map`. It generalizes a lemma formerly private to
`TauCeti.Algebra.Bialgebra.RMatrix`, on the image of an R-matrix under a morphism of bialgebras. -/
theorem comul_right_map_reverse [Bialgebra k A] [Bialgebra k A'] [Algebra k B] [Algebra k B']
    {θ : B ⊗[k] A}
    (h : Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
      Algebra.TensorProduct.map (AlgHom.id k B)
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) θ *
        Algebra.TensorProduct.map (AlgHom.id k B)
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) θ)
    (f : B →ₐ[k] B') (g : A →ₐc[k] A') :
    Algebra.TensorProduct.map (AlgHom.id k B') (Bialgebra.comulAlgHom k A')
        (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) =
      Algebra.TensorProduct.map (AlgHom.id k B')
          (Algebra.TensorProduct.includeRight : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) *
        Algebra.TensorProduct.map (AlgHom.id k B')
          (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) := by
  -- `g ⊗ g` commutes with the comultiplication and with both inclusions of the factors.
  have hΔ := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_right
    f (BialgHom.map_comp_comulAlgHom g)) θ
  have hl := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_right
    f (Algebra.TensorProduct.map_comp_includeLeft (g : A →ₐ[k] A') (g : A →ₐ[k] A'))) θ
  have hr := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_right
    f (Algebra.TensorProduct.map_comp_includeRight (g : A →ₐ[k] A') (g : A →ₐ[k] A'))) θ
  simp only [AlgHom.comp_apply] at hΔ hl hr
  rw [hΔ, h, map_mul, hl, hr]

end Legs

end Bialgebra.TensorProduct

end TauCeti
