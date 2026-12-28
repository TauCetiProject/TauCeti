/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Contractions of tensor products of comodules

The diagonal coaction on a tensor product of comodules multiplies the coefficients of the two
factors (`TauCeti.Comodule.tensorCombine`). This file records how contracting the product
coefficient against a linear functional (`LinearMap.tensorComponent`) splits when the functional
splits on products, as a counit does, `ε (a * b) = ε a * ε b`, or a tangent vector at the
identity does, `d (a * b) = d a * ε b + ε a * d b`.

It also records the contractions of a finite projective comodule `M` over a Hopf algebra `H` with
its dual `Mᵛ`. The evaluation `Mᵛ ⊗ M → R` is a morphism to the trivial comodule. If `H` is
commutative, then `(N ⊗ M) ⊗ Mᵛ → N` is a morphism for every comodule `N`.

## Main definitions

* `TauCeti.Comodule.Hom.contractLeft`: the evaluation `Mᵛ ⊗ M → R`, as a morphism of comodules.
* `TauCeti.Comodule.Hom.lTensorContractRight`: the contraction `(N ⊗ M) ⊗ Mᵛ → N`, as a morphism
  of comodules over a commutative Hopf algebra.

## Main results

* `TauCeti.Comodule.tensorComponent_tensorCombine`: contracting against a functional which splits
  on products as `θ (a * b) = φ a * ψ b + φ' a * ψ' b` splits the contraction accordingly.
-/

public section

open TensorProduct

namespace TauCeti.Comodule

section Functional

variable {R C V W : Type*} [CommSemiring R]
variable [NonUnitalNonAssocSemiring C] [Module R C] [SMulCommClass R C C] [IsScalarTower R C C]
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Contracting the combined coefficient of two coacted tensors against a functional which splits
on products as `θ (a * b) = φ a * ψ b + φ' a * ψ' b` splits the contraction accordingly. -/
theorem tensorComponent_tensorCombine {θ φ ψ φ' ψ' : C →ₗ[R] R}
    (hθ : ∀ a b, θ (a * b) = φ a * ψ b + φ' a * ψ' b) (x : V ⊗[R] C) (y : W ⊗[R] C) :
    LinearMap.tensorComponent θ (tensorCombine (R := R) (C := C) (M := V) (N := W) (x ⊗ₜ y)) =
      LinearMap.tensorComponent φ x ⊗ₜ LinearMap.tensorComponent ψ y +
        LinearMap.tensorComponent φ' x ⊗ₜ LinearMap.tensorComponent ψ' y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [TensorProduct.add_tmul, map_add, hx, hx']
    abel
  | tmul v a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [TensorProduct.tmul_add, map_add, hy, hy']
      abel
    | tmul w b =>
      simp only [tensorCombine_tmul_tmul, LinearMap.tensorComponent_tmul, hθ, add_smul,
        TensorProduct.smul_tmul_smul]

end Functional

namespace Hom

attribute [local instance] dual tensor

section ContractLeft

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

omit [Comodule R H M] [Module.Finite R M] [Module.Projective R M] in
private theorem lid_map_contractLeft_tensorCombine
    (x : Module.Dual R M ⊗[R] H) (y : M ⊗[R] H) :
    TensorProduct.lid R H (TensorProduct.map (_root_.contractLeft R M) LinearMap.id
        (tensorCombine (R := R) (C := H) (x ⊗ₜ[R] y))) =
      LinearMap.mul' R H (TensorProduct.map (dualTensorHom R M H x) LinearMap.id y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    simpa only [TensorProduct.add_tmul, map_add, TensorProduct.map_add_left,
      LinearMap.add_apply] using congrArg₂ (· + ·) hx hz
  | tmul φ a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hy hz
    | tmul m b => simp

variable (R H M) in
/-- **Evaluation is a morphism of comodules.** For a finite projective comodule `M` over a Hopf
algebra, `φ ⊗ m ↦ φ m` is a morphism from `Mᵛ ⊗ M` to the trivial comodule `R`. -/
def contractLeft :
    letI : Comodule R H R := trivial
    Hom R H (Module.Dual R M ⊗[R] M) R :=
  letI : Comodule R H R := trivial
  { toLinearMap := _root_.contractLeft R M
    map_coact := by
      refine TensorProduct.ext' fun φ m ↦ (TensorProduct.lid R H).injective ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_coact, tensorCoact_tmul, dual_coact,
        lid_map_contractLeft_tensorCombine, dualTensorHom_dualCoact, contractLeft_apply,
        trivial_coact_apply, TensorProduct.lid_tmul]
      have h : TensorProduct.map ((HopfAlgebra.antipode R).comp (matrixCoefficientBilinear φ))
          LinearMap.id (coact (R := R) (C := H) m) =
            (HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (matrixCoefficient φ m)) := by
        rw [comul_matrixCoefficient, LinearMap.rTensor_def, TensorProduct.map_map,
          LinearMap.id_comp, matrixCoefficientBilinear_apply]
      rw [h, HopfAlgebra.mul_antipode_rTensor_comul_apply, counit_matrixCoefficient,
        Algebra.algebraMap_eq_smul_one] }

/-- The linear map underlying the evaluation morphism is the contraction of `Mᵛ ⊗ M`. -/
@[simp]
theorem contractLeft_toLinearMap :
    letI : Comodule R H R := trivial
    (contractLeft R H M).toLinearMap = _root_.contractLeft R M :=
  (rfl)

/-- The evaluation morphism sends `φ ⊗ m` to `φ m`. -/
@[simp]
theorem contractLeft_tmul (φ : Module.Dual R M) (m : M) :
    letI : Comodule R H R := trivial
    contractLeft R H M (φ ⊗ₜ[R] m) = φ m :=
  (rfl)

end ContractLeft

section ContractRight

variable {R H M N : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]
variable [AddCommMonoid N] [Module R N] [Comodule R H N]

variable (R H M N) in
/-- **Contraction on the right.** For a finite projective comodule `M` over a commutative Hopf
algebra and a comodule `N`, the map `(n ⊗ m) ⊗ φ ↦ φ m • n` is a morphism of comodules from
`(N ⊗ M) ⊗ Mᵛ` to `N`. -/
def lTensorContractRight : Hom R H ((N ⊗[R] M) ⊗[R] Module.Dual R M) N where
  toLinearMap := (TensorProduct.rid R N).toLinearMap ∘ₗ
    (_root_.contractRight R M).lTensor N ∘ₗ
      (TensorProduct.assoc R N M (Module.Dual R M)).toLinearMap
  map_coact := by
    let : Comodule R H R := trivial
    -- Contraction on the right is evaluation after the swap, which preserves the coactions.
    have h (m : M) (φ : Module.Dual R M) :
        TensorProduct.map (_root_.contractRight R M) LinearMap.id
          (tensorCombine (R := R) (C := H) (coact m ⊗ₜ[R] coact φ)) = φ m ⊗ₜ[R] (1 : H) := by
      have hc : _root_.contractRight R M = _root_.contractLeft R M ∘ₗ
          (TensorProduct.comm R M (Module.Dual R M)).toLinearMap :=
        TensorProduct.ext' fun _ _ ↦ by simp
      rw [hc, ← LinearMap.id_comp (LinearMap.id : H →ₗ[R] H), TensorProduct.map_comp,
        LinearMap.comp_apply, tensorCombine_comm]
      simpa only [tensor_coact, tensorCoact_tmul, contractLeft_tmul, contractLeft_toLinearMap,
        trivial_coact_apply] using (contractLeft R H M).map_coact_apply (φ ⊗ₜ[R] m)
    refine TensorProduct.ext_threefold fun n m φ ↦ ?_
    rw [← LinearMap.rTensor_def, LinearMap.rTensor_comp, LinearMap.rTensor_comp]
    simp only [LinearMap.comp_apply, tensor_coact, tensorCoact_tmul, LinearMap.rTensor_def]
    rw [tensorCombine_assoc]
    have hn := LinearMap.congr_fun (tensorCombine_natural (C := H) (LinearMap.id : N →ₗ[R] N)
      (_root_.contractRight R M)) (coact (R := R) (C := H) n ⊗ₜ[R] tensorCombine
        (coact (R := R) (C := H) m ⊗ₜ[R] coact (R := R) (C := H) φ))
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_id,
      LinearMap.id_apply, h] at hn
    rw [LinearMap.lTensor_def, hn, tensorCombine_rid]
    simp

/-- The linear map underlying the contraction contracts `M ⊗ Mᵛ` after reassociation. -/
@[simp]
theorem lTensorContractRight_toLinearMap :
    (lTensorContractRight R H M N).toLinearMap = (TensorProduct.rid R N).toLinearMap ∘ₗ
      (_root_.contractRight R M).lTensor N ∘ₗ
        (TensorProduct.assoc R N M (Module.Dual R M)).toLinearMap :=
  (rfl)

/-- The contraction sends `(n ⊗ m) ⊗ φ` to `φ m • n`. -/
@[simp]
theorem lTensorContractRight_tmul (n : N) (m : M) (φ : Module.Dual R M) :
    lTensorContractRight R H M N (n ⊗ₜ[R] m ⊗ₜ[R] φ) = φ m • n := by
  rw [← coe_toLinearMap, lTensorContractRight_toLinearMap]
  simp

end ContractRight

end Hom

end TauCeti.Comodule
