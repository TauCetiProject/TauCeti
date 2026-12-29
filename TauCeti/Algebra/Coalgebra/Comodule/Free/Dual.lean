/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.Algebra.Coalgebra.Coop
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.LinearAlgebra.Contraction

/-!
# The free comodule of rank one over a co-opposite coalgebra

Let `E` be a coalgebra over `R` which is finite and projective as a module. The module underlying
the free comodule of rank one over the co-opposite coalgebra `Coop E` is the dual of `E`. This file
computes its coaction: a functional `φ` on `E` goes to the linear map `e ↦ ∑ φ(e₍₁₎) e₍₂₎`, whose
values are the matrix coefficients of the regular comodule `E`.

## Main declarations

* `TauCeti.Comodule.freeCoopEquiv`: the identification of the underlying module with the dual.
* `TauCeti.Comodule.dualTensorHom_rTensor_freeCoopEquiv_coact_apply`: the coaction under this
  identification.
* `TauCeti.Comodule.dualTensorHom_map_freeCoopEquiv_coact_apply`: the same after a linear map on the
  coefficients.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, comodules and modules over the dual algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

variable (R E) in
/-- The module underlying the free comodule of rank one over the co-opposite coalgebra of `E` is the
dual of `E`: the tensor `φ ⊗ r` corresponds to the functional `e ↦ r φ(e)`. -/
noncomputable def freeCoopEquiv :
    WithConv (Module.Dual R (Coop E)) ⊗[R] R ≃ₗ[R] Module.Dual R E :=
  TensorProduct.rid R _ ≪≫ₗ WithConv.linearEquiv R _ ≪≫ₗ (Coop.linearEquiv R E).symm.dualMap

/-- The functional on `E` which corresponds to `φ ⊗ r` is `e ↦ r φ(e)`. -/
@[simp]
theorem freeCoopEquiv_tmul_apply (φ : WithConv (Module.Dual R (Coop E))) (r : R) (e : E) :
    freeCoopEquiv R E (φ ⊗ₜ r) e = r * φ.ofConv (Coop.mk e) := by
  simp [freeCoopEquiv]

/-- The functional `φ` on `E` corresponds to the tensor `φ ⊗ 1`. -/
@[simp]
theorem freeCoopEquiv_symm_apply (φ : Module.Dual R E) :
    (freeCoopEquiv R E).symm φ =
      WithConv.toConv (φ ∘ₗ (Coop.linearEquiv R E).toLinearMap) ⊗ₜ 1 :=
  (LinearEquiv.symm_apply_eq _).mpr <| LinearMap.ext fun e ↦ by simp

variable [Coalgebra R E]

/-- Multiplication by `ψ` in the convolution algebra of `Coop E` sends the functional `φ` on `E` to
`e ↦ ∑ φ(e₍₁₎) ψ(e₍₂₎)`, the value of `ψ` on the matrix coefficient of `φ` and `e` in the regular
comodule. -/
theorem freeCoopEquiv_toConv_smul_apply (ψ : Module.Dual R (Coop E))
    (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) (e : E) :
    freeCoopEquiv R E (WithConv.toConv ψ • x) e =
      ψ (Coop.mk (matrixCoefficient (R := R) (C := E) (freeCoopEquiv R E x) e)) := by
  obtain ⟨φ, rfl⟩ := (freeCoopEquiv R E).symm.surjective x
  let l := (Coop.linearEquiv R E).toLinearMap
  calc
    _ = (WithConv.toConv ψ * WithConv.toConv (φ ∘ₗ l)).ofConv (Coop.mk e) := by
      rw [freeCoopEquiv_symm_apply, TensorProduct.smul_tmul', freeCoopEquiv_tmul_apply, one_mul,
        smul_eq_mul]
    -- The convolution product contracts the second factor of the comultiplication of `Coop E`,
    -- which is the first factor of the comultiplication of `E`.
    _ = ψ (LinearMap.tensorComponent (φ ∘ₗ l) (Coalgebra.comul (R := R) (Coop.mk e))) := by
      simp only [LinearMap.convMul_eq_comp_tensorComponent, LinearMap.comp_apply]
    _ = ψ (Coop.mk (LinearMap.tensorComponent φ
          (TensorProduct.comm R E E (Coalgebra.comul (R := R) e)))) := by
      have hl : (φ ∘ₗ l) ∘ₗ (Coop.linearEquiv R E).symm.toLinearMap = φ :=
        LinearEquiv.comp_symm_cancel_right _ φ
      rw [Coop.comul_mk, LinearMap.tensorComponent_map, hl, LinearEquiv.coe_toLinearMap,
        Coop.linearEquiv_symm_apply]
    _ = _ := by
      rw [← instSelf_coact, tensorComponent_comm_coact, LinearEquiv.apply_symm_apply]

variable [Module.Finite R E] [Module.Projective R E]

attribute [local instance] Comodule.free

/-- Under `Comodule.freeCoopEquiv`, the coaction of the free comodule of rank one over `Coop E`
sends a functional `φ` on `E` to the linear map `e ↦ ∑ φ(e₍₁₎) e₍₂₎`. -/
theorem dualTensorHom_rTensor_freeCoopEquiv_coact_apply
    (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) (e : E) :
    dualTensorHom R E (Coop E) ((freeCoopEquiv R E).toLinearMap.rTensor _
      (coact (R := R) (C := Coop E) (M := WithConv (Module.Dual R (Coop E)) ⊗[R] R) x)) e =
      Coop.mk (matrixCoefficient (R := R) (C := E) (freeCoopEquiv R E x) e) := by
  apply Module.eval_apply_injective R
  ext ψ
  rw [Module.Dual.eval_apply, Module.Dual.eval_apply,
    ← LinearMap.tensorComponent_apply_eq_dualTensorHom, LinearMap.tensorComponent_rTensor,
    tensorComponent_free_coact]
  exact freeCoopEquiv_toConv_smul_apply ψ x e

/-- Pushing the coefficient leg of the coaction of
`Comodule.dualTensorHom_rTensor_freeCoopEquiv_coact_apply` along a linear map `f` gives the
linear map `e ↦ f (∑ φ(e₍₁₎) e₍₂₎)`. -/
theorem dualTensorHom_map_freeCoopEquiv_coact_apply {N : Type*} [AddCommMonoid N] [Module R N]
    (f : Coop E →ₗ[R] N) (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) (e : E) :
    dualTensorHom R E N (TensorProduct.map (freeCoopEquiv R E).toLinearMap f
      (coact (R := R) (C := Coop E) (M := WithConv (Module.Dual R (Coop E)) ⊗[R] R) x)) e =
      f (Coop.mk (matrixCoefficient (R := R) (C := E) (freeCoopEquiv R E x) e)) := by
  rw [← dualTensorHom_rTensor_freeCoopEquiv_coact_apply, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun (dualTensorHom_comp_lTensor f) _) e

end TauCeti.Comodule
