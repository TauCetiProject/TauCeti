/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of cofree comodules

There is a canonical comodule morphism from scalar extension of the cofree
comodule on `M` to the cofree comodule on the scalar extension of `M`. The
comparison distributes scalar extension across the two tensor factors. It preserves
the counit projection and cofree lifts; these
are the comparisons needed to base change cotensor equalizers.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

namespace TauCeti.Comodule

universe u v w x y

variable {R : Type u} [CommSemiring R] (A : Type v) [CommSemiring A] [Algebra R A]
variable {C : Type w} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type x} [AddCommMonoid M] [Module R M]

attribute [local instance] cofree

/-- Distribution of scalar extension is a morphism from the base change of a
cofree comodule to the cofree comodule on the base-changed module. -/
noncomputable def cofreeBaseChangeHom :
    letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
    Hom A (A ⊗[R] C) (A ⊗[R] (M ⊗[R] C)) ((A ⊗[R] M) ⊗[A] (A ⊗[R] C)) := by
  letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
  refine ⟨(distribBaseChange R A M C).toLinearMap, ?_⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro a t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  | tmul m c =>
    simp only [LinearMap.comp_apply, baseChange_coact, baseChangeCoact_tmul,
      cofree_coact, LinearEquiv.coe_toLinearMap, distribBaseChange_tmul,
      LinearMap.lTensor_tmul]
    rw [TensorProduct.comul_tmul, CommSemiring.comul_apply,
      tensorTensorTensorComm_tmul_eq_distribBaseChange, one_mul]
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul c d => simp

/-- The cofree comparison has the canonical tensor-distribution linear map. -/
@[simp]
theorem cofreeBaseChangeHom_toLinearMap :
    letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
    (cofreeBaseChangeHom (M := M) A).toLinearMap =
      (distribBaseChange R A M C).toLinearMap := (rfl)

/-- The cofree comparison is tensor distribution on every tensor. -/
@[simp]
theorem cofreeBaseChangeHom_apply (t : A ⊗[R] (M ⊗[R] C)) :
    letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
    cofreeBaseChangeHom A t = distribBaseChange R A M C t := by
  let := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
  rw [← Hom.coe_toLinearMap, cofreeBaseChangeHom_toLinearMap,
    LinearEquiv.coe_toLinearMap]

/-- The cofree comparison preserves counit projection. -/
theorem cofreeCounit_cofreeBaseChangeHom (t : A ⊗[R] (M ⊗[R] C)) :
    letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
    cofreeCounit A (A ⊗[R] C) (A ⊗[R] M) (cofreeBaseChangeHom A t) =
      (cofreeCounit R C M).baseChange A t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul m c => simp [Algebra.smul_def, TensorProduct.tmul_smul]

variable {N : Type y} [AddCommMonoid N] [Module R N]

/-- The cofree comparison is natural in the coefficient module. -/
theorem cofreeBaseChangeHom_cofreeMap (g : M →ₗ[R] N) (t : A ⊗[R] (M ⊗[R] C)) :
    letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
    letI := baseChange (R := R) (H := C) (M := N ⊗[R] C) A
    cofreeBaseChangeHom A (Hom.baseChange A (Hom.cofreeMap (C := C) g) t) =
      Hom.cofreeMap (C := A ⊗[R] C) (g.baseChange A) (cofreeBaseChangeHom A t) := by
  simp only [cofreeBaseChangeHom_apply, ← Hom.coe_toLinearMap,
    Hom.baseChange_toLinearMap, Hom.cofreeMap_toLinearMap]
  apply (distribBaseChange R A N C).symm.injective
  have h := LinearMap.congr_fun
    (distribBaseChange_symm_comp_map_baseChange (A := A) g (LinearMap.id : C →ₗ[R] C))
    (distribBaseChange R A M C t)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_id, LinearMap.rTensor_def] using h.symm

variable [Comodule R C N]

/-- Base change of a cofree lift is the cofree lift of the base-changed linear map. -/
theorem cofreeBaseChangeHom_comp_baseChange_cofreeLift (g : N →ₗ[R] M) :
    letI := baseChange (R := R) (H := C) (M := N) A
    letI := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
    (cofreeBaseChangeHom A).comp (Hom.baseChange A (Hom.cofreeLift (C := C) g)) =
      Hom.cofreeLift (C := A ⊗[R] C) (g.baseChange A) := by
  let := baseChange (R := R) (H := C) (M := N) A
  let := baseChange (R := R) (H := C) (M := M ⊗[R] C) A
  apply (Hom.cofreeEquiv (R := A) (C := A ⊗[R] C)).injective
  simp only [Hom.cofreeEquiv_apply, Hom.comp_toLinearMap]
  rw [Hom.cofreeCounit_comp_cofreeLift]
  apply TensorProduct.AlgebraTensorModule.ext
  intro a n
  have h : (cofreeCounit R C M ∘ₗ (Hom.cofreeLift (C := C) g).toLinearMap).baseChange A =
      g.baseChange A := congrArg (fun k : N →ₗ[R] M ↦ k.baseChange A)
        (Hom.cofreeCounit_comp_cofreeLift g)
  simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply, Hom.coe_toLinearMap,
    cofreeCounit_cofreeBaseChangeHom, Hom.baseChange_toLinearMap] using
    LinearMap.congr_fun h (a ⊗ₜ[R] n)

end TauCeti.Comodule
