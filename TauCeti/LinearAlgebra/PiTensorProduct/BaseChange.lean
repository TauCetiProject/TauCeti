/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.PiTensorProduct.Option

/-!
# Base change of indexed tensor products

Let `A` be a commutative algebra over a commutative semiring `R` and let `M i` be a finite family
of `R`-modules. Extension of scalars commutes with the tensor product of the family:

`A ⊗[R] ⨂[R] i, M i ≃ ⨂[A] i, A ⊗[R] M i`,     `a ⊗ₜ ⨂ₜ mᵢ ↦ a • ⨂ₜ (1 ⊗ₜ mᵢ)`.

This is the indexed analogue of the distributivity `AlgebraTensorModule.distribBaseChange` of base
change over a binary tensor product, and it is constructed from it by induction on the index type,
splitting off one factor at a time. For a family of commutative algebras it is an algebra
equivalence, `PiTensorProduct.baseChangeAlgEquiv`.

## Main definitions

* `PiTensorProduct.baseChangeEquiv`: the `A`-linear equivalence
  `A ⊗[R] ⨂[R] i, M i ≃ ⨂[A] i, A ⊗[R] M i`.

## Main results

* `PiTensorProduct.baseChangeEquiv_tmul_tprod`,
  `PiTensorProduct.baseChangeEquiv_symm_tprod_tmul`: the formula on pure tensors in both directions.
* `PiTensorProduct.baseChangeEquiv_baseChange_map`: naturality for factorwise linear maps.
-/

public section

open TensorProduct

namespace PiTensorProduct

universe u v w x

variable {R : Type u} [CommSemiring R] (A : Type w) [CommSemiring A] [Algebra R A]

private theorem exists_baseChangeEquiv (ι : Type x) [Finite ι] :
    ∀ (M : ι → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)],
      ∃ e : A ⊗[R] (⨂[R] i, M i) ≃ₗ[A] ⨂[A] i, A ⊗[R] M i,
        ∀ m : ∀ i, M i, e (1 ⊗ₜ tprod R m) = tprod A fun i ↦ 1 ⊗ₜ m i := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro M _ _
    obtain ⟨f, hf⟩ := ih fun i ↦ M (e i)
    refine ⟨((reindex R M e.symm).baseChange R A _ _).trans
      (f.trans (reindex A (fun i ↦ A ⊗[R] M i) e.symm).symm), fun m ↦ ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, reindex_tprod,
      Equiv.symm_symm, hf]
    exact reindex_symm_symm_tprod e fun i ↦ (1 : A) ⊗ₜ[R] m i
  | h_empty =>
    intro M _ _
    refine ⟨((isEmptyEquiv PEmpty).baseChange R A _ _).trans
      ((AlgebraTensorModule.rid R A A).trans (isEmptyEquiv PEmpty).symm), fun m ↦ ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, isEmptyEquiv_apply_tprod,
      AlgebraTensorModule.rid_tmul, one_smul]
    rw [LinearEquiv.symm_apply_eq, isEmptyEquiv_apply_tprod]
  | @h_option α _ ih =>
    intro M _ _
    obtain ⟨f, hf⟩ := ih fun i ↦ M (some i)
    refine ⟨((optionEquiv M).baseChange R A _ _).trans
      ((AlgebraTensorModule.distribBaseChange R A _ _).trans
        ((TensorProduct.congr f (LinearEquiv.refl A _)).trans
          (optionEquiv (R := A) fun o ↦ A ⊗[R] M o).symm)), fun m ↦ ?_⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, optionEquiv_tprod,
      AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, hf,
      LinearEquiv.refl_apply, optionEquiv_symm_tmul]
    -- Reassembling `1 ⊗ₜ m none` and `fun i ↦ 1 ⊗ₜ m (some i)` by `Option.rec` gives `1 ⊗ₜ m o`.
    exact congrArg _ (funext fun o ↦ by cases o <;> rfl)

variable {ι : Type x} [Finite ι] (M : ι → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

variable (R) in
/-- **Base change of an indexed tensor product**: for a finite family of `R`-modules `M i` and an
`R`-algebra `A`, the `A`-linear equivalence `A ⊗[R] ⨂[R] i, M i ≃ ⨂[A] i, A ⊗[R] M i` sending
`a ⊗ₜ ⨂ₜ mᵢ` to `a • ⨂ₜ (1 ⊗ₜ mᵢ)`. -/
noncomputable def baseChangeEquiv : A ⊗[R] (⨂[R] i, M i) ≃ₗ[A] ⨂[A] i, A ⊗[R] M i :=
  (exists_baseChangeEquiv A ι M).choose

variable {M}

/-- The value of the base change equivalence on pure tensors. -/
@[simp]
theorem baseChangeEquiv_tmul_tprod (a : A) (m : ∀ i, M i) :
    baseChangeEquiv R A M (a ⊗ₜ tprod R m) = a • tprod A fun i ↦ 1 ⊗ₜ m i := by
  rw [← (exists_baseChangeEquiv A ι M).choose_spec m, ← map_smul, smul_tmul', smul_eq_mul, mul_one,
    baseChangeEquiv]

/-- The value of the inverse base change equivalence on pure tensors. -/
@[simp]
theorem baseChangeEquiv_symm_tprod_tmul [Fintype ι] (a : ι → A) (m : ∀ i, M i) :
    (baseChangeEquiv R A M).symm (tprod A fun i ↦ a i ⊗ₜ m i) = (∏ i, a i) ⊗ₜ tprod R m := by
  have h := (tprod A).map_smul_univ a fun i ↦ (1 : A) ⊗ₜ[R] m i
  simp only [smul_tmul', smul_eq_mul, mul_one, RingHom.id_apply] at h
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul_tprod, h]

/-- Base change of indexed tensor products is natural for factorwise linear maps. -/
theorem baseChangeEquiv_baseChange_map {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i) (x : A ⊗[R] (⨂[R] i, M i)) :
    baseChangeEquiv R A N ((map f).baseChange A x) =
      map (fun i ↦ (f i).baseChange A) (baseChangeEquiv R A M x) := by
  refine LinearMap.congr_fun (f := (baseChangeEquiv R A N).toLinearMap ∘ₗ (map f).baseChange A)
    (g := map (fun i ↦ (f i).baseChange A) ∘ₗ (baseChangeEquiv R A M).toLinearMap) ?_ x
  ext m
  simp

end PiTensorProduct
