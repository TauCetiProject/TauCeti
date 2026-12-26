/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.LinearAlgebra.DirectSum.TensorProduct

/-!
# Cofree comodules and direct sums

`TauCeti.Comodule.directSumCofreeDesc` assembles morphisms out of the cofree comodules on
individual summands into one morphism out of the cofree comodule on the direct sum.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti

attribute [local instance] Comodule.cofree Comodule.directSum

namespace Comodule

variable {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- Distribute the cofree comodule over a direct sum. -/
private noncomputable def directSumCofreeToDirectSum :
    Hom R C ((⨁ i, M i) ⊗[R] C) (⨁ i, M i ⊗[R] C) := by
  let e := TensorProduct.directSumLeft R R M C
  let f := directSumDesc (R := R) (C := C) (fun i ↦ M i ⊗[R] C)
    (fun i ↦ Hom.cofreeMap (C := C) (DirectSum.lof R ι M i))
  have hf : f.toLinearMap = e.symm.toLinearMap := by
    refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun t ↦ ?_
    dsimp only [f, e]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.coe_toLinearMap, directSumDesc_lof,
      Hom.cofreeMap_apply, LinearEquiv.coe_toLinearMap, DirectSum.lof_eq_of]
    exact (TensorProduct.directSumLeft_symm_of R R t).symm
  exact ⟨e.toLinearMap, Hom.map_coact_of_comp_eq_id f
    (by rw [hf]; exact e.comp_symm) (by rw [hf]; exact e.symm_comp)⟩

/-- The linear map distributing the cofree comodule over a direct sum. -/
private theorem directSumCofreeToDirectSum_toLinearMap :
    (directSumCofreeToDirectSum (R := R) (C := C) M).toLinearMap =
      (TensorProduct.directSumLeft R R M C).toLinearMap := (rfl)

/-- Distributing over a direct sum acts by `TensorProduct.directSumLeft`. -/
private theorem directSumCofreeToDirectSum_apply (t : (⨁ i, M i) ⊗[R] C) :
    directSumCofreeToDirectSum (R := R) (C := C) M t =
      TensorProduct.directSumLeft R R M C t := (rfl)

/-- A family of morphisms `Mᵢ ⊗ C → N` out of the cofree comodules gives a morphism
`(⨁ Mᵢ) ⊗ C → N`. -/
noncomputable def directSumCofreeDesc (r : ∀ i, Hom R C (M i ⊗[R] C) N) :
    Hom R C ((⨁ i, M i) ⊗[R] C) N :=
  (directSumDesc (fun i ↦ M i ⊗[R] C) r).comp (directSumCofreeToDirectSum M)

/-- Two morphisms from the cofree comodule on a direct sum agree if they agree on each
cofree summand. -/
theorem directSumCofree_hom_ext {f g : Hom R C ((⨁ i, M i) ⊗[R] C) N}
    (h : ∀ i (t : M i ⊗[R] C), f ((DirectSum.lof R ι M i).rTensor C t) =
      g ((DirectSum.lof R ι M i).rTensor C t)) : f = g := by
  apply Hom.toLinearMap_injective
  apply TensorProduct.ext
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ LinearMap.ext fun c ↦ ?_
  have hi := h i (m ⊗ₜ[R] c)
  rw [LinearMap.rTensor_tmul] at hi
  simpa only [LinearMap.comp_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    Hom.coe_toLinearMap] using hi

/-- The underlying linear map of the cofree direct-sum descendent. -/
@[simp]
theorem directSumCofreeDesc_toLinearMap (r : ∀ i, Hom R C (M i ⊗[R] C) N) :
    (directSumCofreeDesc M r).toLinearMap =
      DirectSum.toModule R ι N (fun i ↦ (r i).toLinearMap) ∘ₗ
      (TensorProduct.directSumLeft R R M C).toLinearMap := by
  rw [directSumCofreeDesc, Hom.comp_toLinearMap, directSumDesc_toLinearMap,
    directSumCofreeToDirectSum_toLinearMap]

/-- The morphism `directSumCofreeDesc` on the summand `Mᵢ ⊗ C`. -/
@[simp]
theorem directSumCofreeDesc_rTensor_lof (r : ∀ i, Hom R C (M i ⊗[R] C) N) (i : ι)
    (t : M i ⊗[R] C) : directSumCofreeDesc M r ((DirectSum.lof R ι M i).rTensor C t) =
      r i t := by
  rw [directSumCofreeDesc, Hom.comp_apply, directSumCofreeToDirectSum_apply,
    TensorProduct.directSumLeft_rTensor_lof, directSumDesc_lof]

/-- The cofree direct-sum morphism on a pure tensor in one summand. -/
@[simp]
theorem directSumCofreeDesc_lof_tmul (r : ∀ i, Hom R C (M i ⊗[R] C) N)
    (i : ι) (m : M i) (c : C) :
    directSumCofreeDesc M r (DirectSum.lof R ι M i m ⊗ₜ[R] c) =
      r i (m ⊗ₜ[R] c) := by
  simpa only [LinearMap.rTensor_tmul] using directSumCofreeDesc_rTensor_lof M r i (m ⊗ₜ[R] c)

end Comodule

end TauCeti
