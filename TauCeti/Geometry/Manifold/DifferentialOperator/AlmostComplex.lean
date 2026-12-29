/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.DirectSum
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Symplectic.Prod.Basic

/-!
# Almost complex structures of order zero on sections of vector bundles

An almost complex structure `J` on the real vector space `Γ(E)` of `C^n` sections of a vector
bundle `E` comes from a bundle map `E → E` when it commutes with multiplication by real `C^n`
functions, that is, when it is a differential operator of order zero. This file gives two sources of
such structures. If `E` is a complex vector bundle, multiplication by `i` on `Γ(E)`, the structure
`TauCeti.AlmostComplexStructure.ofComplexModule`, has order zero
(`TauCeti.AlmostComplexStructure.ofComplexModule_mem_differentialOperators_zero`). If `J₁` and `J₂`
are almost complex structures on `Γ(E₁)` and `Γ(E₂)`, then `(s₁, s₂) ↦ (J₁ s₁, J₂ s₂)` is one on
`Γ(E₁ ⊕ E₂)` (`TauCeti.AlmostComplexStructure.sectionProd`), of order zero when `J₁` and `J₂` are
(`TauCeti.AlmostComplexStructure.sectionProd_mem_differentialOperators_zero`).

## Main definitions

* `TauCeti.AlmostComplexStructure.sectionProd`: the almost complex structure `J₁ ⊕ J₂` on
  `Γ(E₁ ⊕ E₂)`.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti.AlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-! ### Multiplication by `i` on a complex bundle -/

section ComplexBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

/-- Multiplication by `i` on the `C^n` sections of a complex vector bundle over a real manifold is
a bundle map: a real differential operator of order zero. -/
theorem ofComplexModule_mem_differentialOperators_zero :
    (ofComplexModule Cₛ^n⟮I; F, V⟯).toLinearMap ∈
      differentialOperators ℝ C^n⟮I, M; ℝ⟯ Cₛ^n⟮I; F, V⟯ Cₛ^n⟮I; F, V⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun f s ↦ by
    ext x
    simpa using smul_comm Complex.I (f x) (s x)

end ComplexBundle

/-! ### Direct sums -/

variable
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  (J₁ : AlmostComplexStructure Cₛ^n⟮I; F₁, E₁⟯) (J₂ : AlmostComplexStructure Cₛ^n⟮I; F₂, E₂⟯)

/-- **The direct sum of two almost complex structures on sections**: the operator
`(s₁, s₂) ↦ (J₁ s₁, J₂ s₂)` on the `C^n` sections of `E₁ ⊕ E₂`. -/
def sectionProd : AlmostComplexStructure Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ :=
  (J₁.prod J₂).transport (prodLinearEquiv ℝ I F₁ F₂ n E₁ E₂).symm

/-- The operator of the direct sum is the diagonal block operator. -/
theorem sectionProd_toLinearMap :
    (J₁.sectionProd J₂).toLinearMap = blockLinearMap J₁.toLinearMap 0 0 J₂.toLinearMap := by
  rw [blockLinearMap_zero₁₂_zero₂₁_eq_prodMap, sectionProd, transport_toLinearMap,
    prod_toLinearMap, LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_assoc]

/-- The direct sum acts on each component of a section. -/
@[simp]
theorem sectionProd_apply_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : M) :
    J₁.sectionProd J₂ s x =
      (J₁ (fstLinearMap ℝ I F₁ F₂ n E₁ E₂ s) x, J₂ (sndLinearMap ℝ I F₁ F₂ n E₁ E₂ s) x) := by
  rw [sectionProd_toLinearMap, blockLinearMap_apply]
  simp

variable {J₁ J₂}

/-- The direct sum of two bundle maps is a bundle map: if `J₁` and `J₂` are differential operators
of order zero, then so is their direct sum. -/
theorem sectionProd_mem_differentialOperators_zero
    (h₁ : J₁.toLinearMap ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ _ _ 0)
    (h₂ : J₂.toLinearMap ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯ _ _ 0) :
    (J₁.sectionProd J₂).toLinearMap ∈ differentialOperators ℝ C^n⟮I, M; ℝ⟯
      Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ 0 := by
  rw [mem_differentialOperators_zero_iff] at h₁ h₂ ⊢
  intro f s
  have hfst : fstLinearMap ℝ I F₁ F₂ n E₁ E₂ (f • s) = f • fstLinearMap ℝ I F₁ F₂ n E₁ E₂ s :=
    mem_differentialOperators_zero_iff.1 fstLinearMap_mem_differentialOperators_zero f s
  have hsnd : sndLinearMap ℝ I F₁ F₂ n E₁ E₂ (f • s) = f • sndLinearMap ℝ I F₁ F₂ n E₁ E₂ s :=
    mem_differentialOperators_zero_iff.1 sndLinearMap_mem_differentialOperators_zero f s
  rw [sectionProd_toLinearMap]
  ext x <;> simp [hfst, hsnd, h₁, h₂]

end TauCeti.AlmostComplexStructure
