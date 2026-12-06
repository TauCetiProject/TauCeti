/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.BaseChange
public import TauCeti.Algebra.Cellular.Simple
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Scalar extension of cell heads

The radical of a cell form commutes with free extension of coefficients. Consequently the
quotient of a cell module by its radical commutes with such an extension as well. The
comparison sends a pure tensor of a quotient class to the class of the corresponding
base-changed cell vector, and intertwines the algebra actions.

For field extensions this identifies the scalar extension of each nonzero cell head with
the corresponding simple head of the extended cellular algebra. In particular the result
applies to degenerate cell forms; it does not require semisimplicity or a nonzero Gram
determinant. This is the scalar-extension comparison used for absolute simplicity of cell
heads, including the heads obtained at singular parameters.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34,
  Section 3.
-/

public section

open Module Submodule
open scoped TensorProduct

namespace TauCeti.CellularBasis

section Ring

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)
  (S : Type*) [CommRing S] [Algebra R S] [Module.Free R S]

/-- A free coefficient extension carries exactly the original cell radical to the radical
of the extended form, under the canonical cell-module comparison. -/
theorem baseChangeCellModuleEquiv_mem_cellRadical_iff (μ : Λ)
    (x : S ⊗[R] c.CellModule μ) :
    c.baseChangeCellModuleEquiv S μ x ∈ (c.baseChange S).cellRadical μ ↔
      x ∈ ((c.cellRadical μ).restrictScalars R).baseChange S := by
  rw [c.restrictScalars_cellRadical, ← LinearMap.BilinForm.ker_baseChange,
    LinearMap.mem_ker]
  constructor
  · intro hx
    apply LinearMap.ext
    intro y
    simp only [LinearMap.zero_apply]
    rw [← c.cellForm_baseChangeCellModuleEquiv]
    exact ((c.baseChange S).mem_cellRadical μ _).mp hx _
  · intro hx
    apply ((c.baseChange S).mem_cellRadical μ _).mpr
    intro y
    obtain ⟨z, rfl⟩ := (c.baseChangeCellModuleEquiv S μ).surjective y
    rw [c.cellForm_baseChangeCellModuleEquiv]
    exact LinearMap.congr_fun hx z

/-- The scalar subspace of the extended cell radical is the image of the base change
of the original radical. -/
theorem cellRadical_baseChange (μ : Λ) :
    ((c.baseChange S).cellRadical μ).restrictScalars S =
      (((c.cellRadical μ).restrictScalars R).baseChange S).map
        (c.baseChangeCellModuleEquiv S μ).toLinearMap := by
  ext y
  obtain ⟨x, rfl⟩ := (c.baseChangeCellModuleEquiv S μ).surjective y
  simp only [restrictScalars_mem, mem_map, LinearEquiv.coe_toLinearMap,
    (c.baseChangeCellModuleEquiv S μ).injective.eq_iff, exists_eq_right]
  exact c.baseChangeCellModuleEquiv_mem_cellRadical_iff S μ x

/-- Free extension of coefficients commutes with taking the quotient by the cell radical.
No nondegeneracy hypothesis on the cell form is required. -/
noncomputable def baseChangeCellHeadEquiv (μ : Λ) :
    S ⊗[R] (c.CellModule μ ⧸ c.cellRadical μ) ≃ₗ[S]
      (c.baseChange S).CellModule μ ⧸ (c.baseChange S).cellRadical μ :=
  (Submodule.Quotient.restrictScalarsEquiv R (c.cellRadical μ)).symm.baseChange R S _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv S R S
      ((c.cellRadical μ).restrictScalars R) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rfl) ≪≫ₗ
    Submodule.Quotient.equiv _ _ (c.baseChangeCellModuleEquiv S μ)
      (c.cellRadical_baseChange S μ).symm ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv S ((c.baseChange S).cellRadical μ)

/-- The head comparison sends a tensor of a quotient class to the class of its
base-changed cell vector. -/
@[simp]
theorem baseChangeCellHeadEquiv_tmul_mk (μ : Λ) (s : S) (x : c.CellModule μ) :
    c.baseChangeCellHeadEquiv S μ (s ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (c.baseChangeCellModuleEquiv S μ (s ⊗ₜ[R] x)) := (rfl)

/-- The inverse head comparison on a quotient class represented by a pure tensor. -/
@[simp]
theorem baseChangeCellHeadEquiv_symm_mk (μ : Λ) (s : S) (x : c.CellModule μ) :
    (c.baseChangeCellHeadEquiv S μ).symm
        (Submodule.Quotient.mk (c.baseChangeCellModuleEquiv S μ (s ⊗ₜ[R] x))) =
      s ⊗ₜ[R] Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, baseChangeCellHeadEquiv_tmul_mk]

/-- The head comparison intertwines the algebra action on pure tensors. -/
theorem tmul_smul_baseChangeCellHeadEquiv_tmul (μ : Λ) (s₁ s₂ : S) (a : A)
    (x : c.CellModule μ ⧸ c.cellRadical μ) :
    (s₁ ⊗ₜ[R] a) • c.baseChangeCellHeadEquiv S μ (s₂ ⊗ₜ[R] x) =
      c.baseChangeCellHeadEquiv S μ ((s₁ * s₂) ⊗ₜ[R] (a • x)) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (c.cellRadical μ) x
  simp only [Submodule.mkQ_apply]
  rw [baseChangeCellHeadEquiv_tmul_mk, ← Submodule.Quotient.mk_smul,
    tmul_smul_baseChangeCellModuleEquiv_tmul,
    ← Submodule.Quotient.mk_smul, baseChangeCellHeadEquiv_tmul_mk]

omit [Module.Free R S] in
/-- A faithful coefficient extension preserves and reflects whether a cell form vanishes. -/
@[simp]
theorem cellForm_baseChange_eq_zero_iff [FaithfulSMul R S] (μ : Λ) :
    (c.baseChange S).cellForm μ = 0 ↔ c.cellForm μ = 0 := by
  rw [(c.baseChange S).cellForm_eq_zero_iff, c.cellForm_eq_zero_iff, c.gramMatrix_baseChange]
  constructor
  · intro h
    ext i j
    exact (FaithfulSMul.algebraMap_injective R S) (by simpa using congrFun (congrFun h i) j)
  · intro h
    simp [h]

end Ring

section Field

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)
  (L : Type*) [Field L] [Algebra K L]

/-- A cell head after any field extension is simple exactly when the original cell form
is nonzero. This also covers degenerate, nonzero forms. -/
theorem isSimpleModule_cellModule_quotient_baseChange_iff (μ : Λ) :
    IsSimpleModule (L ⊗[K] A)
      ((c.baseChange L).CellModule μ ⧸ (c.baseChange L).cellRadical μ) ↔
      c.cellForm μ ≠ 0 := by
  rw [isSimpleModule_cellModule_quotient_iff, ne_eq, cellForm_baseChange_eq_zero_iff]

/-- The dimension of a cell head is unchanged by extension of the coefficient field. -/
theorem finrank_cellModule_quotient_baseChange (μ : Λ) :
    finrank L ((c.baseChange L).CellModule μ ⧸ (c.baseChange L).cellRadical μ) =
      finrank K (c.CellModule μ ⧸ c.cellRadical μ) := by
  rw [← (c.baseChangeCellHeadEquiv L μ).finrank_eq, Module.finrank_baseChange]

end Field

end TauCeti.CellularBasis
