/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.BaseChange
public import TauCeti.Algebra.TensorProduct.Module
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Scalar extension of cell heads

The radical of a cell form commutes with flat extension of coefficients. Consequently the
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
  (S : Type*) [CommRing S] [Algebra R S]

/-- The scalar extension of a cell head carries the separate actions of the coefficient
algebra and the original cellular algebra. -/
noncomputable instance baseChangeCellHeadModule (μ : Λ) :
    Module (S ⊗[R] A) (S ⊗[R] (c.CellModule μ ⧸ c.cellRadical μ)) :=
  Module.compHom _ (BialgebraModule.tensorPairAction R S
    (c.CellModule μ ⧸ c.cellRadical μ)).toRingHom

/-- A pure tensor acts on the two factors of the extended cell head separately. -/
@[simp]
theorem tmul_smul_tmul_cellHead (μ : Λ) (s₁ s₂ : S) (a : A)
    (x : c.CellModule μ ⧸ c.cellRadical μ) :
    (s₁ ⊗ₜ[R] a) • (s₂ ⊗ₜ[R] x) = (s₁ * s₂) ⊗ₜ[R] (a • x) :=
  BialgebraModule.tensorPairAction_tmul R S (c.CellModule μ ⧸ c.cellRadical μ) s₁ a s₂ x

variable [Module.Flat R S]

/-- Flat extension of coefficients commutes with taking the quotient by the cell radical.
No nondegeneracy hypothesis on the cell form is required. -/
noncomputable def baseChangeCellHeadEquiv (μ : Λ) :
    S ⊗[R] (c.CellModule μ ⧸ c.cellRadical μ) ≃ₗ[S]
      (c.baseChange S).CellModule μ ⧸ (c.baseChange S).cellRadical μ := by
  let p := (c.cellRadical μ).restrictScalars R
  have hrange :
      LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor S S
        (p.subtype.restrictScalars R)) = p.baseChange S := by
    unfold Submodule.baseChange
    apply congrArg LinearMap.range
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    simp
  exact (Submodule.Quotient.restrictScalarsEquiv R (c.cellRadical μ)).symm.baseChange R S _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv S R S
      ((c.cellRadical μ).restrictScalars R) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hrange ≪≫ₗ
    Submodule.Quotient.equiv _ _ (c.baseChangeCellModuleEquiv S μ)
      (c.cellRadical_baseChange S μ).symm ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv S ((c.baseChange S).cellRadical μ)

/-- The head comparison sends a tensor of a quotient class to the class of its
base-changed cell vector. -/
@[simp]
theorem baseChangeCellHeadEquiv_tmul_mk (μ : Λ) (s : S) (x : c.CellModule μ) :
    c.baseChangeCellHeadEquiv S μ (s ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (c.baseChangeCellModuleEquiv S μ (s ⊗ₜ[R] x)) := by
  simp only [baseChangeCellHeadEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv_apply_tmul,
    Submodule.quotEquivOfEq_mk, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, Submodule.Quotient.restrictScalarsEquiv_mk]

/-- The inverse head comparison on a quotient class represented by a pure tensor. -/
@[simp]
theorem baseChangeCellHeadEquiv_symm_mk_baseChangeCellModuleEquiv_tmul (μ : Λ)
    (s : S) (x : c.CellModule μ) :
    (c.baseChangeCellHeadEquiv S μ).symm
        (Submodule.Quotient.mk (c.baseChangeCellModuleEquiv S μ (s ⊗ₜ[R] x))) =
      s ⊗ₜ[R] Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, baseChangeCellHeadEquiv_tmul_mk]

/-- The head comparison intertwines the algebra action on pure tensors. -/
@[simp]
theorem tmul_smul_baseChangeCellHeadEquiv_tmul (μ : Λ) (s₁ s₂ : S) (a : A)
    (x : c.CellModule μ ⧸ c.cellRadical μ) :
    (s₁ ⊗ₜ[R] a) • c.baseChangeCellHeadEquiv S μ (s₂ ⊗ₜ[R] x) =
      c.baseChangeCellHeadEquiv S μ ((s₁ * s₂) ⊗ₜ[R] (a • x)) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (c.cellRadical μ) x
  simp only [Submodule.mkQ_apply]
  rw [baseChangeCellHeadEquiv_tmul_mk, ← Submodule.Quotient.mk_smul,
    tmul_smul_baseChangeCellModuleEquiv_tmul,
    ← Submodule.Quotient.mk_smul, baseChangeCellHeadEquiv_tmul_mk]

/-- The head comparison is linear over the extended cellular algebra. In particular it
transfers simplicity to the scalar extension of the original head. -/
noncomputable def baseChangeCellHeadAlgEquiv (μ : Λ) :
    S ⊗[R] (c.CellModule μ ⧸ c.cellRadical μ) ≃ₗ[S ⊗[R] A]
      (c.baseChange S).CellModule μ ⧸ (c.baseChange S).cellRadical μ where
  toAddEquiv := (c.baseChangeCellHeadEquiv S μ).toAddEquiv
  map_smul' a x := by
    -- The structure field presents the map as toAddEquiv.toFun, which prevents the
    -- comparison lemmas from matching; expose its scalar-linear forward map first.
    change c.baseChangeCellHeadEquiv S μ (a • x) =
      a • c.baseChangeCellHeadEquiv S μ x
    induction a using TensorProduct.inductionOn with
    | tmul s a =>
      induction x using TensorProduct.inductionOn with
      | tmul t x =>
        rw [tmul_smul_tmul_cellHead, tmul_smul_baseChangeCellHeadEquiv_tmul]
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | add a b ha hb => simp only [add_smul, map_add, ha, hb]

/-- The algebra-linear head comparison has the same forward map as the scalar-linear one. -/
@[simp]
theorem baseChangeCellHeadAlgEquiv_apply (μ : Λ)
    (x : S ⊗[R] (c.CellModule μ ⧸ c.cellRadical μ)) :
    c.baseChangeCellHeadAlgEquiv S μ x = c.baseChangeCellHeadEquiv S μ x := (rfl)

/-- The algebra-linear head comparison has the same inverse as the scalar-linear one. -/
@[simp]
theorem baseChangeCellHeadAlgEquiv_symm_apply (μ : Λ)
    (x : (c.baseChange S).CellModule μ ⧸ (c.baseChange S).cellRadical μ) :
    (c.baseChangeCellHeadAlgEquiv S μ).symm x =
      (c.baseChangeCellHeadEquiv S μ).symm x := (rfl)

end Ring

section Simple

variable {K A Λ : Type*} [CommRing K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)
  (L : Type*) [Field L] [Algebra K L] [FaithfulSMul K L]

/-- A cell head after a faithful extension to a field is simple exactly when the original cell form
is nonzero. This also covers degenerate, nonzero forms. -/
theorem isSimpleModule_cellModule_quotient_baseChange_iff (μ : Λ) :
    IsSimpleModule (L ⊗[K] A)
      ((c.baseChange L).CellModule μ ⧸ (c.baseChange L).cellRadical μ) ↔
      c.cellForm μ ≠ 0 := by
  rw [isSimpleModule_cellModule_quotient_iff, ne_eq, cellForm_baseChange_eq_zero_iff]

end Simple

section Finrank

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : CellularBasis K A M)
  (L : Type*) [CommRing L] [Nontrivial L] [Algebra K L]

/-- The rank of a cell head is unchanged by extending a coefficient field to a nonzero algebra. -/
theorem finrank_cellModule_quotient_baseChange (μ : Λ) :
    finrank L ((c.baseChange L).CellModule μ ⧸ (c.baseChange L).cellRadical μ) =
      finrank K (c.CellModule μ ⧸ c.cellRadical μ) := by
  rw [← (c.baseChangeCellHeadEquiv L μ).finrank_eq, Module.finrank_baseChange]

end Finrank

end TauCeti.CellularBasis
