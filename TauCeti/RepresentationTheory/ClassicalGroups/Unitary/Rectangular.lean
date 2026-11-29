/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.HomogeneousAction
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational.PolynomialAction
public import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Product

/-!
# The unitary restriction of forms on rectangular matrices

For the substitution `P(Z) ↦ P(gᵀ * Z * h)` each factor acts polynomially. Thus
Weyl's unitarian trick for a pair of general linear groups applies to the homogeneous
forms in this action, as used in R. Howe, *Perspectives on invariant theory*, §2.1.
-/

public section

open Matrix MvPolynomial
open scoped Kronecker

namespace TauCeti

/-- The left factor acts polynomially on the degree-`d` forms on rectangular matrices. -/
theorem isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inl (m n d : ℕ) :
    IsPolynomialRep ((rectangularHomogeneousMatrixRep d).comp
      (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  apply isPolynomialRep_of_polynomialAction (mvPolynomialX (Fin m) (Fin m) ℂ ⊗ₖ 1)
  intro g p
  rw [MonoidHom.comp_apply, MonoidHom.inl_apply, coe_rectangularHomogeneousMatrixRep_apply]
  congr 2
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : j = l <;> simp [h]

/-- The right factor acts polynomially on the degree-`d` forms on rectangular matrices. -/
theorem isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inr (m n d : ℕ) :
    IsPolynomialRep ((rectangularHomogeneousMatrixRep d).comp
      (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  apply isPolynomialRep_of_polynomialAction (1 ⊗ₖ mvPolynomialX (Fin n) (Fin n) ℂ)
  intro g p
  rw [MonoidHom.comp_apply, MonoidHom.inr_apply, coe_rectangularHomogeneousMatrixRep_apply]
  congr 2
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k <;> simp [h]

/-- Restriction of the two-sided action on rectangular forms to the product of unitary groups
preserves the entire lattice of invariant subspaces. -/
noncomputable def rectangularHomogeneousMatrixRepSubrepresentationOrderIso (m n d : ℕ) :
    Subrepresentation ((rectangularHomogeneousMatrixRep d).comp (MonoidHom.prodMap
      (Unitary.toUnits : Matrix.unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ)
      (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))) ≃o
      Subrepresentation (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := ℂ) d) :=
  unitaryProdSubrepresentationOrderIso
    (isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inl m n d).isRationalRep
    (isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inr m n d).isRationalRep

/-- The correspondence from unitary-invariant to general-linear-invariant forms preserves the
underlying submodule of homogeneous polynomials. -/
@[simp]
theorem rectangularHomogeneousMatrixRepSubrepresentationOrderIso_apply_toSubmodule (m n d : ℕ)
    (S : Subrepresentation ((rectangularHomogeneousMatrixRep d).comp (MonoidHom.prodMap
      (Unitary.toUnits : Matrix.unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ)
      (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ)))) :
    (rectangularHomogeneousMatrixRepSubrepresentationOrderIso m n d S).toSubmodule =
      S.toSubmodule := by
  exact unitaryProdSubrepresentationOrderIso_apply_toSubmodule _ _ S

/-- The inverse correspondence restricts the two-sided action on the same subspace. -/
@[simp]
theorem rectangularHomogeneousMatrixRepSubrepresentationOrderIso_symm_apply (m n d : ℕ)
    (S : Subrepresentation (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := ℂ) d)) :
    (rectangularHomogeneousMatrixRepSubrepresentationOrderIso m n d).symm S =
      S.res (MonoidHom.prodMap Unitary.toUnits Unitary.toUnits) := by
  exact unitaryProdSubrepresentationOrderIso_symm_apply _ _ S

end TauCeti
