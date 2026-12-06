/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.CellModule
public import TauCeti.LinearAlgebra.Basis.SMul

import Mathlib.Tactic.LinearCombination

/-!
# Rescaling a cellular basis by units

Let `C μ s t` be a cellular basis of an `R`-algebra `A` and let `w μ s` be units of `R`, one for
each cell `μ` and each `s : M μ`. Then the vectors `w μ s w μ t • C μ s t` again form a cellular
basis of `A`, with the same anti-involution and the same cell ideals: this is
`TauCeti.CellularBasis.rescale`. Rescalings of this kind compare cellular bases that differ only
in their normalization, for example a basis built from elements `T_w` with one built from their
rescalings `q^(ℓ(w)) T_w`, or the images of a basis under a sign twist.

A rescaling conjugates every cell representation by the diagonal matrix of the `w μ s` and
multiplies the Gram matrix on both sides by it, so the Gram determinant changes by the square of
a unit. The coordinate rescaling `x ↦ (w μ s)⁻¹ x_s` is an `A`-linear isomorphism of cell modules
which is an isometry for the cell forms (`TauCeti.CellularBasis.rescaleCellModuleEquiv`). In
particular, the vanishing and the nondegeneracy of the cell forms, and hence the heads of the
cell modules, do not depend on the normalization.

## Main definitions

* `TauCeti.CellularBasis.rescale`: the cellular basis `w μ s w μ t • C μ s t`.
* `TauCeti.CellularBasis.rescaleCellModuleEquiv`: the isometric isomorphism of cell modules.

## Main results

* `TauCeti.CellularBasis.lowerSpan_rescale`: rescaling does not change the cell ideals.
* `TauCeti.CellularBasis.cellRep_rescale_apply`: the cell representation of the rescaled basis.
* `TauCeti.CellularBasis.gramMatrix_rescale_apply`,
  `TauCeti.CellularBasis.det_gramMatrix_rescale`: its Gram matrices and Gram determinants.
* `TauCeti.CellularBasis.cellForm_rescaleCellModuleEquiv`,
  `TauCeti.CellularBasis.cellForm_rescaleCellModuleEquiv_symm`: the isomorphism of cell modules
  and its inverse preserve the cell forms.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34,
  Definition 1.1 and Section 2.
-/

public section

open Module Submodule
open scoped Matrix

namespace TauCeti.CellularBasis

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]
  (c : CellularBasis R A M) (w : ∀ μ, M μ → Rˣ)

/-- The cellular basis `w μ s w μ t • C μ s t` obtained by rescaling the cellular basis `C μ s t`
by units `w μ s`, with the same anti-involution. -/
noncomputable def rescale : CellularBasis R A M where
  basis := c.basis.unitsSMul fun i ↦ w i.1 i.2.1 * w i.1 i.2.2
  antiInvolution := c.antiInvolution
  unop_antiInvolution_basis μ s t := by
    simp only [Basis.unitsSMul_apply, Units.smul_def, map_smul, MulOpposite.unop_smul,
      unop_antiInvolution_basis, Units.val_mul, mul_comm]
  exists_mul_basis a μ s := by
    obtain ⟨r, hr⟩ := c.exists_mul_basis a μ s
    refine ⟨fun u ↦ ((w μ u)⁻¹ : Rˣ) * w μ s * r u, fun t ↦ ?_⟩
    rw [Basis.span_image_unitsSMul]
    convert smul_mem _ ((w μ s * w μ t : Rˣ) : R) (hr t) using 1
    simp only [Basis.unitsSMul_apply, Units.smul_def, mul_smul_comm, smul_sub, Finset.smul_sum,
      smul_smul]
    congr 2 with u
    congr 1
    simp only [Units.val_mul]
    calc _ = (((w μ u)⁻¹ : Rˣ) : R) * w μ u * (w μ s * w μ t * r u) := by ring
      _ = _ := by rw [Units.inv_mul, one_mul]

/-- The basis vector `C' μ s t` of the rescaled basis is `w μ s w μ t • C μ s t`. -/
@[simp]
theorem rescale_basis (μ : Λ) (s t : M μ) :
    (c.rescale w).basis ⟨μ, s, t⟩ = (w μ s * w μ t : R) • c.basis ⟨μ, s, t⟩ := by
  rw [rescale, Basis.unitsSMul_apply, Units.smul_def, Units.val_mul]

/-- Rescaling keeps the anti-involution. -/
@[simp]
theorem rescale_antiInvolution : (c.rescale w).antiInvolution = c.antiInvolution :=
  (rfl)

/-- The coordinates in the rescaled basis are the rescaled coordinates. -/
@[simp]
theorem rescale_basis_repr (x : A) (μ : Λ) (s t : M μ) :
    (c.rescale w).basis.repr x ⟨μ, s, t⟩ =
      (((w μ s)⁻¹ : Rˣ) : R) * (((w μ t)⁻¹ : Rˣ) : R) * c.basis.repr x ⟨μ, s, t⟩ := by
  rw [rescale, Basis.repr_unitsSMul, Units.smul_def, mul_inv_rev, smul_eq_mul, Units.val_mul,
    mul_comm (((w μ t)⁻¹ : Rˣ) : R)]

/-- Rescaling does not change the span `A(<μ)` of the cells strictly below `μ`. -/
@[simp]
theorem lowerSpan_rescale (μ : Λ) : (c.rescale w).lowerSpan μ = c.lowerSpan μ := by
  rw [lowerSpan_def, lowerSpan_def]
  exact Basis.span_image_unitsSMul _ _ _

/-- Rescaling does not change the span `A(≤μ)` of the cells below or at `μ`. -/
@[simp]
theorem leSpan_rescale (μ : Λ) : (c.rescale w).leSpan μ = c.leSpan μ := by
  rw [leSpan_def, leSpan_def]
  exact Basis.span_image_unitsSMul _ _ _

variable [∀ μ, DecidableEq (M μ)]

/-- The cell representation of the rescaled basis is the cell representation of `c` conjugated
by the diagonal matrix of the units `w μ s`. -/
@[simp]
theorem cellRep_rescale_apply (μ : Λ) (a : A) (u s : M μ) :
    (c.rescale w).cellRep μ a u s =
      (((w μ u)⁻¹ : Rˣ) : R) * w μ s * c.cellRep μ a u s := by
  rw [cellRep_apply, cellRep_apply, rescale_basis, mul_smul_comm, map_smul, Finsupp.smul_apply,
    rescale_basis_repr, smul_eq_mul]
  calc _ = (((w μ u)⁻¹ : Rˣ) : R) * w μ s * ((((w μ s)⁻¹ : Rˣ) : R) * w μ s) *
        c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ := by ring
    _ = _ := by rw [Units.inv_mul, mul_one]

/-- The Gram matrix of the rescaled basis: `φ'_μ(t, u) = w μ t w μ u φ_μ(t, u)`. -/
@[simp]
theorem gramMatrix_rescale_apply (μ : Λ) (t u : M μ) :
    (c.rescale w).gramMatrix μ t u = w μ t * w μ u * c.gramMatrix μ t u := by
  have h := (c.rescale w).cellRep_basis μ t t u t
  simp only [↓reduceIte, rescale_basis, map_smul, cellRep_rescale_apply, cellRep_basis,
    Matrix.smul_apply, smul_eq_mul] at h
  rw [← h]
  calc _ = (((w μ t)⁻¹ : Rˣ) : R) * w μ t * (w μ t * w μ u * c.gramMatrix μ t u) := by ring
    _ = _ := by rw [Units.inv_mul, one_mul]

/-- The Gram matrix of the rescaled basis is that of `c` multiplied on both sides by the diagonal
matrix of the units `w μ s`. -/
theorem gramMatrix_rescale (μ : Λ) :
    (c.rescale w).gramMatrix μ =
      Matrix.diagonal (fun s ↦ (w μ s : R)) * c.gramMatrix μ *
        Matrix.diagonal (fun s ↦ (w μ s : R)) := by
  ext t u
  rw [gramMatrix_rescale_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Rescaling multiplies the Gram determinant by the square of the product of the units. -/
theorem det_gramMatrix_rescale (μ : Λ) :
    ((c.rescale w).gramMatrix μ).det = (∏ s, (w μ s : R)) ^ 2 * (c.gramMatrix μ).det := by
  rw [gramMatrix_rescale, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring

/-- The isomorphism between the cell modules of `c` and of its rescaling `c.rescale w`, which
divides the coordinate at `s` by `w μ s`. It sends the standard basis vector of `s` to
`(w μ s)⁻¹` times the standard basis vector of the rescaled basis. -/
noncomputable def rescaleCellModuleEquiv (μ : Λ) :
    c.CellModule μ ≃ₗ[A] (c.rescale w).CellModule μ where
  toFun x := ((c.rescale w).cellModuleEquiv μ).symm
    fun s ↦ (((w μ s)⁻¹ : Rˣ) : R) * c.cellModuleEquiv μ x s
  invFun x := (c.cellModuleEquiv μ).symm fun s ↦ (w μ s : R) * (c.rescale w).cellModuleEquiv μ x s
  left_inv x := by
    apply (c.cellModuleEquiv μ).injective
    ext s
    simp
  right_inv x := by
    apply ((c.rescale w).cellModuleEquiv μ).injective
    ext s
    simp
  map_add' x y := by
    apply ((c.rescale w).cellModuleEquiv μ).injective
    ext s
    simp [mul_add]
  map_smul' a x := by
    apply ((c.rescale w).cellModuleEquiv μ).injective
    ext u
    simp only [LinearEquiv.apply_symm_apply, cellModuleEquiv_smul, Matrix.mulVec, dotProduct,
      cellRep_rescale_apply, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    linear_combination (-((((w μ u)⁻¹ : Rˣ) : R) * c.cellRep μ a u s * c.cellModuleEquiv μ x s)) *
      Units.mul_inv (w μ s)

/-- The coordinates of the image of `x` under `rescaleCellModuleEquiv` are those of `x` divided
by the units `w μ s`. -/
@[simp]
theorem cellModuleEquiv_rescaleCellModuleEquiv (μ : Λ) (x : c.CellModule μ) (s : M μ) :
    (c.rescale w).cellModuleEquiv μ (c.rescaleCellModuleEquiv w μ x) s =
      (((w μ s)⁻¹ : Rˣ) : R) * c.cellModuleEquiv μ x s := by
  simp [rescaleCellModuleEquiv]

/-- The coordinates of the inverse image of `x` under `rescaleCellModuleEquiv` are those of `x`
multiplied by the units `w μ s`. -/
@[simp]
theorem cellModuleEquiv_rescaleCellModuleEquiv_symm (μ : Λ) (x : (c.rescale w).CellModule μ)
    (s : M μ) :
    c.cellModuleEquiv μ ((c.rescaleCellModuleEquiv w μ).symm x) s =
      w μ s * (c.rescale w).cellModuleEquiv μ x s := by
  simp [rescaleCellModuleEquiv]

/-- `rescaleCellModuleEquiv` sends the standard basis vector of `s` to `(w μ s)⁻¹` times the
standard basis vector of `s` for the rescaled basis. -/
theorem rescaleCellModuleEquiv_cellBasis (μ : Λ) (s : M μ) :
    c.rescaleCellModuleEquiv w μ (c.cellBasis μ s) =
      (((w μ s)⁻¹ : Rˣ) : R) • (c.rescale w).cellBasis μ s := by
  apply ((c.rescale w).cellModuleEquiv μ).injective
  ext u
  rw [cellModuleEquiv_rescaleCellModuleEquiv, map_smul, cellModuleEquiv_cellBasis,
    cellModuleEquiv_cellBasis]
  by_cases h : u = s
  · subst h
    simp
  · simp [h]

/-- The inverse of `rescaleCellModuleEquiv` sends the standard basis vector of `s` for the rescaled
basis to `w μ s` times the standard basis vector of `s`. -/
theorem rescaleCellModuleEquiv_symm_cellBasis (μ : Λ) (s : M μ) :
    (c.rescaleCellModuleEquiv w μ).symm ((c.rescale w).cellBasis μ s) =
      (w μ s : R) • c.cellBasis μ s := by
  apply (c.cellModuleEquiv μ).injective
  ext u
  rw [cellModuleEquiv_rescaleCellModuleEquiv_symm, map_smul, cellModuleEquiv_cellBasis,
    cellModuleEquiv_cellBasis]
  by_cases h : u = s
  · subst h
    simp
  · simp [h]

/-- `rescaleCellModuleEquiv` is an isometry for the cell forms. -/
@[simp]
theorem cellForm_rescaleCellModuleEquiv (μ : Λ) (x y : c.CellModule μ) :
    (c.rescale w).cellForm μ (c.rescaleCellModuleEquiv w μ x) (c.rescaleCellModuleEquiv w μ y) =
      c.cellForm μ x y := by
  simp only [cellForm_apply, dotProduct, Matrix.mulVec, cellModuleEquiv_rescaleCellModuleEquiv,
    gramMatrix_rescale_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  calc _ = ((((w μ t)⁻¹ : Rˣ) : R) * w μ t) * ((((w μ u)⁻¹ : Rˣ) : R) * w μ u) *
        (c.cellModuleEquiv μ x t * (c.gramMatrix μ t u * c.cellModuleEquiv μ y u)) := by ring
    _ = _ := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul]

/-- The inverse of `rescaleCellModuleEquiv` is an isometry for the cell forms. -/
@[simp]
theorem cellForm_rescaleCellModuleEquiv_symm (μ : Λ) (x y : (c.rescale w).CellModule μ) :
    c.cellForm μ ((c.rescaleCellModuleEquiv w μ).symm x) ((c.rescaleCellModuleEquiv w μ).symm y) =
      (c.rescale w).cellForm μ x y := by
  rw [← cellForm_rescaleCellModuleEquiv, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- `rescaleCellModuleEquiv` identifies the cell radicals of `c` and of its rescaling. -/
theorem rescaleCellModuleEquiv_mem_cellRadical_iff (μ : Λ) (x : c.CellModule μ) :
    c.rescaleCellModuleEquiv w μ x ∈ (c.rescale w).cellRadical μ ↔ x ∈ c.cellRadical μ := by
  simp only [mem_cellRadical]
  refine ⟨fun hx y ↦ ?_, fun hx y ↦ ?_⟩
  · simpa using hx (c.rescaleCellModuleEquiv w μ y)
  · obtain ⟨y, rfl⟩ := (c.rescaleCellModuleEquiv w μ).surjective y
    simpa using hx y

/-- Vanishing of the cell form does not depend on the normalization of the cellular basis. -/
@[simp]
theorem cellForm_rescale_eq_zero_iff (μ : Λ) :
    (c.rescale w).cellForm μ = 0 ↔ c.cellForm μ = 0 := by
  simp only [← cellRadical_eq_top_iff, Submodule.eq_top_iff']
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · exact (c.rescaleCellModuleEquiv_mem_cellRadical_iff w μ x).mp (h _)
  · obtain ⟨x, rfl⟩ := (c.rescaleCellModuleEquiv w μ).surjective x
    exact (c.rescaleCellModuleEquiv_mem_cellRadical_iff w μ x).mpr (h x)

/-- Triviality of the cell radical does not depend on the normalization of the cellular basis. -/
@[simp]
theorem cellRadical_rescale_eq_bot_iff (μ : Λ) :
    (c.rescale w).cellRadical μ = ⊥ ↔ c.cellRadical μ = ⊥ := by
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact (c.rescaleCellModuleEquiv w μ).map_eq_zero_iff.mp
      (h _ ((c.rescaleCellModuleEquiv_mem_cellRadical_iff w μ x).mpr hx))
  · obtain ⟨x, rfl⟩ := (c.rescaleCellModuleEquiv w μ).surjective x
    rw [h x ((c.rescaleCellModuleEquiv_mem_cellRadical_iff w μ x).mp hx), map_zero]

/-- Nondegeneracy of the cell form does not depend on the normalization of the cellular basis. -/
@[simp]
theorem nondegenerate_cellForm_rescale_iff (μ : Λ) :
    ((c.rescale w).cellForm μ).Nondegenerate ↔ (c.cellForm μ).Nondegenerate := by
  simp only [nondegenerate_cellForm_iff_cellRadical_eq_bot, cellRadical_rescale_eq_bot_iff]

end TauCeti.CellularBasis
