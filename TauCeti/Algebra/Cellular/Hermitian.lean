/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.CellModule
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-!
# Hermitian cell forms of cellular algebras over star rings

Over a commutative star ring `R`, the canonical bilinear form `cellForm` of a cell module of a
cellular algebra has a sesquilinear companion: conjugate the coefficients of the first argument
in the standard cell basis, then apply the cell form. This is the **Hermitian cell form**
`cellSesqForm`, a sesquilinear form `W(μ) →ₗ⋆[R] W(μ) →ₗ[R] R` whose matrix in the standard
basis is the same Gram matrix `gramMatrix` as that of the bilinear form, so the two forms have the
same Gram determinant. Over `ℂ`, positivity of a cell module is a property of this sesquilinear
form, not of the bilinear one.

Coefficient conjugation is the coordinatewise star of the cell module, and
`cellSesqForm μ x y = cellForm μ (star x) y`
(`TauCeti.CellularBasis.cellSesqForm_apply_eq_cellForm`).

* The form is Hermitian (`LinearMap.IsSymm`) exactly when all entries of the Gram matrix are
  self-adjoint (`TauCeti.CellularBasis.isSymm_cellSesqForm_iff`), that is, since the Gram matrix is
  symmetric, when it is a Hermitian matrix.
* The form is invariant under the algebra action twisted by a conjugation of the algebra: if
  the cell representation of `b` is the entrywise conjugate of that of `a`, then
  `⟨a • x, y⟩ = ⟨x, b* • y⟩`, where `b*` is the anti-involution of `b`
  (`TauCeti.CellularBasis.cellSesqForm_smul_of_cellRep_eq_map_star`). Such a `b` is supplied by
  any conjugate-linear ring endomorphism of the algebra fixing the cellular basis
  (`TauCeti.CellularBasis.cellRep_eq_map_star`), such as coefficient conjugation of a diagram
  algebra whose cellular basis consists of diagrams.

## Main definitions

* `TauCeti.CellularBasis.cellSesqForm`: the Hermitian cell form of a cell module.

## Main results

* `TauCeti.CellularBasis.toMatrix₂_cellSesqForm`: its matrix in the standard cell basis is the
  Gram matrix.
* `TauCeti.CellularBasis.cellSesqForm_apply_eq_cellForm`: it is the bilinear cell form with the
  first argument conjugated.
* `TauCeti.CellularBasis.isSymm_cellSesqForm_iff`: it is Hermitian if and only if the entries of
  the Gram matrix are self-adjoint.
* `TauCeti.CellularBasis.cellRep_eq_map_star`,
  `TauCeti.CellularBasis.cellSesqForm_smul_of_cellRep_eq_map_star`: invariance under the action
  twisted by a basis-fixing conjugation.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34, §2 (the
  bilinear cell form and its invariance, from which the sesquilinear statements here follow).
-/

public section

open Module
open scoped Matrix

namespace TauCeti.CellularBasis

variable {R A Λ : Type*} [CommRing R] [StarRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] (c : CellularBasis R A M)

variable [∀ μ, DecidableEq (M μ)]

/-! ### The Hermitian cell form -/

/-- The **Hermitian cell form** of the cell module `W(μ)`: the sesquilinear form, conjugate-linear
in the first argument, whose matrix in the standard cell basis is the Gram matrix of the cell.
It is the bilinear cell form with its first argument conjugated
(`TauCeti.CellularBasis.cellSesqForm_apply_eq_cellForm`). -/
noncomputable def cellSesqForm (μ : Λ) : c.CellModule μ →ₗ⋆[R] c.CellModule μ →ₗ[R] R :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd R) (c.cellBasis μ) (c.cellBasis μ) (c.gramMatrix μ)

/-- The matrix of the Hermitian cell form in the standard cell basis is the Gram matrix, as for
the bilinear cell form (`TauCeti.CellularBasis.toMatrix_cellBasis_cellForm`). -/
@[simp]
theorem toMatrix₂_cellSesqForm (μ : Λ) :
    LinearMap.toMatrix₂ (c.cellBasis μ) (c.cellBasis μ) (c.cellSesqForm μ) = c.gramMatrix μ :=
  (LinearMap.toMatrix₂ (c.cellBasis μ) (c.cellBasis μ)).apply_symm_apply _

@[simp]
theorem cellSesqForm_cellBasis (μ : Λ) (s t : M μ) :
    c.cellSesqForm μ (c.cellBasis μ s) (c.cellBasis μ t) = c.gramMatrix μ s t :=
  Matrix.toLinearMapₛₗ₂_apply_basis _ _ _ _ _

/-- The Hermitian cell form in coordinates: `⟨x, y⟩ = star x ⬝ᵥ (G *ᵥ y)` for the Gram matrix
`G`. -/
theorem cellSesqForm_apply (μ : Λ) (x y : c.CellModule μ) :
    c.cellSesqForm μ x y =
      star (c.cellModuleEquiv μ x) ⬝ᵥ (c.gramMatrix μ *ᵥ c.cellModuleEquiv μ y) := by
  have hrepr (z : c.CellModule μ) : ⇑((c.cellBasis μ).repr z) = c.cellModuleEquiv μ z :=
    funext (c.cellBasis_repr_apply μ z)
  rw [apply_eq_star_dotProduct_toMatrix₂_mulVec (c.cellBasis μ), toMatrix₂_cellSesqForm, hrepr,
    hrepr]

/-- The Hermitian cell form is the bilinear cell form with the coefficients of its first argument
conjugated. -/
theorem cellSesqForm_apply_eq_cellForm (μ : Λ) (x y : c.CellModule μ) :
    c.cellSesqForm μ x y = c.cellForm μ (star x) y := by
  rw [cellSesqForm_apply, cellForm_apply, cellModuleEquiv_star]

/-- **The Hermitian cell form is Hermitian exactly when the Gram matrix has self-adjoint
entries**, that is, since the Gram matrix is symmetric, when it is a Hermitian matrix. -/
theorem isSymm_cellSesqForm_iff (μ : Λ) :
    (c.cellSesqForm μ).IsSymm ↔ ∀ s t, IsSelfAdjoint (c.gramMatrix μ s t) := by
  rw [LinearMap.isSymm_iff_basis (c.cellBasis μ)]
  refine forall_congr' fun s ↦ forall_congr' fun t ↦ ?_
  rw [cellSesqForm_cellBasis, cellSesqForm_cellBasis, ← (c.isSymm_gramMatrix μ).apply s t,
    IsSelfAdjoint]

/-! ### Invariance -/

omit [∀ μ, DecidableEq (M μ)] in
/-- Coordinates of the image of an element under a conjugate-linear ring endomorphism fixing the
cellular basis are the conjugated coordinates. -/
private theorem basis_repr_eq_star {κ : A →+* A}
    (hsmul : ∀ (r : R) (a : A), κ (r • a) = star r • κ a)
    (hbasis : ∀ i, κ (c.basis i) = c.basis i) (a : A) (i : Σ μ, M μ × M μ) :
    c.basis.repr (κ a) i = star (c.basis.repr a i) := by
  induction c.basis.mem_span a using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    classical
    rw [hbasis, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hsmul, hx]

/-- **Cell representations of conjugates.** If a ring endomorphism `κ` of the algebra is
conjugate-linear and fixes every cellular basis vector, then the cell representation of `κ a` is
the entrywise conjugate of that of `a`. -/
theorem cellRep_eq_map_star {κ : A →+* A} (hsmul : ∀ (r : R) (a : A), κ (r • a) = star r • κ a)
    (hbasis : ∀ i, κ (c.basis i) = c.basis i) (μ : Λ) (a : A) :
    c.cellRep μ (κ a) = (c.cellRep μ a).map star := by
  ext u s
  rw [cellRep_apply, Matrix.map_apply, cellRep_apply, ← hbasis ⟨μ, s, s⟩, ← map_mul, hbasis,
    c.basis_repr_eq_star hsmul hbasis]

/-- **Invariance of the Hermitian cell form.** If the cell representation of `b` is the entrywise
conjugate of that of `a`, then `⟨a • x, y⟩ = ⟨x, b* • y⟩`, where `b*` is the anti-involution of
`b`. By `TauCeti.CellularBasis.cellRep_eq_map_star`, `b` can be the image of `a` under any
conjugate-linear ring endomorphism fixing the cellular basis. -/
theorem cellSesqForm_smul_of_cellRep_eq_map_star {μ : Λ} {a b : A}
    (h : c.cellRep μ b = (c.cellRep μ a).map star) (x y : c.CellModule μ) :
    c.cellSesqForm μ (a • x) y = c.cellSesqForm μ x ((c.antiInvolution b).unop • y) := by
  -- In coordinates, invariance is `(ρ(a) x)ᴴ G y = xᴴ G ρ(b*) y`, and `ρ(a)ᴴ = ρ(b)ᵀ`.
  have hG : (c.cellRep μ a)ᴴ * c.gramMatrix μ =
      c.gramMatrix μ * c.cellRep μ (c.antiInvolution b).unop := by
    rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
    simpa using c.cellRep_transpose_mul_gramMatrix (c.antiInvolution b).unop μ
  simp only [cellSesqForm_apply, cellModuleEquiv_smul, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hG]

end TauCeti.CellularBasis
