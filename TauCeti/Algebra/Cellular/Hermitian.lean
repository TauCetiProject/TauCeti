/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.CellModule
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import TauCeti.Algebra.Cellular.Semilinear
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Sesquilinear cell forms of cellular algebras over star rings

Over a commutative star ring `R`, the canonical bilinear form `cellForm` of a cell module of a
cellular algebra has a sesquilinear companion: conjugate the coefficients of the first argument
in the standard cell basis, then apply the cell form. This is the **sesquilinear cell form**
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
  any conjugate-linear ring endomorphism of the algebra fixing the cellular basis: more generally,
  a conjugate-linear ring homomorphism carrying one cellular basis to another conjugates the cell
  representations entrywise (`TauCeti.CellularBasis.cellRep_eq_map_star`). For instance, when the
  cellular basis consists of the diagrams of a diagram algebra whose multiplication structure
  constants are self-adjoint, such as a Temperley–Lieb algebra at a self-adjoint loop value,
  coefficient conjugation is such an endomorphism.

## Main definitions

* `TauCeti.CellularBasis.cellSesqForm`: the sesquilinear cell form of a cell module.

## Main results

* `TauCeti.CellularBasis.toMatrix₂_cellSesqForm`: its matrix in the standard cell basis is the
  Gram matrix.
* `TauCeti.CellularBasis.cellSesqForm_apply_eq_cellForm`: it is the bilinear cell form with the
  first argument conjugated.
* `TauCeti.CellularBasis.isSymm_cellSesqForm_iff`: it is Hermitian if and only if the entries of
  the Gram matrix are self-adjoint.
* `TauCeti.CellularBasis.cellRep_eq_map_star`,
  `TauCeti.CellularBasis.cellSesqForm_smul_of_cellRep_eq_map_star`: invariance under the action
  twisted by a conjugation fixing the cellular basis.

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

/-! ### The sesquilinear cell form -/

/-- The **sesquilinear cell form** of the cell module `W(μ)`: the sesquilinear form,
conjugate-linear in the first argument, whose matrix in the standard cell basis is the Gram matrix
of the cell. It is the bilinear cell form with its first argument conjugated
(`TauCeti.CellularBasis.cellSesqForm_apply_eq_cellForm`). It is Hermitian exactly when the
entries of the Gram matrix are self-adjoint (`TauCeti.CellularBasis.isSymm_cellSesqForm_iff`). -/
noncomputable def cellSesqForm (μ : Λ) : c.CellModule μ →ₗ⋆[R] c.CellModule μ →ₗ[R] R :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd R) (c.cellBasis μ) (c.cellBasis μ) (c.gramMatrix μ)

/-- The matrix of the sesquilinear cell form in the standard cell basis is the Gram matrix, as for
the bilinear cell form (`TauCeti.CellularBasis.toMatrix_cellBasis_cellForm`). -/
@[simp]
theorem toMatrix₂_cellSesqForm (μ : Λ) :
    LinearMap.toMatrix₂ (c.cellBasis μ) (c.cellBasis μ) (c.cellSesqForm μ) = c.gramMatrix μ :=
  LinearMap.toMatrix₂_toLinearMapₛₗ₂ _ _ _

@[simp]
theorem cellSesqForm_cellBasis (μ : Λ) (s t : M μ) :
    c.cellSesqForm μ (c.cellBasis μ s) (c.cellBasis μ t) = c.gramMatrix μ s t :=
  Matrix.toLinearMapₛₗ₂_apply_basis _ _ _ _ _

/-- The sesquilinear cell form in coordinates: `⟨x, y⟩ = star x ⬝ᵥ (G *ᵥ y)` for the Gram matrix
`G`. -/
theorem cellSesqForm_apply (μ : Λ) (x y : c.CellModule μ) :
    c.cellSesqForm μ x y =
      star (c.cellModuleEquiv μ x) ⬝ᵥ (c.gramMatrix μ *ᵥ c.cellModuleEquiv μ y) := by
  have hrepr (z : c.CellModule μ) : ⇑((c.cellBasis μ).repr z) = c.cellModuleEquiv μ z :=
    funext (c.cellBasis_repr_apply μ z)
  rw [apply_eq_star_dotProduct_toMatrix₂_mulVec (c.cellBasis μ), toMatrix₂_cellSesqForm, hrepr,
    hrepr]

/-- The sesquilinear cell form is the bilinear cell form with the coefficients of its first argument
conjugated. -/
theorem cellSesqForm_apply_eq_cellForm (μ : Λ) (x y : c.CellModule μ) :
    c.cellSesqForm μ x y = c.cellForm μ (star x) y := by
  rw [cellSesqForm_apply, cellForm_apply, cellModuleEquiv_star]

/-- **The sesquilinear cell form is Hermitian exactly when the Gram matrix has self-adjoint
entries**, that is, since the Gram matrix is symmetric, when it is a Hermitian matrix. -/
theorem isSymm_cellSesqForm_iff (μ : Λ) :
    (c.cellSesqForm μ).IsSymm ↔ ∀ s t, IsSelfAdjoint (c.gramMatrix μ s t) := by
  rw [LinearMap.isSymm_iff_basis (c.cellBasis μ)]
  refine forall_congr' fun s ↦ forall_congr' fun t ↦ ?_
  rw [cellSesqForm_cellBasis, cellSesqForm_cellBasis, ← (c.isSymm_gramMatrix μ).apply s t,
    IsSelfAdjoint]

/-- The right radical of the sesquilinear form is the usual cell radical. -/
theorem mem_cellRadical_iff_cellSesqForm (μ : Λ) (y : c.CellModule μ) :
    y ∈ c.cellRadical μ ↔ ∀ x, c.cellSesqForm μ x y = 0 := by
  rw [mem_cellRadical]
  simp_rw [cellSesqForm_apply_eq_cellForm, (c.isSymm_cellForm μ).eq y]
  exact star_involutive.surjective.forall

/-- The sesquilinear cell form is nondegenerate exactly when the cell radical is zero,
even when the Gram entries are not self-adjoint. -/
theorem nondegenerate_cellSesqForm_iff_cellRadical_eq_bot (μ : Λ) :
    (c.cellSesqForm μ).Nondegenerate ↔ c.cellRadical μ = ⊥ := by
  rw [← c.nondegenerate_cellForm_iff_cellRadical_eq_bot μ]
  simp only [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight,
    cellSesqForm_apply_eq_cellForm]
  refine and_congr ?_ (forall_congr' fun y ↦ ?_)
  · conv_rhs => rw [star_involutive.surjective.forall]
    simp
  · rw [← star_involutive.surjective.forall (p := fun x ↦ c.cellForm μ x y = 0)]

/-! ### Invariance -/

/-- **Cell representations of conjugates.** If a ring homomorphism `κ` from `A` to an algebra `B`
with a cellular basis `d` on the same cells is conjugate-linear and carries every vector of the
cellular basis `c` to the corresponding vector of `d`, then the cell representation of `κ a` for
`d` is the entrywise conjugate of that of `a` for `c`. For `d = c`, `κ` is a conjugation of `A`
fixing the cellular basis. -/
theorem cellRep_eq_map_star {B : Type*} [Ring B] [Algebra R B] {d : CellularBasis R B M}
    {κ : A →+* B} (hsmul : ∀ (r : R) (a : A), κ (r • a) = star r • κ a)
    (hbasis : ∀ i, κ (c.basis i) = d.basis i) (μ : Λ) (a : A) :
    d.cellRep μ (κ a) = (c.cellRep μ a).map star :=
  c.cellRep_eq_map d (starRingEnd R) κ hsmul hbasis μ a

section Conjugation

variable (μ : Λ) (κ : A →+* A) (hs : ∀ (r : R) a, κ (r • a) = star r • κ a)
  (hb : ∀ i, κ (c.basis i) = c.basis i)

include hs hb

/-- A conjugate-linear ring endomorphism fixing the cellular basis forces every Gram
entry to be self-adjoint. -/
theorem isSelfAdjoint_gramMatrix (s t : M μ) : IsSelfAdjoint (c.gramMatrix μ s t) := by
  have h := c.gramMatrix_eq_map c (starRingEnd R) κ hs hb μ
  simpa only [Matrix.map_apply, starRingEnd_apply, isSelfAdjoint_iff] using
    congrArg (fun G ↦ G s t) h.symm

end Conjugation

/-- Coordinate conjugation intertwines two actions whose cell representations are
entrywise conjugate. -/
theorem star_smul_of_cellRep_eq_map_star {μ : Λ} {a b : A}
    (h : c.cellRep μ b = (c.cellRep μ a).map star) (x : c.CellModule μ) :
    star (a • x) = b • star x := by
  apply (c.cellModuleEquiv μ).injective
  rw [cellModuleEquiv_star, cellModuleEquiv_smul, cellModuleEquiv_smul, cellModuleEquiv_star, h]
  exact funext ((starRingEnd R).map_mulVec _ _)

/-- **Invariance of the sesquilinear cell form.** If the cell representation of `b` is the
entrywise conjugate of that of `a`, then `⟨a • x, y⟩ = ⟨x, b* • y⟩`, where `b*` is the
anti-involution of `b`. By `TauCeti.CellularBasis.cellRep_eq_map_star`, `b` can be the image of
`a` under any conjugate-linear ring endomorphism fixing the cellular basis. -/
theorem cellSesqForm_smul_of_cellRep_eq_map_star {μ : Λ} {a b : A}
    (h : c.cellRep μ b = (c.cellRep μ a).map star) (x y : c.CellModule μ) :
    c.cellSesqForm μ (a • x) y = c.cellSesqForm μ x ((c.antiInvolution b).unop • y) := by
  -- In coordinates, invariance is `(ρ(a) x)ᴴ G y = xᴴ G ρ(b*) y`, and `ρ(a)ᴴ = ρ(b)ᵀ`.
  have hG : (c.cellRep μ a)ᴴ * c.gramMatrix μ =
      c.gramMatrix μ * c.cellRep μ (c.antiInvolution b).unop := by
    rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
    simpa using c.cellRep_transpose_mul_gramMatrix (c.antiInvolution b).unop μ
  simpa only [cellSesqForm_apply, cellModuleEquiv_smul] using
    Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq hG (c.cellModuleEquiv μ x)
      (c.cellModuleEquiv μ y)

end TauCeti.CellularBasis
