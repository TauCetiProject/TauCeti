/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.CellModule
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-!
# Sesquilinear forms on cell modules

Over a commutative star ring, conjugating the coordinates of the first argument in the
standard cell basis turns the bilinear cell form into a sesquilinear form. Its Gram matrix
is unchanged. In particular the cell radical still detects degeneracy, whereas Hermitian
symmetry requires the Gram entries to be self-adjoint. This occurs for instance for the
half-diagram basis of a Temperley–Lieb algebra with real loop value.
-/

public section

namespace TauCeti.CellularBasis

variable {R A Λ : Type*} [CommRing R] [StarRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : CellularBasis R A M) (μ : Λ)

omit [∀ μ, DecidableEq (M μ)] in
/-- Coordinate conjugation in the standard cell basis acts entrywise on the cell module. -/
@[simp]
theorem cellModuleEquiv_coordConj (x : c.CellModule μ) :
    c.cellModuleEquiv μ ((c.cellBasis μ).coordConj x) = starRingEnd R ∘ c.cellModuleEquiv μ x := by
  ext i
  rw [Function.comp_apply, starRingEnd_apply, ← c.cellBasis_repr_apply,
    ← c.cellBasis_repr_apply, Module.Basis.repr_coordConj]

/-- The cell form with the coordinates of its first argument conjugated in the cell basis. -/
noncomputable def cellSesqForm : c.CellModule μ →ₗ⋆[R] c.CellModule μ →ₗ[R] R :=
  LinearMap.comp (c.cellForm μ) (c.cellBasis μ).coordConj.toLinearMap

/-- Evaluation in terms of the bilinear cell form. -/
theorem cellSesqForm_apply (x y : c.CellModule μ) :
    c.cellSesqForm μ x y = c.cellForm μ ((c.cellBasis μ).coordConj x) y :=
  (rfl)

/-- The sesquilinear cell form agrees with the bilinear form on basis vectors. -/
@[simp]
theorem cellSesqForm_cellBasis (s t : M μ) :
    c.cellSesqForm μ (c.cellBasis μ s) (c.cellBasis μ t) = c.gramMatrix μ s t := by
  simp [cellSesqForm_apply]

/-- The sesquilinear and bilinear cell forms have the same Gram matrix. -/
@[simp]
theorem toMatrix₂_cellBasis_cellSesqForm :
    LinearMap.toMatrix₂ (c.cellBasis μ) (c.cellBasis μ) (c.cellSesqForm μ) = c.gramMatrix μ := by
  ext
  simp

/-- Hermitian symmetry of the sesquilinear cell form is equivalent to self-adjointness of
all Gram entries, since the bilinear cell form is symmetric. -/
theorem isSymm_cellSesqForm_iff :
    (c.cellSesqForm μ).IsSymm ↔ ∀ s t, IsSelfAdjoint (c.gramMatrix μ s t) := by
  rw [LinearMap.isSymm_iff_basis (c.cellBasis μ)]
  simp only [cellSesqForm_cellBasis, IsSelfAdjoint]
  exact forall_congr' fun s ↦ forall_congr' fun t ↦ by rw [(c.isSymm_gramMatrix μ).apply s t]

/-- The right radical of the sesquilinear form is the usual cell radical. -/
theorem mem_cellRadical_iff_cellSesqForm (y : c.CellModule μ) :
    y ∈ c.cellRadical μ ↔ ∀ x, c.cellSesqForm μ x y = 0 := by
  rw [mem_cellRadical]
  simp_rw [cellSesqForm_apply, (c.isSymm_cellForm μ).eq y]
  exact (c.cellBasis μ).coordConj.surjective.forall

/-- Conjugating the first variable preserves nondegeneracy, even for a Gram matrix
whose entries are not self-adjoint. -/
theorem nondegenerate_cellSesqForm_iff_cellRadical_eq_bot :
    (c.cellSesqForm μ).Nondegenerate ↔ c.cellRadical μ = ⊥ := by
  rw [← c.nondegenerate_cellForm_iff_cellRadical_eq_bot μ]
  simp only [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight,
    cellSesqForm_apply]
  refine and_congr ?_ (forall_congr' fun y ↦ ?_)
  · conv_rhs => rw [(c.cellBasis μ).coordConj.surjective.forall]
    simp
  · rw [← (c.cellBasis μ).coordConj.surjective.forall (p := fun x ↦ c.cellForm μ x y = 0)]

end TauCeti.CellularBasis
