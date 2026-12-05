/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular.Eigenvector

/-!
# Jucys–Murphy elements of cellular algebras and Gram determinants

Let `c` be a cellular basis of an `R`-algebra `A`, with cells `μ` and index sets `M μ`, each
`M μ` carrying a partial order. Following Mathas, a family `L i` of elements of `A` is a family of
**Jucys–Murphy elements** for `c`, with contents `content μ s i`, when the `L i` commute, are fixed
by the anti-involution, and act triangularly on the cellular basis: modulo the cells strictly
below `μ`,

`L i * C μ s t ≡ content μ s i • C μ s t + ∑ (s < u), r u • C μ u t`.

For Murphy's cellular basis of a type-A Hecke algebra, the additive Jucys–Murphy elements form
such a family, with the quantum integers of the contents of the tableaux as contents and the
dominance order on standard tableaux (Mathas, Example 2.15).

The cell representation of each `L i` is then triangular on the standard basis of the cell module
`W(μ)`, with diagonal entries the contents, and the Gram matrix of the cell form is invariant under
it. When the contents separate the elements of `M μ` by units, the cell module therefore has a
unitriangular basis of joint eigenvectors of the `L i`, its **seminormal basis**
`TauCeti.triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t`, on which `L i` acts by
`content μ t i`. The seminormal basis is orthogonal for the cell form, and the Gram determinant of
the cell `μ` is the product of the values `γ_t` of the cell form on its vectors
(`TauCeti.CellularBasis.IsJucysMurphyFamily.det_gramMatrix_eq_prod`). Only the separation of the
contents inside the cell `μ` is needed; no separation across cells, and no field, is assumed.

## Main definitions

* `TauCeti.CellularBasis.IsJucysMurphyFamily c L content`: the elements `L i` are a family of
  Jucys–Murphy elements of the cellular basis `c` with contents `content`.

## Main results

* `TauCeti.CellularBasis.IsJucysMurphyFamily.cellRep_apply_of_not_le`,
  `TauCeti.CellularBasis.IsJucysMurphyFamily.cellRep_apply_self`: the cell representation of a
  Jucys–Murphy element is triangular with the contents on the diagonal.
* `TauCeti.CellularBasis.IsJucysMurphyFamily.cellRep_mulVec_triangularEigenvector`: the seminormal
  basis vectors are joint eigenvectors, with the contents as eigenvalues.
* `IsJucysMurphyFamily.triangularEigenvector_dotProduct_gramMatrix_mulVec_eq_zero`: the
  seminormal basis is orthogonal for the cell form.
* `TauCeti.CellularBasis.IsJucysMurphyFamily.det_gramMatrix_eq_prod`: the Gram determinant is the
  product of the values of the cell form on the seminormal basis.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine Angew. Math.
  619 (2008), 141–173, Sections 2 and 3.
-/

public section

open Matrix

namespace TauCeti

namespace CellularBasis

variable {R A Λ ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, PartialOrder (M μ)]

/-- The elements `L i` form a **family of Jucys–Murphy elements** of the cellular basis `c`, with
contents `content μ s i`, in the sense of Mathas: they commute, they are fixed by the
anti-involution, and modulo the cells strictly below `μ`,
`L i * C μ s t ≡ content μ s i • C μ s t + ∑ (s < u), r u • C μ u t`. -/
structure IsJucysMurphyFamily (c : CellularBasis R A M) (L : ι → A)
    (content : ∀ μ, M μ → ι → R) : Prop where
  /-- The Jucys–Murphy elements commute. -/
  commute (i j : ι) : Commute (L i) (L j)
  /-- The Jucys–Murphy elements are fixed by the anti-involution. -/
  unop_antiInvolution (i : ι) : (c.antiInvolution (L i)).unop = L i
  /-- A Jucys–Murphy element acts triangularly on the cellular basis, with diagonal coefficient
  the content, modulo the cells strictly below. -/
  exists_mul_basis_sub_mem (i : ι) (μ : Λ) (s t : M μ) : ∃ r : M μ → R,
    (∀ u, ¬ s < u → r u = 0) ∧
      L i * c.basis ⟨μ, s, t⟩ - (content μ s i • c.basis ⟨μ, s, t⟩ + ∑ u, r u • c.basis ⟨μ, u, t⟩) ∈
        c.lowerSpan μ

namespace IsJucysMurphyFamily

variable [∀ μ, DecidableEq (M μ)] {c : CellularBasis R A M} {L : ι → A}
  {content : ∀ μ, M μ → ι → R}

/-- The entries of the cell representation of a Jucys–Murphy element: its coefficient at `(u, s)`
is the content of `s` when `u = s`, plus a coefficient that vanishes unless `s < u`. -/
private theorem cellRep_apply_eq_ite_add (h : c.IsJucysMurphyFamily L content) (i : ι) (μ : Λ)
    (u s : M μ) :
    ∃ r : M μ → R, (∀ u, ¬ s < u → r u = 0) ∧
      c.cellRep μ (L i) u s = (if u = s then content μ s i else 0) + r u := by
  obtain ⟨r, hr, hmem⟩ := h.exists_mul_basis_sub_mem i μ s s
  refine ⟨r, hr, ?_⟩
  rw [CellularBasis.cellRep_apply, c.repr_eq_of_sub_mem_lowerSpan hmem u s]
  classical
  simp [Finsupp.single_apply, eq_comm]

/-- The cell representation of a Jucys–Murphy element is lower triangular: its entry `(u, s)`
vanishes unless `s ≤ u`. -/
theorem cellRep_apply_of_not_le (h : c.IsJucysMurphyFamily L content) (i : ι) {μ : Λ}
    {s u : M μ} (hsu : ¬ s ≤ u) : c.cellRep μ (L i) u s = 0 := by
  obtain ⟨r, hr, he⟩ := h.cellRep_apply_eq_ite_add i μ u s
  have hus : u ≠ s := fun hus ↦ hsu hus.ge
  simp [he, hus, hr u fun hsu' ↦ hsu hsu'.le]

/-- The diagonal entries of the cell representation of a Jucys–Murphy element are the contents. -/
theorem cellRep_apply_self (h : c.IsJucysMurphyFamily L content) (i : ι) (μ : Λ) (s : M μ) :
    c.cellRep μ (L i) s s = content μ s i := by
  obtain ⟨r, hr, he⟩ := h.cellRep_apply_eq_ite_add i μ s s
  simp [he, hr s (lt_irrefl s)]

/-- The Gram matrix of a cell is invariant under the cell representations of the Jucys–Murphy
elements. -/
theorem cellRep_transpose_mul_gramMatrix (h : c.IsJucysMurphyFamily L content) (i : ι) (μ : Λ) :
    (c.cellRep μ (L i))ᵀ * c.gramMatrix μ = c.gramMatrix μ * c.cellRep μ (L i) := by
  simpa [h.unop_antiInvolution i] using c.cellRep_transpose_mul_gramMatrix (L i) μ

/-- The seminormal basis vectors of a cell module are joint eigenvectors of the Jucys–Murphy
elements, with the contents as eigenvalues, provided the contents separate comparable elements of
`M μ` by units. -/
theorem cellRep_mulVec_triangularEigenvector (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s < u → ∃ i, IsUnit (content μ s i - content μ u i)) (i : ι) (t : M μ) :
    c.cellRep μ (L i) *ᵥ triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t =
      content μ t i • triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t := by
  rw [mulVec_triangularEigenvector (fun i s r hrs ↦ h.cellRep_apply_of_not_le i hrs)
    (fun i j ↦ (h.commute i j).map _) (by simpa [h.cellRep_apply_self] using hsep),
    h.cellRep_apply_self]

/-- The seminormal basis of a cell module is orthogonal for the cell form, provided the contents
separate the elements of `M μ` by units. -/
theorem triangularEigenvector_dotProduct_gramMatrix_mulVec_eq_zero
    (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s ≠ u → ∃ i, IsUnit (content μ s i - content μ u i)) {s t : M μ}
    (hst : s ≠ t) :
    triangularEigenvector (fun i ↦ c.cellRep μ (L i)) s ⬝ᵥ
      (c.gramMatrix μ *ᵥ triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t) = 0 :=
  TauCeti.triangularEigenvector_dotProduct_mulVec_eq_zero
    (fun i s r hrs ↦ h.cellRep_apply_of_not_le i hrs) (fun i j ↦ (h.commute i j).map _)
    (by simpa [h.cellRep_apply_self] using hsep) (h.cellRep_transpose_mul_gramMatrix · μ) hst

/-- **Mathas's Gram determinant formula**: if the contents of a family of Jucys–Murphy elements
separate the elements of `M μ` by units, then the Gram determinant of the cell `μ` is the product,
over `t : M μ`, of the values `γ_t` of the cell form on the seminormal basis vectors. -/
theorem det_gramMatrix_eq_prod (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s ≠ u → ∃ i, IsUnit (content μ s i - content μ u i)) :
    (c.gramMatrix μ).det = ∏ t, triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t ⬝ᵥ
      (c.gramMatrix μ *ᵥ triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t) :=
  det_eq_prod_triangularEigenvector_dotProduct_mulVec
    (fun i s r hrs ↦ h.cellRep_apply_of_not_le i hrs) (fun i j ↦ (h.commute i j).map _)
    (by simpa [h.cellRep_apply_self] using hsep) (h.cellRep_transpose_mul_gramMatrix · μ)

end IsJucysMurphyFamily

end CellularBasis

end TauCeti
