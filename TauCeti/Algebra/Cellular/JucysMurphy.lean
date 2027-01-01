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
* `TauCeti.CellularBasis.IsJucysMurphyFamily.seminormalBasis`: the seminormal basis of a cell
  module, as a `Module.Basis`.

## Main results

* `TauCeti.CellularBasis.IsJucysMurphyFamily.cellRep_apply_of_not_le`,
  `TauCeti.CellularBasis.IsJucysMurphyFamily.cellRep_apply_self`: the cell representation of a
  Jucys–Murphy element is triangular with the contents on the diagonal.
* `TauCeti.CellularBasis.IsJucysMurphyFamily.triangularEigenvector_apply_self`,
  `TauCeti.CellularBasis.IsJucysMurphyFamily.triangularEigenvector_apply_of_not_le`: the seminormal
  basis is unitriangular with respect to the standard basis of the cell module.
* `TauCeti.CellularBasis.IsJucysMurphyFamily.cellRep_mulVec_triangularEigenvector`: the seminormal
  basis vectors are joint eigenvectors, with the contents as eigenvalues.
* `TauCeti.CellularBasis.IsJucysMurphyFamily.eq_triangularEigenvector`: the seminormal basis vector
  at `t` is the only unitriangular joint eigenvector with the contents of `t` as eigenvalues.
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
  simp [Finsupp.single_apply]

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

/-- The cell representations of a family of Jucys–Murphy elements are lower triangular, in the
form taken by the triangular-matrix lemmas. -/
private theorem cellRep_triangular (h : c.IsJucysMurphyFamily L content) (μ : Λ) :
    ∀ i (s r : M μ), ¬ r ≤ s → c.cellRep μ (L i) s r = 0 :=
  fun i _ _ hrs ↦ h.cellRep_apply_of_not_le i hrs

/-- Contents separating `t` from other elements of `M μ` by units separate them through the
diagonal entries of the cell representations. -/
private theorem cellRep_sep (h : c.IsJucysMurphyFamily L content) {μ : Λ} {t : M μ}
    {P : M μ → Prop} (hsep : ∀ u, P u → ∃ i, IsUnit (content μ t i - content μ u i)) :
    ∀ u, P u → ∃ i, IsUnit (c.cellRep μ (L i) t t - c.cellRep μ (L i) u u) := by
  simpa [h.cellRep_apply_self] using hsep

/-- The seminormal basis vector at `t` has coordinate `1` at `t`, provided the contents separate
`t` from the larger elements of `M μ` by units. -/
theorem triangularEigenvector_apply_self (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    {t : M μ} (hsep : ∀ u, t < u → ∃ i, IsUnit (content μ t i - content μ u i)) :
    triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t t = 1 :=
  TauCeti.triangularEigenvector_apply_self (h.cellRep_triangular μ)
    (fun i j ↦ (h.commute i j).map _) (h.cellRep_sep hsep)

/-- The seminormal basis vector at `t` is supported on the elements `s ≥ t`, provided the contents
separate `t` from the larger elements of `M μ` by units. -/
theorem triangularEigenvector_apply_of_not_le (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    {t : M μ} (hsep : ∀ u, t < u → ∃ i, IsUnit (content μ t i - content μ u i)) {s : M μ}
    (hts : ¬ t ≤ s) : triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t s = 0 :=
  TauCeti.triangularEigenvector_apply_of_not_le (h.cellRep_triangular μ)
    (fun i j ↦ (h.commute i j).map _) (h.cellRep_sep hsep) hts

/-- The seminormal basis vector at `t` is a joint eigenvector of the Jucys–Murphy elements, with
the contents of `t` as eigenvalues, provided the contents separate `t` from the larger elements of
`M μ` by units. -/
theorem cellRep_mulVec_triangularEigenvector (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    {t : M μ} (hsep : ∀ u, t < u → ∃ i, IsUnit (content μ t i - content μ u i)) (i : ι) :
    c.cellRep μ (L i) *ᵥ triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t =
      content μ t i • triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t := by
  rw [mulVec_triangularEigenvector (h.cellRep_triangular μ)
    (fun i j ↦ (h.commute i j).map _) (h.cellRep_sep hsep), h.cellRep_apply_self]

/-- The **seminormal basis** of the cell module `W(μ)`: the basis of `M μ → R` whose vector at `t`
is the unitriangular joint eigenvector `triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t`
(`TauCeti.CellularBasis.IsJucysMurphyFamily.seminormalBasis_apply`), provided the contents
separate comparable elements of `M μ` by units. -/
noncomputable def seminormalBasis (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s < u → ∃ i, IsUnit (content μ s i - content μ u i)) :
    Module.Basis (M μ) R (M μ → R) :=
  triangularEigenbasis (h.cellRep_triangular μ) (fun i j ↦ (h.commute i j).map _)
    fun s ↦ h.cellRep_sep (hsep s)

/-- The vector at `t` of the seminormal basis is the unitriangular joint eigenvector at `t`. -/
@[simp]
theorem seminormalBasis_apply (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s < u → ∃ i, IsUnit (content μ s i - content μ u i)) (t : M μ) :
    h.seminormalBasis hsep t = triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t :=
  triangularEigenbasis_apply _ _ _ t

/-- **Uniqueness of the seminormal basis**: a vector of the cell module with coordinate `1` at `t`,
supported on the elements `s ≥ t`, on which each Jucys–Murphy element `L i` acts by
`content μ t i`, is the unitriangular joint eigenvector at `t`, provided the contents separate `t`
from the larger elements of `M μ` by regular elements. When they separate it by units, this is the
seminormal basis vector at `t`. -/
theorem eq_triangularEigenvector (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    {t : M μ} (hsep : ∀ u, t < u → ∃ i, IsLeftRegular (content μ t i - content μ u i))
    {v : M μ → R} (hvt : v t = 1) (hv : ∀ s, ¬ t ≤ s → v s = 0)
    (hve : ∀ i, c.cellRep μ (L i) *ᵥ v = content μ t i • v) :
    v = triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t :=
  TauCeti.eq_triangularEigenvector (h.cellRep_triangular μ)
    (by simpa only [h.cellRep_apply_self] using hsep) hvt hv
    (by simpa [h.cellRep_apply_self] using hve)

/-- The seminormal basis of a cell module is orthogonal for the cell form, provided the contents
separate the elements of `M μ` by units. -/
theorem triangularEigenvector_dotProduct_gramMatrix_mulVec_eq_zero
    (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s ≠ u → ∃ i, IsUnit (content μ s i - content μ u i)) {s t : M μ}
    (hst : s ≠ t) :
    triangularEigenvector (fun i ↦ c.cellRep μ (L i)) s ⬝ᵥ
      (c.gramMatrix μ *ᵥ triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t) = 0 :=
  TauCeti.triangularEigenvector_dotProduct_mulVec_eq_zero
    (h.cellRep_triangular μ) (fun i j ↦ (h.commute i j).map _)
    (fun s ↦ h.cellRep_sep (hsep s)) (h.cellRep_transpose_mul_gramMatrix · μ) hst

/-- **Mathas's Gram determinant formula**: if the contents of a family of Jucys–Murphy elements
separate the elements of `M μ` by units, then the Gram determinant of the cell `μ` is the product,
over `t : M μ`, of the values `γ_t` of the cell form on the seminormal basis vectors. -/
theorem det_gramMatrix_eq_prod (h : c.IsJucysMurphyFamily L content) {μ : Λ}
    (hsep : ∀ s u : M μ, s ≠ u → ∃ i, IsUnit (content μ s i - content μ u i)) :
    (c.gramMatrix μ).det = ∏ t, triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t ⬝ᵥ
      (c.gramMatrix μ *ᵥ triangularEigenvector (fun i ↦ c.cellRep μ (L i)) t) :=
  det_eq_prod_triangularEigenvector_dotProduct_mulVec
    (h.cellRep_triangular μ) (fun i j ↦ (h.commute i j).map _)
    (fun s ↦ h.cellRep_sep (hsep s)) (h.cellRep_transpose_mul_gramMatrix · μ)

end IsJucysMurphyFamily

/-- A commuting family fixed by the anti-involution is a Jucys–Murphy family exactly when
its cell matrices agree with the prescribed diagonal outside the strict lower part.
In particular the triangularity test includes incomparable pairs of indices. -/
theorem isJucysMurphyFamily_iff [∀ μ, DecidableEq (M μ)] {c : CellularBasis R A M}
    {L : ι → A} {content : ∀ μ, M μ → ι → R} :
    c.IsJucysMurphyFamily L content ↔
      (∀ i j, Commute (L i) (L j)) ∧ (∀ i, (c.antiInvolution (L i)).unop = L i) ∧
      ∀ i μ (u s : M μ), ¬ s < u →
        c.cellRep μ (L i) u s = if u = s then content μ s i else 0 := by
  constructor
  · intro h
    refine ⟨h.commute, h.unop_antiInvolution, fun i μ u s hsu ↦ ?_⟩
    split
    · subst u
      exact h.cellRep_apply_self i μ s
    · next hne => exact h.cellRep_apply_of_not_le i fun hle ↦ hsu (lt_of_le_of_ne hle (Ne.symm hne))
  · rintro ⟨hc, ha, ht⟩
    refine ⟨hc, ha, fun i μ s t ↦ ?_⟩
    refine ⟨fun u ↦ c.cellRep μ (L i) u s - if u = s then content μ s i else 0,
      fun u hsu ↦ sub_eq_zero.mpr (ht i μ u s hsu), ?_⟩
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_sub_cancel]
    exact c.mul_basis_sub_sum_mem (L i) μ s t

end CellularBasis

end TauCeti
