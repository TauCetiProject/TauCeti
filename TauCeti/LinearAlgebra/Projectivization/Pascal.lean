/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.LinearAlgebra.Projectivization.Conic.Basic
public import TauCeti.LinearAlgebra.Projectivization.Constructions
public import TauCeti.LinearAlgebra.Projectivization.GeneralPosition
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.Projectivization.Conic.Points

/-!
# Pascal's theorem and the Braikenridge-Maclaurin theorem

Let `K` be a field and `p 0, ..., p 5` a hexagon of the projective plane `ℙ K (Fin 3 → K)` with
`p i ≠ p (i + 1)` for every `i`, whose three pairs of opposite sides lie on distinct lines. The
six vertices lie on a conic, the zero set of some nonzero quadratic form on `K³`, exactly when
the three meets of opposite sides are collinear. The forward direction is Pascal's theorem, the
converse is the Braikenridge-Maclaurin theorem. The statement holds over every field, also in
characteristic two. The conic can be degenerate, for example a union of two lines.

The proof rests on a polynomial identity over every commutative ring: the determinant with rows
the double cross products `(u₀ × u₁) × (u₃ × u₄)`, `(u₁ × u₂) × (u₄ × u₅)`, `(u₂ × u₃) × (u₅ × u₀)`
equals the determinant of the conic matrix of `u₀, ..., u₅` (`TauCeti.conicMatrix`). When the
endpoints of each side are distinct and the two lines of each pair of opposite sides are distinct,
these double cross products represent the three meets of opposite sides
(`Projectivization.cross_cross_eq_mk`).

## Main statements

* `Matrix.det_of_smul_sub_smul`: the determinant with rows `α • p - β • q`, `γ • q - δ • r`,
  `ε • r - ζ • s`, expanded into four products.
* `TauCeti.det_cross_cross_eq_det_conicMatrix`: the determinant identity.
* `Projectivization.exists_quadraticForm_iff_isCollinear`: Pascal's theorem and its converse.
* `Projectivization.IsGeneralPosition.exists_quadraticForm_iff_isCollinear`: the same for a hexagon
  in general position, without further hypotheses.
* `Projectivization.isCollinear_meets_of_isCollinear`: if the vertices lie alternately on two lines,
  the meets are collinear. This is Pappus' theorem as a case of Pascal's theorem.

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem VII.24 (Pascal) and
  Theorem VII.26 (the converse), pp. 169-171, for a nonsingular conic over a field with `2 ≠ 0`.
* J. Bald, *Pascal's hexagon theorem over an arbitrary field, formalised in Lean 4*, preprint,
  Zenodo, 2026, doi:10.5281/zenodo.23020861. Its proof rests on the same identity as
  `TauCeti.det_cross_cross_eq_det_conicMatrix`: the triple product of the three Pascal points
  is, up to sign, the `6 × 6` determinant of the quadratic monomials at the six vertices. It
  proves the direction of `Projectivization.exists_quadraticForm_iff_isCollinear` from six points
  on a conic to collinear Pascal points, and assumes that consecutive vertices are distinct and
  that opposite sides are distinct. This file assumes that consecutive vertices are distinct and
  that no four vertices of a pair of opposite sides are collinear.
-/
public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The determinant with rows `α • p - β • q`, `γ • q - δ • r`, `ε • r - ζ • s`, expanded by
multilinearity: the terms with a repeated row vanish. -/
theorem det_of_smul_sub_smul (p q r s : Fin 3 → R) (α β γ δ ε ζ : R) :
    det (of ![α • p - β • q, γ • q - δ • r, ε • r - ζ • s]) =
      α * γ * ε * det (of ![p, q, r]) - α * γ * ζ * det (of ![p, q, s])
        + α * δ * ζ * det (of ![p, r, s]) - β * δ * ζ * det (of ![q, r, s]) := by
  simp only [det_fin_three, of_apply, cons_val', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cons_val_fin_one, cons_val_zero, cons_val_one, cons_val]
  ring

end Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The determinant with rows the double cross products `(u₀ × u₁) × (u₃ × u₄)`,
`(u₁ × u₂) × (u₄ × u₅)` and `(u₂ × u₃) × (u₅ × u₀)` equals the determinant of the conic matrix
of `u₀, ..., u₅`. Under the hypotheses of `Projectivization.cross_cross_eq_mk`, these products
represent the three meets of opposite sides of the hexagon. -/
theorem det_cross_cross_eq_det_conicMatrix (u : Fin 6 → Fin 3 → R) :
    det (of ![(u 0 ⨯₃ u 1) ⨯₃ (u 3 ⨯₃ u 4), (u 1 ⨯₃ u 2) ⨯₃ (u 4 ⨯₃ u 5),
      (u 2 ⨯₃ u 3) ⨯₃ (u 5 ⨯₃ u 0)]) = det (conicMatrix u) := by
  rw [cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul',
    cross_cross_eq_smul_sub_smul', det_of_smul_sub_smul]
  simp only [vec3_dotProduct, cross_apply, det_succ_row_zero, Fin.sum_univ_succ, conicMatrix_apply,
    submatrix_apply, of_apply, Fin.succAbove, det_unique, Finset.univ_unique, Finset.sum_singleton]
  norm_num
  ring

end TauCeti

namespace Projectivization

open TauCeti

section Field

variable {K : Type*} [Field K]

variable [DecidableEq K]

/-- **Pascal's theorem** and its converse, the **Braikenridge-Maclaurin theorem**: for a
hexagon `p 0, ..., p 5` of `ℙ K (Fin 3 → K)` whose consecutive vertices are distinct and whose
three pairs of opposite sides lie on distinct lines, the six vertices lie on the zero set of a
nonzero quadratic form exactly when the three meets of opposite sides are collinear. -/
theorem exists_quadraticForm_iff_isCollinear (p : Fin 6 → ℙ K (Fin 3 → K))
    (hp : ∀ i, p i ≠ p (i + 1))
    (h₀ : ¬ IsCollinear {p 0, p 1, p 3, p 4}) (h₁ : ¬ IsCollinear {p 1, p 2, p 4, p 5})
    (h₂ : ¬ IsCollinear {p 2, p 3, p 5, p 0}) :
    (∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0) ↔
      IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
        cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
        cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  have h01 : p 0 ≠ p 1 := by simpa using hp 0
  have h12 : p 1 ≠ p 2 := by simpa using hp 1
  have h23 : p 2 ≠ p 3 := by simpa using hp 2
  have h34 : p 3 ≠ p 4 := by simpa using hp 3
  have h45 : p 4 ≠ p 5 := by simpa using hp 4
  have h50 : p 5 ≠ p 0 := by simpa using hp 5
  rw [cross_cross_eq_mk h01 h34 h₀, cross_cross_eq_mk h12 h45 h₁,
    cross_cross_eq_mk h23 h50 h₂, isCollinear_mk_iff_det_eq_zero,
    det_cross_cross_eq_det_conicMatrix (fun i => (p i).rep)]
  exact exists_quadraticForm_ne_zero_iff_det_conicMatrix_eq_zero _

/-- For a hexagon in general position, the six vertices lie on a conic exactly when the meets of
opposite sides are collinear. -/
theorem IsGeneralPosition.exists_quadraticForm_iff_isCollinear
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : IsGeneralPosition p) :
    (∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0) ↔
      IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
        cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
        cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  obtain ⟨hinj, h₃⟩ := (isGeneralPosition_iff_of_rank_eq_three (by simp)).1 hp
  have hsub {i j k l : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬ IsCollinear {p i, p j, p k, p l} := fun h =>
    h₃ i j k hij hik hjk (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h)
  exact Projectivization.exists_quadraticForm_iff_isCollinear p
    (fun i => hinj.ne (by decide +revert)) (hsub (by decide) (by decide) (by decide))
    (hsub (by decide) (by decide) (by decide)) (hsub (by decide) (by decide) (by decide))

/-- Pappus' theorem as a case of Pascal's theorem: if the vertices of a hexagon lie alternately on
two lines, consecutive vertices are distinct and opposite sides lie on distinct lines, then the
meets of opposite sides are collinear. For arbitrary intersection points and a space of any
dimension see `Projectivization.isPappian`. -/
theorem isCollinear_meets_of_isCollinear {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : ∀ i, p i ≠ p (i + 1))
    (h₀ : ¬ IsCollinear {p 0, p 1, p 3, p 4}) (h₁ : ¬ IsCollinear {p 1, p 2, p 4, p 5})
    (h₂ : ¬ IsCollinear {p 2, p 3, p 5, p 0})
    (heven : IsCollinear {p 0, p 2, p 4}) (hodd : IsCollinear {p 1, p 3, p 5}) :
    IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
      cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
      cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  obtain ⟨Q, hQ, h⟩ := heven.exists_quadraticForm hodd (by norm_num)
  exact (exists_quadraticForm_iff_isCollinear p hp h₀ h₁ h₂).1
    ⟨Q, hQ, fun i => h _ (by fin_cases i <;> simp)⟩

end Field

end Projectivization
