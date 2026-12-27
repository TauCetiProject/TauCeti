/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor

/-!
# Assembly of the canonical Raviart–Thomas interpolant

The canonical interpolant is a linear operator on continuous fields. On a common facet,
two cell interpolants have the same normal component precisely when the input fields
have the same normal moments through degree `k`, measured with a common normal. In
particular, interpolation of one continuous field on the whole mesh yields a conforming
family even though the tangential components need not agree.

This is the interpolation step used after smoothing in the construction of commuting
projections. Canonical interpolation itself requires traces and is not an operator on
arbitrary square-integrable fields.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Definition 14.10, Proposition 14.15, Chapters 18 and 23.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) (k : ℕ)

/-- The canonical Raviart–Thomas interpolant of a continuous field on a mesh,
with the local polynomial coefficients retained on each cell. -/
def raviartThomasInterpolant :
    C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      Fin M.numCells → raviartThomas (Fin d) ℝ k :=
  LinearMap.pi fun i ↦
    (M.cell i).raviartThomasInterpolant volume (M.affineSpan_cell_eq_top i) k

/-- Each component of the mesh interpolant is the canonical cell interpolant. -/
@[simp]
theorem raviartThomasInterpolant_apply
    (u : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) (i : Fin M.numCells) :
    M.raviartThomasInterpolant k u i =
      (M.cell i).raviartThomasInterpolant volume (M.affineSpan_cell_eq_top i) k u :=
  (rfl)

/-- Across a shared facet, the normal traces of the two local interpolants agree
exactly when the inputs have matching normal moments there. Both sides use the
outward normal of the first cell. -/
theorem eqOn_normalComp_raviartThomasInterpolant_iff
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j)
    (u v : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) :
    Set.EqOn (normalComp (M.raviartThomasInterpolant k u i) ((M.cell i).facetNormal a))
        (normalComp (M.raviartThomasInterpolant k v j) ((M.cell i).facetNormal a))
        ((M.cell i).faceOpposite a).closedInterior ↔
      ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
        (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          ⟪u x, (M.cell i).facetNormal a⟫ * polynomialEvalₗ (Fin d) q x ∂μHE[d - 1]) =
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          ⟪v x, (M.cell i).facetNormal a⟫ * polynomialEvalₗ (Fin d) q x ∂μHE[d - 1] := by
  rw [M.neighbor_def, Option.map_eq_some_iff] at h
  obtain ⟨⟨j, b⟩, hb, rfl⟩ := h
  rw [(M.cell i).eqOn_normalComp_iff_integral_eq
    (M.raviartThomasInterpolant k u i).property (M.raviartThomasInterpolant k v j).property]
  -- Transfer the second moment to the first orientation before comparing the inputs.
  refine forall_congr' fun q ↦ forall_congr' fun hq ↦ ?_
  have hi := (M.cell i).integral_normalComp_raviartThomasInterpolant volume
    (M.affineSpan_cell_eq_top i) k u a q hq
  have he := (M.cell j).integral_normalComp_raviartThomasInterpolant volume
    (M.affineSpan_cell_eq_top j) k v b q hq
  rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb,
    M.facetNormal_eq_neg_of_neighborFacet_eq_some hb] at he
  simp only [normalComp_neg_dir, inner_neg_right, neg_mul, integral_neg, neg_inj] at he
  rw [raviartThomasInterpolant_apply, raviartThomasInterpolant_apply, hi, he]

/-- **Normal continuity of the canonical interpolant.** The cell polynomials
have matching normal components at every point of each closed interior facet. -/
theorem eqOn_normalComp_raviartThomasInterpolant
    (u : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j) :
    Set.EqOn (normalComp (M.raviartThomasInterpolant k u i) ((M.cell i).facetNormal a))
      (normalComp (M.raviartThomasInterpolant k u j) ((M.cell i).facetNormal a))
      ((M.cell i).faceOpposite a).closedInterior :=
  (M.eqOn_normalComp_raviartThomasInterpolant_iff k h u u).2 fun _ _ ↦ rfl

end TauCeti.SimplicialMesh
