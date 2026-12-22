/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Convex.Topology

/-!
# Definiteness of the broken Dirichlet energy

A polynomial on each mesh cell is determined by its gradient, the jumps across interior
facets and its traces on boundary facets. Indeed, the gradients determine the polynomials
up to cellwise constants. The jumps determine the differences between neighbouring
constants, and every cell can reach a boundary facet by crossing shared facets.

Consequently the sum of the squared cell gradient norms and positively weighted squared
jump norms is positive definite. This is the norm property needed to infer uniqueness from
coercivity of the symmetric interior penalty method. No bound on the polynomial degrees,
shape regularity or connectivity hypothesis is required.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.7) and Lemma 38.6, pp. 202–203.
-/

public section

open MeasureTheory MvPolynomial Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

/-- If the partial derivatives vanish on each cell and the jump vanishes on each
facet, the cell polynomials are zero. The exterior polynomial on the boundary is zero. -/
theorem eq_zero_of_gradient_and_jump_eq_zero {v : Fin M.numCells → MvPolynomial (Fin d) ℝ}
    (hg : ∀ i l, EqOn (polynomialEvalₗ (Fin d) (pderiv l (v i))) 0 (M.cell i).closedInterior)
    (hj : ∀ i a, EqOn (polynomialEvalₗ (Fin d) (v i - (M.neighbor i a).elim 0 v)) 0
      ((M.cell i).faceOpposite a).closedInterior) :
    v = 0 := by
  have hc (i) : v i = C (constantCoeff (v i)) := by
    apply eq_C_constantCoeff_of_forall_pderiv_eq_zero
    intro l
    apply polynomialEvalₗ_eq_of_eqOn_isOpen isOpen_interior
      ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin)
    rw [map_zero]
    exact (hg i l).mono interior_subset
  -- A single point on the facet suffices once the cell polynomial is constant.
  have hstep (i a) (hz : (M.neighbor i a).elim 0 v = 0) : v i = 0 := by
    have h := hj i a (((M.cell i).faceOpposite a).point_mem_closedInterior 0)
    rw [hz, sub_zero, hc i] at h
    simp only [polynomialEvalₗ_C, Pi.zero_apply] at h
    rw [hc i, h, map_zero]
  funext i
  rw [Pi.zero_apply]
  obtain ⟨j, a, hpath, hb⟩ := M.exists_reflTransGen_neighbor_isBoundaryFacet i
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact hstep j a (by rw [M.neighbor_eq_none_iff.2 hb, Option.elim_none])
  | @head k l h _ ih =>
    obtain ⟨b, hb⟩ := h
    exact hstep k b (by rw [hb, Option.elim_some, ih])

/-- The broken gradient energy plus the weighted jump penalty vanishes precisely at
zero. Each orientation of an interior facet may have its own positive weight. In dimension
one the facet integrals use counting measure. -/
theorem sum_setIntegral_pderiv_sq_add_jump_sq_eq_zero_iff
    {w : Fin M.numCells → Fin (d + 1) → ℝ} (hw : ∀ i a, 0 < w i a)
    (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    (∑ i, ∑ l, ∫ x in (M.cell i).closedInterior,
        polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2) +
      (∑ i, ∑ a, w i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (v i - (M.neighbor i a).elim 0 v) x ^ 2 ∂μHE[d - 1]) = 0 ↔
      v = 0 := by
  constructor
  · intro h
    simp (disch :=
      intros
      repeat' first
        | apply Finset.sum_nonneg; intros
        | apply mul_nonneg (hw _ _).le
        | exact integral_nonneg fun _ ↦ sq_nonneg _) only [add_eq_zero_iff_of_nonneg_left,
      Finset.sum_eq_zero_iff_of_nonneg, Finset.mem_univ, forall_const] at h
    apply M.eq_zero_of_gradient_and_jump_eq_zero
    · intro i l
      apply ((M.cell i).setIntegral_sq_eq_zero_iff
        (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn).mp
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact h.1 i l
    · intro i a
      apply (((M.cell i).faceOpposite a).setIntegral_sq_eq_zero_iff
        (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn).mp
      exact (mul_eq_zero.mp (h.2 i a)).resolve_left (hw i a).ne'
  · rintro rfl
    have h (i a) : (M.neighbor i a).elim 0 (0 : Fin M.numCells → MvPolynomial (Fin d) ℝ) = 0 := by
      cases M.neighbor i a <;> rfl
    simp [h]

end TauCeti.SimplicialMesh
