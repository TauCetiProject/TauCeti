/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Sobolev seminorms on a simplicial mesh

Squared L² norms and squared Sobolev seminorms split over the open cells. This lets
one sum local approximation bounds without a factor depending on the number of cells.
-/

public section

open MeasureTheory

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

/-- The squared L² norm is the sum of the squared norms of any cellwise representatives.
No agreement of traces is required. -/
theorem norm_sq_eq_sum_norm_sq_of_ae_eq {F : Type*} [NormedAddCommGroup F]
    {f : Lp F 2 (volume.restrict M.domainOpens)}
    {v : ∀ i : Fin M.numCells, Lp F 2 (volume.restrict ((M.cell i).cellOpen : Set _))}
    (hv : ∀ i : Fin M.numCells,
      ⇑(v i) =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ‖f‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
    (Lp.memLp f)
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  simp only [M.restrict_domainOpens, M.restrict_domain] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Lp.norm_sq_eq_integral_of_ae_eq (hv i),
    (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    (M.cell i).coe_cellOpen]

/-- The squared order-`j` seminorm of an Hᵏ function is additive over the cells, including
at order zero where the seminorm is the L² norm of the value. -/
theorem seminorm_sq_eq_sum_seminorm_restrictL_sq {j k : ℕ} (hj : j ≤ k)
    (u : Wkp volume M.domainOpens 2 k) :
    Wkp.seminorm k j hj u ^ 2 =
      ∑ i, Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u) ^ 2 := by
  cases j with
  | zero =>
    simp only [Wkp.seminorm_zero_apply]
    exact M.norm_sq_eq_sum_norm_sq_of_ae_eq fun i ↦
      Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) k u
  | succ j =>
    simp only [Wkp.seminorm_succ_apply]
    exact M.norm_sq_eq_sum_norm_sq_of_ae_eq fun i ↦
      Wkp.iteratedGradient_toOrderL_restrictL_ae (M.cellOpen_le_domainOpens i) hj u

end TauCeti.SimplicialMesh
