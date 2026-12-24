/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Global norms on a simplicial mesh from the open cells

The open cells of a simplicial mesh cover its region up to a null set and do not overlap. Hence
estimates on the cells give estimates on the open mesh domain, with no loss in the constant.

## Main results

* `TauCeti.SimplicialMesh.norm_le_mul_of_forall_cell`: a bound `‖f‖ ≤ c ‖g‖` between `Lᵖ` norms on
  every open cell holds on the mesh domain, for every exponent `p`.
* `TauCeti.SimplicialMesh.norm_gradient_le_mul_seminorm_of_forall_cell`: the case of the gradient of
  a `W^{1,p}` function and a seminorm of a `W^{k,p}` function.
* `TauCeti.SimplicialMesh.norm_value_sq_eq_sum_cells`: the squared `L²` norm of a Sobolev function
  is the sum of the squared `L²` norms on the open cells.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {p : ℝ≥0∞}

/-- The Lebesgue measure on the open mesh domain is the sum of those on the open cells. -/
private theorem restrict_domainOpens_eq_sum_cellOpen :
    volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) =
      Measure.sum fun i ↦ volume.restrict ((M.cell i).cellOpen : Set _) := by
  rw [M.restrict_domainOpens, M.restrict_domain]
  refine congrArg Measure.sum (funext fun i ↦ ?_)
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]

section Comparison

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {c : ℝ}

private theorem norm_le_mul_of_forall_cell_of_nonneg (hc : 0 ≤ c)
    {f : Lp F p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {g : Lp G p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {f' : ∀ i, Lp F p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))))}
    {g' : ∀ i, Lp G p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : ∀ i, f' i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f)
    (hg : ∀ i, g' i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] g)
    (h : ∀ i, ‖f' i‖ ≤ c * ‖g' i‖) : ‖f‖ ≤ c * ‖g‖ := by
  have hbound : eLpNorm f p (volume.restrict M.domainOpens) ≤
      ENNReal.ofReal c * eLpNorm g p (volume.restrict M.domainOpens) := by
    -- Rewrite only the measure of each seminorm, keeping the representatives fixed.
    simp only [M.restrict_domainOpens_eq_sum_cellOpen]
    refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun i ↦ ?_
    have hi := h i
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul] at hi
    rw [← eLpNorm_congr_ae (hf i), ← eLpNorm_congr_ae (hg i)]
    exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))).1 hi
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hbound

/-- **Cellwise bounds are global.** Let `f` and `g` be `Lᵖ` functions on the open mesh domain,
possibly with different codomains, and let `f' i` and `g' i` be `Lᵖ` functions on the open cells
that agree with them almost everywhere there. If `‖f' i‖ ≤ c ‖g' i‖` on every cell, then
`‖f‖ ≤ c ‖g‖`. This holds for every exponent `p`, including `∞`. -/
theorem norm_le_mul_of_forall_cell
    {f : Lp F p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {g : Lp G p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {f' : ∀ i, Lp F p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))))}
    {g' : ∀ i, Lp G p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : ∀ i, f' i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f)
    (hg : ∀ i, g' i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] g)
    (h : ∀ i, ‖f' i‖ ≤ c * ‖g' i‖) : ‖f‖ ≤ c * ‖g‖ := by
  rcases le_or_gt 0 c with hc | hc
  · exact M.norm_le_mul_of_forall_cell_of_nonneg hc hf hg h
  · -- For `c < 0` the hypothesis forces `g = 0`, and then `f = 0`.
    have hg0 (i) : ‖g' i‖ = 0 := by
      have hi := h i
      rw [Lp.norm_def, Lp.norm_def] at hi
      rw [Lp.norm_def]
      exact le_antisymm (nonpos_of_mul_nonneg_right (ENNReal.toReal_nonneg.trans hi) hc)
        ENNReal.toReal_nonneg
    have hgle : ‖g‖ ≤ 0 * ‖g‖ :=
      M.norm_le_mul_of_forall_cell_of_nonneg le_rfl hg hg fun i ↦ by rw [hg0 i, mul_zero]
    have hfle : ‖f‖ ≤ 0 * ‖g‖ :=
      M.norm_le_mul_of_forall_cell_of_nonneg le_rfl hf hg fun i ↦ by
        simpa only [hg0 i, mul_zero] using h i
    rw [zero_mul] at hgle hfle
    exact hfle.trans (mul_nonneg_of_nonpos_of_nonpos hc.le hgle)

end Comparison

/-- If on every open cell the norm of the gradient of `u ∈ W^{1,p}` is at most `c` times the
order-`j` seminorm of `w ∈ W^{k,p}`, then the same bound holds on the open mesh domain. -/
theorem norm_gradient_le_mul_seminorm_of_forall_cell [Fact (1 ≤ p)] {c : ℝ} {j k : ℕ} (hj : j ≤ k)
    (u : W1p volume M.domainOpens p) (w : Wkp volume M.domainOpens p k)
    (h : ∀ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ≤
      c * Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k w)) :
    ‖W1p.gradient u‖ ≤ c * Wkp.seminorm k j hj w := by
  have hu (i) := W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u
  cases j with
  | zero =>
    simp only [Wkp.seminorm_zero_apply] at h ⊢
    exact M.norm_le_mul_of_forall_cell hu
      (fun i ↦ Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) k w) h
  | succ j =>
    simp only [Wkp.seminorm_succ_apply] at h ⊢
    exact M.norm_le_mul_of_forall_cell hu
      (fun i ↦ Wkp.iteratedGradient_toOrderL_restrictL_ae (M.cellOpen_le_domainOpens i) hj w) h

/-- On a mesh of positive dimension, the squared `L²` norm of a Sobolev function is the sum of the
squared `L²` norms of its restrictions to the open cells. -/
theorem norm_value_sq_eq_sum_cells (u : W1p volume M.domainOpens 2) :
    ‖W1p.value u‖ ^ 2 =
      ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 := by
  have hint := (Lp.memLp (W1p.value u)).integrable_sq
  rw [← W1p.integral_value_sq_eq_norm_value_sq]
  simp only [M.restrict_domainOpens_eq_sum_cellOpen] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦
    (L2.norm_sq_eq_integral_sq_of_ae_eq (W1p.value_restrictL_ae _ u)).symm

end TauCeti.SimplicialMesh
