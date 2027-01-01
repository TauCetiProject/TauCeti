/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# The scaled Sobolev seminorm on a cell

For a simplex `K` of diameter `h_K`, `Affine.Simplex.cellSeminorm` is the seminorm
`‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}` on `W^{1,p}` of the open simplex. For a cell `K` of a simplicial
mesh, `TauCeti.SimplicialMesh.cellSeminorm` is the same seminorm of the restriction to `K`, on
`W^{1,p}` of the open mesh domain; it vanishes on functions supported in the other cells.

Both terms scale in the same way under dilations of the cell, so estimates in this seminorm have
constants that depend only on the shape of the cell. Nodal functionals, traces on facets and
polynomials are bounded in it, and a bound in it gives the separate bounds of the value and of the
gradient.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 4.8.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

namespace Affine.Simplex

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {n : ℕ} (K : Simplex ℝ E n)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The scaled seminorm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}` on `W^{1,p}` of the open simplex `K`. -/
def cellSeminorm : Seminorm ℝ (W1p μ K.cellOpen p) :=
  .of (fun u ↦ ‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖)
    (fun u v ↦ by
      have hv := norm_add_le (W1p.value u) (W1p.value v)
      have hg := mul_le_mul_of_nonneg_left (norm_add_le (W1p.gradient u) (W1p.gradient v))
        K.cellDiam_nonneg
      simp only [map_add]
      linarith)
    (fun c u ↦ by
      simp only [map_smul, norm_smul]
      ring)

/-- The defining formula of the scaled seminorm on a simplex. -/
theorem cellSeminorm_apply (u : W1p μ K.cellOpen p) :
    K.cellSeminorm u = ‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖ :=
  (rfl)

/-- The `Lᵖ` norm of a Sobolev function on a simplex is at most its scaled seminorm. -/
theorem norm_value_le_cellSeminorm (u : W1p μ K.cellOpen p) :
    ‖W1p.value u‖ ≤ K.cellSeminorm u := by
  rw [cellSeminorm_apply]
  exact le_add_of_nonneg_right (mul_nonneg K.cellDiam_nonneg (norm_nonneg _))

/-- The `Lᵖ` norm of the weak gradient of a Sobolev function on a simplex, times the diameter of
the simplex, is at most its scaled seminorm. -/
theorem cellDiam_mul_norm_gradient_le_cellSeminorm (u : W1p μ K.cellOpen p) :
    K.cellDiam * ‖W1p.gradient u‖ ≤ K.cellSeminorm u := by
  rw [cellSeminorm_apply]
  exact le_add_of_nonneg_left (norm_nonneg _)

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The scaled seminorm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}` on the cell `K` with index `i`, as a
seminorm on `W^{1,p}` of the open mesh domain. -/
def cellSeminorm (i : Fin M.numCells) : Seminorm ℝ (W1p volume M.domainOpens p) :=
  (M.cell i).cellSeminorm.comp (W1p.restrictL (M.cellOpen_le_domainOpens i)).toLinearMap

/-- The scaled seminorm on a cell of a mesh is that of the restriction to the cell. -/
theorem cellSeminorm_apply (i : Fin M.numCells) (u : W1p volume M.domainOpens p) :
    M.cellSeminorm i u =
      (M.cell i).cellSeminorm (W1p.restrictL (M.cellOpen_le_domainOpens i) u) :=
  (rfl)

/-- Bound the squared L² error on a cell, scaled by the inverse squared diameter, by
splitting at any constant `c`. The scaled cell seminorm controls the Sobolev term. -/
theorem lpNorm_sub_value_div_cellDiam_sq_le (i : Fin M.numCells)
    (q : Lp ℝ 2 (volume.restrict M.domainOpens)) (u : W1p volume M.domainOpens 2) (c : ℝ) :
    (lpNorm (q - W1p.value u : Lp ℝ 2 (volume.restrict M.domainOpens)) 2
        (volume.restrict (M.cell i).closedInterior) / (M.cell i).cellDiam) ^ 2 ≤
      2 * (((M.cell i).cellDiam ^ 2)⁻¹ *
        (∫ x in (M.cell i).closedInterior, (q x - c) ^ 2) +
        (M.cellSeminorm i (u - W1p.const c) / (M.cell i).cellDiam) ^ 2) := by
  let K := M.cell i
  let ν := volume.restrict K.closedInterior
  have hq := (Lp.memLp q).mono_measure
    ((Measure.restrict_mono_set volume (M.closedInterior_subset_domain i)).trans_eq
      M.restrict_domainOpens.symm)
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr K.isCompact_closedInterior.measure_lt_top.ne
  have hc : MemLp (fun _ ↦ c) 2 ν := memLp_const c
  have he : lpNorm (⇑(W1p.value u) - fun _ ↦ c) 2 ν ≤ M.cellSeminorm i (u - W1p.const c) := by
    rw [cellSeminorm_apply]
    apply le_trans _ (K.norm_value_le_cellSeminorm _)
    rw [Lp.norm_eq_lpNorm_of_ae_eq (W1p.value_restrictL_ae _ _), K.coe_cellOpen,
      ← K.convex_closedInterior.restrict_eq_restrict_interior volume]
    apply le_of_eq
    apply lpNorm_congr_ae
    apply M.ae_restrict_domainOpens_iff.mp _ i
    rw [map_sub]
    exact ((Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.rfl.sub (W1p.value_const_ae c))).symm
  have hf : lpNorm (⇑q - fun _ ↦ c) 2 ν ^ 2 = ∫ x in K.closedInterior, (q x - c) ^ 2 := by
    simpa only [Nat.cast_ofNat, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      lpNorm_natCast_pow_eq_integral_norm_pow (hq.sub hc).aestronglyMeasurable (n := 2) two_ne_zero
  rw [lpNorm_congr_ae (M.ae_restrict_domainOpens_iff.mp (Lp.coeFn_sub q (W1p.value u)) i)]
  have ht := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := ⇑(W1p.value u)) hq hc one_le_two
  rw [lpNorm_sub_comm (fun _ ↦ c)] at ht
  have h := div_le_div_of_nonneg_right (ht.trans (add_le_add_right he _)) K.cellDiam_nonneg
  rw [add_div] at h
  refine (pow_le_pow_left₀ (div_nonneg lpNorm_nonneg K.cellDiam_nonneg) h 2).trans
    (add_sq_le.trans_eq ?_)
  rw [div_pow, hf, inv_mul_eq_div]

end TauCeti.SimplicialMesh
