/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh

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

end TauCeti.SimplicialMesh
