/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh

/-!
# The scaled Sobolev norm on a cell of a mesh

For a cell `K` of diameter `h_K` of a simplicial mesh, `TauCeti.SimplicialMesh.cellNorm` is the
seminorm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}` on `W^{1,p}` of the open mesh domain. Both terms scale in
the same way under dilations of the cell, so estimates in this norm have constants that depend only
on the shape of the cell. Nodal functionals, traces on facets and polynomials are bounded in it,
and a bound in it gives the separate bounds of the value and of the gradient.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 4.8.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The scaled norm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}` on the cell `K` with index `i`, as a seminorm
on `W^{1,p}` of the open mesh domain. -/
def cellNorm (i : Fin M.numCells) : Seminorm ℝ (W1p volume M.domainOpens p) :=
  .of (fun u ↦ ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ +
      (M.cell i).cellDiam * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖)
    (fun u v ↦ by
      have hv := norm_add_le (W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u))
        (W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) v))
      have hg := mul_le_mul_of_nonneg_left
        (norm_add_le (W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u))
          (W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) v)))
        (M.cell i).cellDiam_nonneg
      simp only [map_add]
      linarith)
    (fun c u ↦ by
      simp only [map_smul, norm_smul]
      ring)

/-- The defining formula of the scaled norm on a cell. -/
theorem cellNorm_apply (i : Fin M.numCells) (u : W1p volume M.domainOpens p) :
    M.cellNorm i u = ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ +
      (M.cell i).cellDiam * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ :=
  (rfl)

/-- The `Lᵖ` norm of a Sobolev function on a cell is at most its scaled norm there. -/
theorem norm_value_restrictL_le_cellNorm (i : Fin M.numCells) (u : W1p volume M.domainOpens p) :
    ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ≤ M.cellNorm i u := by
  rw [cellNorm_apply]
  exact le_add_of_nonneg_right (mul_nonneg (M.cell i).cellDiam_nonneg (norm_nonneg _))

/-- The `Lᵖ` norm of the weak gradient of a Sobolev function on a cell, times the diameter of the
cell, is at most its scaled norm there. -/
theorem cellDiam_mul_norm_gradient_restrictL_le_cellNorm (i : Fin M.numCells)
    (u : W1p volume M.domainOpens p) :
    (M.cell i).cellDiam * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ≤
      M.cellNorm i u := by
  rw [cellNorm_apply]
  exact le_add_of_nonneg_left (norm_nonneg _)

end TauCeti.SimplicialMesh
