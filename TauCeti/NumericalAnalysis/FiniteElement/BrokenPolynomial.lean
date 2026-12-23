/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Broken polynomials on a simplicial mesh

Each cell carries its own polynomial, so adjacent cells may have different traces on a
shared facet. The degree bound gives a finite-dimensional space, and the broken gradient
form pairs the gradients cell by cell without any continuity assumption.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- Scalar polynomial data indexed by the cells, without any matching condition. -/
abbrev CellPolynomials := Fin M.numCells → MvPolynomial (Fin d) ℝ

/-- Broken polynomials of total degree at most `k` on each cell. -/
def brokenPoly (k : ℕ) : Submodule ℝ M.CellPolynomials :=
  Submodule.pi Set.univ fun _ ↦ restrictTotalDegree (Fin d) ℝ k

@[simp]
theorem mem_brokenPoly {k : ℕ} {v : M.CellPolynomials} :
    v ∈ M.brokenPoly k ↔ ∀ i, (v i).totalDegree ≤ k := by
  simp [brokenPoly, Submodule.mem_pi, mem_restrictTotalDegree]

instance (k : ℕ) : FiniteDimensional ℝ (M.brokenPoly k) := by
  apply Module.Finite.iff_fg.mpr
  rw [brokenPoly]
  exact Submodule.fg_pi fun _ ↦ Module.Finite.iff_fg.mp inferInstance

/-- The sum of the gradient pairings over the cells. -/
def brokenGradientForm : LinearMap.BilinForm ℝ M.CellPolynomials :=
  LinearMap.BilinForm.pi fun i ↦ (M.cell i).polynomialGradientForm

theorem brokenGradientForm_apply (u v : M.CellPolynomials) :
    M.brokenGradientForm u v = ∑ i, (M.cell i).polynomialGradientForm (u i) (v i) := by
  rw [brokenGradientForm, LinearMap.BilinForm.pi_apply]

theorem brokenGradientForm_self_nonneg (v : M.CellPolynomials) : 0 ≤ M.brokenGradientForm v v := by
  rw [brokenGradientForm_apply]
  exact Finset.sum_nonneg fun i _ ↦ (M.cell i).polynomialGradientForm_self_nonneg _

end TauCeti.SimplicialMesh
