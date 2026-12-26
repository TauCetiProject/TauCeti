/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile.Boundary

/-!
# Checks for the Gaussian model profile on the boundary of the simplex

* At `(1/2, 1/2, 0)` the extended three-cell profile has the two-cell value `φ(0)`, whereas the
  model profile, which is `0` off the open simplex, has the value `0`. Hence the model profile is
  not continuous on the closed simplex, and the extension is a different function.
* In dimension at least `2`, the Gaussian isoperimetric profile at `(1/2, 1/2, 0)` is at most
  `φ(0)`.
* The extended two-cell profile vanishes at `(1, 0)`: it does not have the value `φ(0)` there.
-/

public section

open MeasureTheory ProbabilityTheory Module Set Filter Topology

namespace TauCeti.Examples.GaussianModelProfileBoundary

/-- At `(1/2, 1/2, 0)` the extended three-cell model profile has the value `φ(0)` of the two-cell
model profile at `(1/2, 1/2)`. -/
theorem closedModelProfile_half_half_zero :
    closedModelProfile 3 !₂[2⁻¹, 2⁻¹, 0] = gaussianPDFReal 0 1 0 := by
  have h := closedModelProfile_comp (v := !₂[(2⁻¹ : ℝ), 2⁻¹, 0])
    (f := (Fin.castSucc : Fin 2 → Fin 3))
    (Fin.castSucc_injective 2) fun i hi => by
      fin_cases i
      · exact (hi ⟨0, rfl⟩).elim
      · exact (hi ⟨1, rfl⟩).elim
      · simp
  rw [← h, closedModelProfile_two_eq_gaussianIsoperimetricProfile (by
    simp [Fin.sum_univ_two]; norm_num)]
  simp

/-- At `(1/2, 1/2, 0)` the model profile, which is `0` off the open simplex, vanishes. -/
theorem modelProfile_half_half_zero : modelProfile 3 !₂[2⁻¹, 2⁻¹, 0] = 0 :=
  modelProfile_eq_zero fun h => by simpa using h.1 2

/-- The model profile, which is `0` off the open simplex, differs from its continuous extension on
the boundary. -/
theorem modelProfile_ne_closedModelProfile : modelProfile 3 ≠ closedModelProfile 3 := fun h =>
  (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne (by
    rw [← closedModelProfile_half_half_zero, ← h, modelProfile_half_half_zero])

/-- The extended two-cell model profile vanishes at the vertex `(1, 0)`. -/
theorem closedModelProfile_one_zero : closedModelProfile 2 !₂[1, 0] = 0 := by
  rw [closedModelProfile_two_eq_gaussianIsoperimetricProfile (by
    simp [Fin.sum_univ_two])]
  simp

/-- In dimension at least `2`, the Gaussian isoperimetric profile at `(1/2, 1/2, 0)` is at most
`φ(0)`. -/
theorem isoperimetricProfile_half_half_zero_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : 2 ≤ finrank ℝ E) :
    isoperimetricProfile (gaussianWeight E) 3 ![2⁻¹, 2⁻¹, 0] ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 0) := by
  rw [← closedModelProfile_half_half_zero]
  exact isoperimetricProfile_le_closedModelProfile (by omega)
    (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]; norm_num)

end TauCeti.Examples.GaussianModelProfileBoundary
