/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

/-!
# Translation length in the upper half-plane

The translation length of an element of `PSL(2, ℝ)` is the infimum of its displacements.
For a conjugate dilation, the displacement is minimized at the corresponding translate of `I`
and equals the absolute value of the dilation's shift
(`translationLength_conj_dilation`).

The length definition and dilation computation follow GeodesicReflection.lean, originally
from Google DeepMind formal-papers and distributed under Apache 2.0.
[Length definition](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L64),
[dilation computation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L119),
[original file](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean).
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The translation length of a projective transformation is its infimum of hyperbolic
displacement. -/
noncomputable def translationLength (g : PSL(2, ℝ)) : ℝ :=
  ⨅ z : ℍ, dist (g • z) z

/-- The translation length is the infimum of displacement over the upper half-plane. -/
theorem translationLength_def (g : PSL(2, ℝ)) :
    translationLength g = ⨅ z : ℍ, dist (g • z) z := by rfl

/-- The translation length of a conjugate dilation is the absolute value of its shift. -/
theorem translationLength_conj_dilation (p : PSL(2, ℝ)) (s : ℝ) :
    translationLength (p * ↑(dilation s) * p⁻¹) = |s| := by
  refine le_antisymm ?_ (le_ciInf (abs_le_dist_conj_dilation_smul p s))
  rw [← dist_conj_dilation_smul_smul_I p s]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ _

end Matrix.ProjectiveSpecialLinearGroup
