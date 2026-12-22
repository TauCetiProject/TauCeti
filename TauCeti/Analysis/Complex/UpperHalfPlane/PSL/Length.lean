/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.MetricSpace.TranslationLength

import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

/-!
# Translation length in the upper half-plane

This file computes the translation length of a dilation for the isometric action of
`PSL(2, ℝ)` on the upper half-plane.
For a conjugate dilation, the displacement is minimized at the corresponding translate of `I`
and equals the absolute value of the dilation's shift
(`TauCeti.translationLength_conj`, `translationLength_dilation`).

The dilation computation follows
GeodesicReflection.lean, originally from Google DeepMind formal-papers and distributed
under Apache 2.0.
[dilation computation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L111-L123),
[original file](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean).
-/

public section

open Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The translation length of a dilation is the absolute value of its shift. -/
@[simp]
theorem translationLength_dilation (s : ℝ) :
    translationLength ℍ (↑(dilation s) : PSL(2, ℝ)) = |s| := by
  refine le_antisymm ?_ ((le_translationLength_iff ℍ _ _).2 ?_)
  · simpa only [UpperHalfPlane.pslMk_smul, dist_dilation_smul_I] using
      translationLength_le_dist_smul ℍ (↑(dilation s) : PSL(2, ℝ)) UpperHalfPlane.I
  · intro z
    rw [UpperHalfPlane.pslMk_smul]
    exact abs_le_dist_dilation_smul s z

end Matrix.ProjectiveSpecialLinearGroup
