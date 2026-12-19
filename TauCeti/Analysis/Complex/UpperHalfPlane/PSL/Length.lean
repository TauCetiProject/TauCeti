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
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Translation length in the upper half-plane

The translation length of an element of `PSL(2, ℝ)` is the infimum of its displacements.
For a conjugate dilation, the displacement is minimized at the corresponding translate of `I`
and equals the absolute value of the dilation's shift
(`translationLength_conj`, `translationLength_dilation`). The infimum bounds characterize lower
bounds and give nonnegativity. Conjugation and inversion preserve translation length.

The length definition, displacement properties and dilation computation follow
GeodesicReflection.lean, originally from Google DeepMind formal-papers and distributed
under Apache 2.0.
[Length definition](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L64),
[basic displacement properties](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L70),
[dilation computation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/GeodesicReflection.lean#L111-L123),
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

/-- A point is displaced by at least the translation length. -/
theorem translationLength_le_dist_smul (g : PSL(2, ℝ)) (z : ℍ) :
    translationLength g ≤ dist (g • z) z := by
  rw [translationLength_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ z

/-- A lower bound for the translation length is a lower bound for every displacement. -/
theorem le_translationLength_iff (g : PSL(2, ℝ)) (r : ℝ) :
    r ≤ translationLength g ↔ ∀ z : ℍ, r ≤ dist (g • z) z := by
  refine ⟨fun h z ↦ h.trans (g.translationLength_le_dist_smul z), fun h ↦ ?_⟩
  rw [translationLength_def]
  exact le_ciInf h

/-- Translation lengths are nonnegative. -/
theorem translationLength_nonneg (g : PSL(2, ℝ)) : 0 ≤ translationLength g :=
  (g.le_translationLength_iff 0).2 fun _ ↦ dist_nonneg

/-- The identity has zero translation length. -/
@[simp]
theorem translationLength_one : translationLength (1 : PSL(2, ℝ)) = 0 :=
  le_antisymm
    (by simpa only [one_smul, dist_self] using translationLength_le_dist_smul 1 UpperHalfPlane.I)
    (translationLength_nonneg 1)

/-- Conjugation preserves translation length. -/
@[simp]
theorem translationLength_conj (h g : PSL(2, ℝ)) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  have le_conj (k a : PSL(2, ℝ)) :
      translationLength a ≤ translationLength (k * a * k⁻¹) :=
    (le_translationLength_iff _ _).2 fun z ↦ by
      rw [TauCeti.dist_conj_smul]
      exact a.translationLength_le_dist_smul _
  refine le_antisymm ?_ (le_conj h g)
  have hcancel : h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g := by group
  simpa only [hcancel] using le_conj h⁻¹ (h * g * h⁻¹)

/-- An element and its inverse have equal translation length. -/
@[simp]
theorem translationLength_inv (g : PSL(2, ℝ)) :
    translationLength g⁻¹ = translationLength g := by
  rw [translationLength_def, translationLength_def]
  congr 1
  funext z
  rw [← dist_smul g, smul_inv_smul, dist_comm z (g • z)]

/-- The translation length of a dilation is the absolute value of its shift. -/
@[simp]
theorem translationLength_dilation (s : ℝ) :
    translationLength (↑(dilation s) : PSL(2, ℝ)) = |s| := by
  refine le_antisymm ?_ ((le_translationLength_iff _ _).2 ?_)
  · simpa only [UpperHalfPlane.pslMk_smul, dist_dilation_smul_I] using
      translationLength_le_dist_smul (↑(dilation s) : PSL(2, ℝ)) UpperHalfPlane.I
  · intro z
    rw [UpperHalfPlane.pslMk_smul]
    exact abs_le_dist_dilation_smul s z

end Matrix.ProjectiveSpecialLinearGroup
