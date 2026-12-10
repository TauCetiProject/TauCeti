/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Holder.Postcomposition
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Postcomposition near a compact set of Hölder field values

A coefficient map of class `C^{m+2}` near a compact subset of a finite-dimensional normed space
induces a `C^m` operator on bounded Hölder fields whose values stay near that compact set. A
compactly supported extension gives a globally defined operator on the Hölder space and agrees
with the original coefficient throughout a single positive thickening of the compact set.
-/

public noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti.HolderSpace

universe u

variable {α : ℝ≥0} {X : Type*} [MetricSpace X]
  {Y Z : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A coefficient of class `C^{m+2}` at every point of a compact set induces a globally defined
`C^m` map on Hölder fields which is genuine pointwise postcomposition for every field taking
values in a fixed positive thickening of the compact set. -/
theorem exists_contDiff_compLeft_of_isCompact (m : ℕ) {K : Set Y} (hK : IsCompact K)
    {G : Y → Z} (hG : ∀ y ∈ K, ContDiffAt ℝ (m + 2 : ℕ) G y) :
    ∃ (Φ : HolderSpace α X Y → HolderSpace α X Z) (δ : ℝ), ContDiff ℝ m Φ ∧ 0 < δ ∧
      ∀ f, (∀ x, f x ∈ thickening δ K) → ∀ x, Φ f x = G (f x) := by
  obtain ⟨g, hg, hc, heq⟩ := hK.exists_contDiff_eventuallyEq (m + 2) hG
  obtain ⟨L, hL⟩ := hg.lipschitzWith_of_hasCompactSupport hc (by positivity)
  have hsub : K ⊆ interior {y | g y = G y} := fun y hy ↦
    mem_interior_iff_mem_nhds.mpr (heq y hy)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨compLeft g hL, δ, contDiff_compLeft hL hg ?_, hδ, fun f hf x ↦ ?_⟩
  · intro j _ hj
    obtain ⟨C, -, hC⟩ := hc.exists_bound_iteratedFDeriv_of_contDiff hg
    exact ⟨C, hC j hj⟩
  · exact (compLeft_apply g hL f x).trans (interior_subset (hthick (hf x)))

end TauCeti.HolderSpace
