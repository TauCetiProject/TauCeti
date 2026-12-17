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
The extension, its Lipschitz constant, and its derivative bounds are exposed so that the
derivative and norm estimates for `compLeft` apply to this operator.
-/

public noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti.HolderSpace

universe u

variable {Y Z : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A coefficient of class `C^{m+2}` at every point of a compact set has a compactly supported,
globally Lipschitz `C^{m+2}` extension whose derivatives of order at most `m + 2` are bounded by
one constant, agreeing with it on a fixed positive thickening of that set. Postcomposition by
this extension is `C^m` on Hölder fields, for every exponent and domain.
For fields valued in the thickening, `compLeft_apply` identifies it with postcomposition by
the original coefficient. -/
theorem exists_contDiff_compLeft_of_isCompact (m : ℕ) {K : Set Y} (hK : IsCompact K)
    {G : Y → Z} (hG : ∀ y ∈ K, ContDiffAt ℝ (m + 2 : ℕ) G y) :
    ∃ (g : Y → Z) (L : ℝ≥0) (hL : LipschitzWith L g) (δ : ℝ),
      HasCompactSupport g ∧ ContDiff ℝ (m + 2 : ℕ) g ∧
      (∃ C, 0 ≤ C ∧ ∀ i ≤ m + 2, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ C) ∧
      (∀ (α : ℝ≥0) (X : Type*) [MetricSpace X],
        ContDiff ℝ m (compLeft (α := α) (X := X) g hL)) ∧
      0 < δ ∧ EqOn g G (thickening δ K) := by
  obtain ⟨g, hg, hc, heq⟩ := hK.exists_contDiff_eventuallyEq (m + 2) hG
  obtain ⟨L, hL⟩ := hg.lipschitzWith_of_hasCompactSupport hc (by positivity)
  have hsub : K ⊆ interior {y | g y = G y} := fun y hy ↦
    mem_interior_iff_mem_nhds.mpr (heq y hy)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  obtain ⟨C, hC0, hC⟩ := hc.exists_bound_iteratedFDeriv_of_contDiff hg
  exact ⟨g, L, hL, δ, hc, hg, ⟨C, hC0, hC⟩,
    fun _ _ _ ↦ contDiff_compLeft hL hg fun i _ hi ↦ ⟨C, hC i hi⟩, hδ,
    fun y hy ↦ interior_subset (hthick hy)⟩

end TauCeti.HolderSpace
