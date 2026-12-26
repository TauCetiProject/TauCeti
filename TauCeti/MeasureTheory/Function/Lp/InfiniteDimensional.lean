/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.NatEmbedding
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# `Lᵖ` of an infinite Hausdorff space is infinite dimensional

A locally finite measure that is positive on nonempty open sets, on an infinite Hausdorff space,
has infinite-dimensional `Lᵖ` spaces (`TauCeti.not_finiteDimensional_Lp_of_infinite`): the space
contains infinitely many pairwise disjoint nonempty open sets, and shrinking them gives disjoint
sets of finite positive measure. This applies to the Riemannian volume of a manifold of positive
dimension.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X E : Type*} (𝕜 : Type*) [TopologicalSpace X] [T2Space X] [Infinite X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [Nontrivial E]

/-- **Infinite-dimensional `Lᵖ` spaces.** On an infinite Hausdorff space, let `μ` be a locally
finite measure that is positive on nonempty open sets. Then `Lᵖ(μ; E)` is infinite dimensional for
every exponent `p` and every nonzero `E`. -/
theorem not_finiteDimensional_Lp_of_infinite [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (μ : Measure X) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    (p : ℝ≥0∞) : ¬ FiniteDimensional 𝕜 (Lp E p μ) := by
  obtain ⟨U, hUinf, hU, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (X := X)
  choose x hx using fun n ↦ (hUinf n).nonempty
  choose V hxV hV hVtop using fun n ↦ μ.exists_isOpen_measure_lt_top (x n)
  refine not_finiteDimensional_Lp_of_pairwise_disjoint (s := fun n ↦ U n ∩ V n)
    (fun n ↦ ((hU n).inter (hV n)).measurableSet)
    (fun n ↦ ((measure_mono inter_subset_right).trans_lt (hVtop n)).ne)
    (fun n ↦ (((hU n).inter (hV n)).measure_pos μ ⟨x n, hx n, hxV n⟩).ne') fun m n hmn ↦ ?_
  exact (hd hmn).mono inter_subset_left inter_subset_left

end TauCeti
