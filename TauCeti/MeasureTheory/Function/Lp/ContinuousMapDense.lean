/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Approximating `Lᵖ` by functions in every `L^q`

For a finite weakly regular measure on a normal space, bounded continuous functions are dense in
`Lᵖ` for `p < ∞` (Mathlib's `MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le`), and a
bounded function lies in every `L^q` of a finite measure. So every `f ∈ Lᵖ` is within any
`ε > 0` of some `g ∈ Lᵖ` that also lies in a prescribed `L^q`
(`MeasureTheory.Lp.exists_memLp_enorm_sub_le`). This is how an inequality proved on
`Lᵖ ∩ L^q`, for instance on `Lᵖ ∩ L²` by Fourier methods, is extended to all of `Lᵖ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} [TopologicalSpace α] [NormalSpace α] [MeasurableSpace α] [BorelSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ] [μ.WeaklyRegular]
  {p : ℝ≥0∞}

/-- **`Lᵖ ∩ L^q` is dense in `Lᵖ`** for a finite weakly regular measure and `p < ∞`: every
`f ∈ Lᵖ` is within `ε` of some `g ∈ Lᵖ` that also lies in `L^q`. One can take `g` bounded and
continuous. -/
theorem exists_memLp_enorm_sub_le (hp : p ≠ ∞) (q : ℝ≥0∞) (f : Lp E p μ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ g : Lp E p μ, MemLp g q μ ∧ ‖f - g‖ₑ ≤ ε := by
  obtain ⟨G, hfG, hGp⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le hp hε
  have hGq : MemLp G q μ := (memLp_top_of_bound hGp.aestronglyMeasurable ‖G‖
    (.of_forall G.norm_coe_le_norm)).mono_exponent le_top
  refine ⟨hGp.toLp G, hGq.ae_eq hGp.coeFn_toLp.symm, ?_⟩
  rw [Lp.eNorm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (.sub .rfl hGp.coeFn_toLp))]
  exact hfG

end MeasureTheory.Lp
