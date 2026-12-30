/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Extension by zero from a compact set of finite measure to `Lᵖ`

Let `s` be a compact set of finite measure. The extension by zero of a continuous function on `s`
is bounded and vanishes off `s`, so it lies in `Lᵖ(μ)` for every `p`, although `μ` need not be
finite. This gives a continuous linear map `ContinuousMap.extendZeroToLpL` from `C(s, F)` to
`Lᵖ(μ; F)`. For `p = ∞` no finiteness is needed, and the map is
`ContinuousMap.extendZeroToLpTopL`.

It turns superposition operators into spaces of continuous functions on a compact set, whose
smoothness needs only continuity, into operators with values in `Lᵖ`.

## Main definitions

* `ContinuousMap.extendZeroToLpL`: extension by zero as a continuous linear map to `Lᵖ(μ; F)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ContinuousMap

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {s : Set X} [CompactSpace s] {μ : Measure X} [NormedAddCommGroup F]

/-- The extension by zero of a continuous function on a compact measurable set of finite measure
lies in every `Lᵖ`. -/
theorem memLp_extendZero_of_measure_ne_top (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (u : C(s, F))
    (p : ℝ≥0∞) : MemLp u.extendZero p μ :=
  (u.memLp_top_extendZero hs.nullMeasurableSet).mono_exponent_of_measure_support_ne_top
    (fun _ hx ↦ u.extendZero_of_notMem hx) hμs le_top

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The extension by zero of the continuous functions on a compact measurable set of finite measure,
as a continuous linear map to `Lᵖ`. -/
def extendZeroToLpL (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : C(s, F) →L[𝕜] Lp F p μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.memLp_extendZero_of_measure_ne_top hs hμs p).toLp _
      map_add' := fun u v ↦ by
        simp only [extendZero_add]
        exact MemLp.toLp_add _ _
      map_smul' := fun c u ↦ by
        simp only [extendZero_smul, RingHom.id_apply]
        exact MemLp.toLp_const_smul _ _ }
    ‖indicatorConstLp p hs hμs (1 : ℝ)‖ fun u ↦ by
      rw [mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(u.memLp_extendZero_of_measure_ne_top hs hμs p).coeFn_toLp,
        indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := (1 : ℝ))] with x h₁ h₂
      rw [LinearMap.coe_mk, AddHom.coe_mk, h₁, h₂]
      by_cases hx : x ∈ s
      · simpa [hx] using u.norm_extendZero_le x
      · simp [hx]

/-- The class of `u` in `Lᵖ` is represented by the extension of `u` by zero. -/
theorem coeFn_extendZeroToLpL (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (u : C(s, F)) :
    extendZeroToLpL 𝕜 p hs hμs u =ᵐ[μ] u.extendZero :=
  (u.memLp_extendZero_of_measure_ne_top hs hμs p).coeFn_toLp

end ContinuousMap
