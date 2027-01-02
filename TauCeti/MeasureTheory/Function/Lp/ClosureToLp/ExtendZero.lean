/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Extension by zero from a compact set of finite measure to `Lᵖ`

Let `s` be a compact null-measurable set of finite measure. The extension by zero of a continuous
function on `s` is bounded and vanishes off `s`, so it lies in `Lᵖ(μ)` for every `p`, although `μ`
need not be finite. This gives a continuous linear map `ContinuousMap.extendZeroToLpL` from
`C(s, F)` to `Lᵖ(μ; F)`. For `p = ∞` no finiteness is needed, and the map is
`ContinuousMap.extendZeroToLpTopL` (`ContinuousMap.extendZeroToLpL_top_eq_extendZeroToLpTopL`).

Composed with a superposition operator into `C(s, F)`, which is `C^n` as soon as its integrand is,
with no integrability or growth condition, it gives a `C^n` operator with values in `Lᵖ`.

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
  (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The extension by zero of the continuous functions on a compact null-measurable set `s` of finite
measure, as a continuous linear map to `Lᵖ`: the pairing `ContinuousLinearMap.extendZeroHolderL` for
the scalar multiplication, with the indicator function of a measurable set that contains `s` and has
the same measure. -/
def extendZeroToLpL (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) : C(s, F) →L[𝕜] Lp F p μ :=
  ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] F →L[𝕜] F).flip.extendZeroHolderL hs p).flip
    (indicatorConstLp p (measurableSet_toMeasurable μ s) ((measure_toMeasurable s).trans_ne hμs)
      (1 : 𝕜))

/-- The class of `u` in `Lᵖ` is represented by the extension of `u` by zero. -/
theorem coeFn_extendZeroToLpL (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) (u : C(s, F)) :
    extendZeroToLpL 𝕜 p hs hμs u =ᵐ[μ] u.extendZero := by
  filter_upwards [(ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] F →L[𝕜] F).flip.coeFn_extendZeroHolderL
      hs p u (indicatorConstLp p (measurableSet_toMeasurable μ s)
        ((measure_toMeasurable s).trans_ne hμs) (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (hs := measurableSet_toMeasurable μ s)
      (hμs := (measure_toMeasurable s).trans_ne hμs) (c := (1 : 𝕜))] with x h₁ h₂
  rw [extendZeroToLpL, ContinuousLinearMap.flip_apply, h₁, h₂, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem (subset_toMeasurable μ s hx), one_smul]
  · rw [u.extendZero_of_notMem hx, smul_zero]

/-- For `p = ∞`, the extension by zero to `Lᵖ` is `ContinuousMap.extendZeroToLpTopL`, which needs
no finiteness of the measure. -/
theorem extendZeroToLpL_top_eq_extendZeroToLpTopL (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) :
    (extendZeroToLpL 𝕜 ∞ hs hμs : C(s, F) →L[𝕜] Lp F ∞ μ) = extendZeroToLpTopL 𝕜 hs :=
  ContinuousLinearMap.ext fun u ↦ Lp.ext <|
    (coeFn_extendZeroToLpL 𝕜 ∞ hs hμs u).trans (coeFn_extendZeroToLpTopL 𝕜 hs u).symm

end ContinuousMap
