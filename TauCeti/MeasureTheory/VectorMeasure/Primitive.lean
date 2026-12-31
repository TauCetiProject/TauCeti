/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Finite-horizon Stieltjes measures of primitives

If the increments of a path `f` on `[a, b]` are the integrals of an integrable density `k`, that
is `∫_a^x k = f x - f a` for `x ∈ [a, b]`, then the finite-horizon Stieltjes measure
`BoundedVariationOn.vectorMeasureIcc` of `f` is Lebesgue measure on `(a, b]` with density `k`.
Integration against the path is then integration against `k(t) dt`.

## Main results

* `BoundedVariationOn.vectorMeasureIcc_eq_withDensityᵥ`: the Stieltjes measure of a primitive.
-/

public section

open MeasureTheory Set

namespace BoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f k : ℝ → E} {a b : ℝ}

/-- If `k` is integrable on `(a, b]` and `∫_a^x k = f x - f a` for every `x ∈ [a, b]`, then the
finite-horizon Stieltjes measure of `f` is Lebesgue measure on `(a, b]` with density `k`. -/
theorem vectorMeasureIcc_eq_withDensityᵥ (hf : BoundedVariationOn f (Icc a b)) (hab : a ≤ b)
    (hk : IntegrableOn k (Ioc a b)) (h : ∀ x ∈ Icc a b, ∫ t in a..x, k t = f x - f a) :
    hf.vectorMeasureIcc hab = (volume.restrict (Ioc a b)).withDensityᵥ k := by
  have hc : ContinuousOn f (Icc a b) := by
    have hK := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hk) left_mem_uIcc
    rw [uIcc_of_le hab] at hK
    exact (hK.add_const (f a)).congr fun x hx ↦ by simp [h x hx]
  symm
  refine (hf.eq_vectorMeasureIcc_iff hab (fun x hx ↦ (hc x hx).mono
    (Icc_subset_Icc_left hx.1)) _).2 ⟨?_, fun x hx ↦ ?_⟩
  · rw [restrict_withDensityᵥ hk measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_self]
  · rw [withDensityᵥ_apply hk measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hx.2),
      ← intervalIntegral.integral_of_le hx.1, h x hx]

end BoundedVariationOn
