/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic
import TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.StrongType

/-!
# The strong type bound of the maximal function for doubling measures

Let `μ` be a doubling measure with constant `D` (`TauCeti.IsDoubling`) on a pseudometric space
with measurable open sets. The
uncentred maximal function `M_u f` (`TauCeti.uncenteredMaximalFunction`) is bounded on `Lᵖ` for
`1 < p ≤ ∞`:

`‖M_u f‖_p ≤ D ^ (2 / p) p / (p - 1) ‖f‖_p` for `1 < p < ∞`, and `‖M_u f‖_∞ ≤ ‖f‖_∞`.

If `D = 0`, then `M_u f = 0` everywhere. For `D > 0` and finite `p`, we interpolate using
`TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_weakType`, between the weak type `(1, 1)` bound
`t μ({M_u f > t}) ≤ D² ‖f‖₁` (`TauCeti.mul_meas_lt_uncenteredMaximalFunction_le`) and the bound
`M_u f ≤ ‖f‖_∞`. No hypothesis is needed on `f`, and none on `μ` beyond doubling.

## Main results

* `TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_isDoubling`: the strong type bound with the
  explicit constant `D ^ (2 / p) p / (p - 1)`, for `1 < p < ∞`.
* `TauCeti.exists_eLpNorm_uncenteredMaximalFunction_le`: for `1 < p ≤ ∞` and every `D`, a constant
  `C(D, p)` bounding `M_u` on `Lᵖ` uniformly over all locally finite, open-positive doubling
  measures with constant `D` on metric Borel spaces (in a fixed universe). For finite `p` the
  previous theorem gives the same constant without local finiteness and open positivity.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III, Théorème 2.4.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

universe u

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

variable [TopologicalSpace F] [ContinuousENorm F] [OpensMeasurableSpace X]

/-- **The strong type bound of the uncentred maximal function for doubling measures.** For a
doubling measure `μ` with constant `D` on a pseudometric space with measurable open sets and
for `1 < p < ∞`,

`‖M_u f‖_p ≤ D ^ (2 / p) p / (p - 1) ‖f‖_p`.

No hypothesis is needed on `f`. -/
theorem eLpNorm_uncenteredMaximalFunction_le_of_isDoubling (hD : IsDoubling μ D) (f : X → F)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredMaximalFunction μ f) p μ ≤
      ENNReal.ofReal ((D : ℝ) ^ (2 / p.toReal) * (p.toReal / (p.toReal - 1))) * eLpNorm f p μ := by
  rcases eq_or_ne D 0 with rfl | hD0
  · simp [uncenteredMaximalFunction_eq_zero_of_isDoubling_zero hD f]
  convert eLpNorm_uncenteredMaximalFunction_le_of_weakType (A := D ^ 2)
    Measure.AbsolutelyContinuous.rfl (pow_ne_zero 2 hD0) (fun g _ c => ?_) f hp
    hp_top using 4
  · rw [NNReal.coe_pow, ← Real.rpow_natCast, ← Real.rpow_mul D.coe_nonneg, Nat.cast_ofNat,
      mul_one_div]
  · simpa using mul_meas_lt_uncenteredMaximalFunction_le hD g c

/-- **The strong type bound with a uniform constant**, for `1 < p ≤ ∞`: for every `D` there is a
constant `C(D, p)` with `‖M_u f‖_p ≤ C(D, p) ‖f‖_p` for every locally finite, open-positive doubling
measure with constant `D` on a metric Borel space (in a fixed universe) and every complex-valued
`f ∈ Lᵖ`. For `p < ∞` see `TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_isDoubling`, which gives
an explicit constant and needs neither local finiteness nor open positivity. For `p = ∞` the bound
holds with constant `1`, by `TauCeti.eLpNorm_top_uncenteredMaximalFunction_le`. -/
theorem exists_eLpNorm_uncenteredMaximalFunction_le (D : ℝ≥0) {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure],
        IsDoubling μ D → ∀ f : X → ℂ, MemLp f p μ →
        eLpNorm (uncenteredMaximalFunction μ f) p μ ≤ C * eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact ⟨1, fun _ f _ ↦ by simpa using eLpNorm_top_uncenteredMaximalFunction_le f⟩
  refine ⟨((D : ℝ) ^ (2 / p.toReal) * (p.toReal / (p.toReal - 1))).toNNReal,
    fun hD f _ ↦ ?_⟩
  exact eLpNorm_uncenteredMaximalFunction_le_of_isDoubling hD f hp hp_top

end TauCeti
