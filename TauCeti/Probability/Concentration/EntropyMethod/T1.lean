/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# The transportation inequality `T₁`

A measure `μ` on an extended pseudometric space satisfies the transportation inequality `T₁(C)`
when `W₁(ν, μ) ≤ √(2 C D(ν ‖ μ))` for every probability measure `ν` of finite relative entropy with
respect to `μ`: the `1`-Wasserstein distance to `μ` is controlled by the relative entropy. This
file gives the definition and its elementary API; the Bobkov–Götze characterization by
sub-Gaussian concentration is in `TauCeti.Probability.Concentration.EntropyMethod.BobkovGotze`.

## Main definitions

* `TauCeti.SatisfiesT1`: the transportation inequality `T₁(C)`, stated as
  `W₁(ν, μ)² ≤ 2 C D(ν ‖ μ)` in `ℝ≥0∞` for the probability measures `ν` of finite relative
  entropy.

## Main results

* `TauCeti.SatisfiesT1.apply`: the bound for one probability measure `ν` of finite relative
  entropy.
* `TauCeti.SatisfiesT1.mono`: `T₁(C)` implies `T₁(C')` for `C ≤ C'`.
* `TauCeti.satisfiesT1_iff_le_sqrt`: the square root form of `T₁(C)`.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0}

/-- A measure `μ` satisfies the **transportation inequality** `T₁(C)` when
`W₁(ν, μ)² ≤ 2 C D(ν ‖ μ)` for every probability measure `ν` of finite relative entropy with
respect to `μ`, with `W₁` the `1`-Wasserstein distance and all quantities in `ℝ≥0∞`.

For `C > 0` the restriction to finite relative entropy changes nothing, since the right side is
`∞` otherwise. For `C = 0` it keeps the inequality meaningful: in `ℝ≥0∞`, `2 * 0 * ∞ = 0`, so
without it `T₁(0)` would demand `W₁(ν, μ) = 0` for every `ν`, the singular ones included. -/
def SatisfiesT1 (μ : Measure X) (C : ℝ≥0) : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
    wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ

/-- The transportation inequality `T₁(C)`, unfolded. -/
theorem satisfiesT1_def :
    SatisfiesT1 μ C ↔ ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ :=
  Iff.rfl

/-- Under `T₁(C)`, every probability measure `ν` of finite relative entropy with respect to `μ`
satisfies `W₁(ν, μ)² ≤ 2 C D(ν ‖ μ)`. -/
theorem SatisfiesT1.apply (h : SatisfiesT1 μ C) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : klDiv ν μ ≠ ∞) : wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ :=
  satisfiesT1_def.1 h ν inferInstance hν

/-- The transportation inequality `T₁(C)` implies `T₁(C')` for `C ≤ C'`. -/
theorem SatisfiesT1.mono {C' : ℝ≥0} (h : SatisfiesT1 μ C) (hC : C ≤ C') : SatisfiesT1 μ C' :=
  satisfiesT1_def.2 fun _ _ hfin ↦ (h.apply hfin).trans (by gcongr)

/-- The transportation inequality `T₁(C)` in square root form:
`W₁(ν, μ) ≤ √(2 C D(ν ‖ μ))` for every probability measure `ν` of finite relative entropy. -/
theorem satisfiesT1_iff_le_sqrt :
    SatisfiesT1 μ C ↔ ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 1 ν μ ≤ ENNReal.ofReal √(2 * C * (klDiv ν μ).toReal) := by
  refine forall₃_congr fun ν _ hν ↦ ?_
  have h2 : 2 * (C : ℝ≥0∞) * klDiv ν μ = ENNReal.ofReal √(2 * C * (klDiv ν μ).toReal) ^ 2 := by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_toReal hν, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  rw [h2, ENNReal.pow_le_pow_left_iff two_ne_zero]

end TauCeti
