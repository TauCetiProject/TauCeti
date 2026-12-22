/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Triplet
import Mathlib.Data.NNRat.Encodable
import TauCeti.Probability.InfinitelyDivisible.HalfLine
import TauCeti.Topology.Instances.NNRat
import TauCeti.Topology.Order.Cadlag

/-!
# Lévy processes with nondecreasing paths

Let `X` be a Lévy process in law whose law at time `1` has the triplet `T = (b, σ², ν)`, and
suppose that

* `σ² = 0`;
* `ν` is carried by `[0, ∞)`;
* `ν` integrates `min 1 x`;
* `b - ∫_{(0, 1]} x dν ≥ 0`.

These four conditions pass to the triplet `t • T` of the law of `X t`, so every `X t` is almost
surely nonnegative (`TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero`). Applied to the increments,
which are stationary, this gives `X s ≤ X t` almost surely for each pair `s ≤ t`. For a Lévy
process, whose paths are almost surely càdlàg, the countably many rational pairs and right
continuity then make almost every path nondecreasing. A Lévy process with nondecreasing paths is a
**subordinator**.

The four conditions are also necessary for nondecreasing paths; that converse is not proved here.
Right continuity cannot be dropped: under the uniform law on `[0, 1]`, the process `1{u = t}` of
`TauCeti.exists_isLevyProcessInLaw_forall_not_isRightContinuous` is a Lévy process in law whose
laws are all `δ₀`, with triplet `(0, 0, 0)`, but almost none of its paths is monotone.

## Main results

* `TauCeti.IsLevyProcessInLaw.ae_le_of_le`: under the four conditions, `X s ≤ X t` almost surely
  for `s ≤ t`.
* `TauCeti.IsLevyProcess.ae_monotone`: under the four conditions, almost every path of a Lévy
  process is nondecreasing.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 21.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace TauCeti

/-- Under the four subordinator conditions on the triplet `T` of the law of `X 1`, the law of
`X t`, whose triplet is `t • T`, does not charge `(-∞, 0)`. -/
private theorem IsLevyProcessInLaw.map_eval_Iio_zero (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure)
    (hb : 0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) (t : ℝ≥0) :
    P.map (X t) (Iio 0) = 0 := by
  refine (hX.hasLevyTriplet_map hT t).measure_Iio_zero_eq_zero ?_ ?_ ?_ ?_
  · rw [LevyTriplet.smul_gaussVar, hσ, mul_zero]
  · rw [LevyTriplet.smul_levyMeasure]
    exact Measure.ae_smul_measure hν t
  · rw [LevyTriplet.smul_levyMeasure]
    exact hint.smul_measure_nnreal
  · rw [LevyTriplet.smul_drift, LevyTriplet.smul_levyMeasure, Measure.restrict_smul,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub]
    exact mul_nonneg t.coe_nonneg hb

/-- Under the four subordinator conditions on the triplet `(b, σ², ν)` of the law of `X 1`
(`σ² = 0`, `ν` carried by `[0, ∞)` and integrating `min 1 x`, and `b - ∫_{(0, 1]} x dν ≥ 0`), a
Lévy process in law satisfies `X s ≤ X t` almost surely for each pair of times `s ≤ t`. -/
theorem IsLevyProcessInLaw.ae_le_of_le (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure)
    (hb : 0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, X s ω ≤ X t ω := by
  -- The increment `X t - X s` has the law of `X (t - s)`.
  have hlaw := hX.map_eval_add_sub s (t - s)
  rw [add_tsub_cancel_of_le hst] at hlaw
  have h := hX.map_eval_Iio_zero hT hσ hν hint hb (t - s)
  rw [← hlaw, Measure.map_apply ((hX.measurable t).sub (hX.measurable s)) measurableSet_Iio] at h
  refine measure_mono_null (fun ω (hω : ¬X s ω ≤ X t ω) ↦ ?_) h
  simpa [sub_neg] using hω

/-- **Subordinators.** Under the four subordinator conditions on the triplet `(b, σ², ν)` of the
law of `X 1` (`σ² = 0`, `ν` carried by `[0, ∞)` and integrating `min 1 x`, and
`b - ∫_{(0, 1]} x dν ≥ 0`), almost every path of a Lévy process is nondecreasing. -/
theorem IsLevyProcess.ae_monotone (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure)
    (hb : 0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω := by
  -- Almost surely the path is nondecreasing along the countably many rational times.
  have hq : ∀ᵐ ω ∂P, ∀ q q' : ℚ≥0, q ≤ q' → X q ω ≤ X q' ω :=
    ae_all_iff.2 fun q ↦ ae_all_iff.2 fun q' ↦ by
      by_cases hqq : q ≤ q'
      · exact (hX.ae_le_of_le hT hσ hν hint hb (NNRat.cast_le.2 hqq)).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h ↦ absurd h hqq
  filter_upwards [hq, hX.ae_isCadlag] with ω hω hc
  refine hc.isRightContinuous.monotone_of_dense NNRat.denseRange_cast_nnreal ?_
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hqq
  exact hω q q' (NNRat.cast_le.1 hqq)

end TauCeti
