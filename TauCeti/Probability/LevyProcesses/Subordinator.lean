/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LaplaceExponent
public import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Probability.InfinitelyDivisible.HalfLine
import TauCeti.Probability.Process.MonotoneAE

/-!
# Lévy processes with nondecreasing paths

Let `X` be a Lévy process whose law at time `1` has the triplet `T = (b, σ², ν)`. Almost every path
of `X` is nondecreasing if and only if

* `σ² = 0`;
* `ν` is carried by `[0, ∞)`;
* `ν` integrates `min 1 x`;
* `b - ∫_{(0, 1]} x dν ≥ 0`.

A Lévy process with nondecreasing paths is a **subordinator**.

If the paths are nondecreasing, then `X 1 ≥ X 0 = 0` almost surely, and the four conditions hold
because they characterise the laws on `[0, ∞)`
(`TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero_iff`).

Conversely, the four conditions pass to the triplet `t • T` of the law of `X t`, so every `X t` is
almost surely nonnegative. Applied to the increments, which are stationary, this gives `X s ≤ X t`
almost surely for each pair `s ≤ t`; up to here `X` may be any Lévy process in law. The paths of a
Lévy process are almost surely càdlàg, and right continuity then makes almost every path
nondecreasing (`TauCeti.Probability.ae_monotone_of_ae_le_of_isRightContinuous`). Right continuity
cannot be dropped: under the uniform law on `[0, 1]`, the process `1{u = t}` of
`TauCeti.exists_isLevyProcessInLaw_forall_not_isRightContinuous` is a Lévy process in law whose
laws are all `δ₀`, with triplet `(0, 0, 0)`, but almost none of its paths is monotone.

The Laplace transforms need no condition on the paths. If `X` is a Lévy process in law and
`X 1 ≥ 0` almost surely, then `E e^{-s X_t} = exp (-t Φ_T(s))` for all `s, t ≥ 0`, where

`Φ_T(s) = (b - ∫_{(0, 1]} x dν) s + ∫ (1 - e^{-s x}) dν`

is the Laplace exponent `TauCeti.laplaceExponent` of the triplet. The hypothesis `X 1 ≥ 0` cannot be
dropped: Brownian motion has the triplet `(0, 1, 0)`, for which `Φ_T = 0`, while
`E e^{-s B_t} = e^{s² t / 2}`. Nor can `s ≥ 0`: if `X 1` is exponential of mean `1`, then
`e^{2 X 1}` is not integrable, so at `s = -2`, `t = 1` the left side is the Bochner integral `0`,
while the right side is positive.

## Main results

* `TauCeti.IsLevyProcessInLaw.map_eval_Iio_zero_eq_zero`: under the four conditions, the law of
  each `X t` does not charge `(-∞, 0)`.
* `TauCeti.IsLevyProcessInLaw.ae_le_of_le`: under the four conditions, `X s ≤ X t` almost surely
  for `s ≤ t`.
* `TauCeti.IsLevyProcessInLaw.forall_ae_le_iff`: a Lévy process in law satisfies `X s ≤ X t`
  almost surely for each pair `s ≤ t` if and only if the triplet satisfies the four conditions.
* `TauCeti.IsLevyProcessInLaw.forall_ae_le_iff_map_eval_Iio_zero_eq_zero`: a Lévy process in law
  satisfies `X s ≤ X t` almost surely for each pair `s ≤ t` if and only if the law of `X t` does
  not charge `(-∞, 0)`, for any one time `t ≠ 0`.
* `TauCeti.IsLevyProcess.ae_monotone`: under the four conditions, almost every path of a Lévy
  process is nondecreasing.
* `TauCeti.IsLevyProcess.ae_monotone_iff`: almost every path of a Lévy process is nondecreasing if
  and only if the triplet satisfies the four conditions.
* `TauCeti.IsLevyProcess.ae_monotone_iff_map_eval_Iio_zero_eq_zero`: almost every path of a Lévy
  process is nondecreasing if and only if the law of `X t` does not charge `(-∞, 0)`, for any one
  time `t ≠ 0`.
* `TauCeti.IsLevyProcessInLaw.integral_exp_neg`: if `X 1 ≥ 0` almost surely, then
  `E e^{-s X_t} = exp (-t Φ_T(s))` for all `s, t ≥ 0`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorems 21.5 and 24.11.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace TauCeti

/-- Under the four subordinator conditions on the triplet `T` of the law of `X 1`, the law of
`X t`, whose triplet is `t • T`, does not charge `(-∞, 0)`. -/
theorem IsLevyProcessInLaw.map_eval_Iio_zero_eq_zero (hX : IsLevyProcessInLaw X P)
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
  · rw [LevyTriplet.smul_drift_sub_integral]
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
  have h := hX.map_eval_Iio_zero_eq_zero hT hσ hν hint hb (t - s)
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
    ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω :=
  Probability.ae_monotone_of_ae_le_of_isRightContinuous
    (fun _ _ hst ↦ hX.ae_le_of_le hT hσ hν hint hb hst)
    (hX.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)

/-- **The subordinator conditions for a Lévy process in law.** Let `X` be a Lévy process in law and
`(b, σ², ν)` the triplet of the law of `X 1`. Then `X s ≤ X t` almost surely for each pair of times
`s ≤ t` if and only if `σ² = 0`, `ν` is carried by `[0, ∞)` and integrates `min 1 x`, and
`b - ∫_{(0, 1]} x dν ≥ 0`. The exceptional event may depend on `s` and `t`; see
`TauCeti.IsLevyProcess.ae_monotone_iff` for the paths. -/
theorem IsLevyProcessInLaw.forall_ae_le_iff (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ s t, s ≤ t → ∀ᵐ ω ∂P, X s ω ≤ X t ω) ↔ T.gaussVar = 0 ∧ (∀ᵐ x ∂T.levyMeasure, 0 ≤ x) ∧
      Integrable (fun x ↦ min 1 x) T.levyMeasure ∧
      0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure := by
  refine ⟨fun h ↦ hT.measure_Iio_zero_eq_zero_iff.1 ?_,
    fun ⟨hσ, hν, hint, hb⟩ _ _ hst ↦ hX.ae_le_of_le hT hσ hν hint hb hst⟩
  rw [Measure.map_apply (hX.measurable 1) measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h 0 1 zero_le_one, hX.ae_eval_zero] with ω h01 h0
  rwa [mem_preimage, notMem_Iio, ← h0]

/-- **Characterisation of subordinators.** Let `X` be a Lévy process and `(b, σ², ν)` the triplet of
the law of `X 1`. Almost every path of `X` is nondecreasing if and only if `σ² = 0`, `ν` is carried
by `[0, ∞)` and integrates `min 1 x`, and `b - ∫_{(0, 1]} x dν ≥ 0`. -/
theorem IsLevyProcess.ae_monotone_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) ↔ T.gaussVar = 0 ∧ (∀ᵐ x ∂T.levyMeasure, 0 ≤ x) ∧
      Integrable (fun x ↦ min 1 x) T.levyMeasure ∧
      0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure :=
  ⟨fun h ↦ (hX.forall_ae_le_iff hT).1 fun _ _ hst ↦ h.mono fun _ hω ↦ hω hst,
    fun ⟨hσ, hν, hint, hb⟩ ↦ hX.ae_monotone hT hσ hν hint hb⟩

/-- **Subordinators, by the sign of one value.** A Lévy process in law satisfies `X r ≤ X s`
almost surely for each pair of times `r ≤ s` if and only if the law of `X t` does not charge
`(-∞, 0)`, for any one time `t ≠ 0`. -/
theorem IsLevyProcessInLaw.forall_ae_le_iff_map_eval_Iio_zero_eq_zero
    (hX : IsLevyProcessInLaw X P) {t : ℝ≥0} (ht : t ≠ 0) :
    (∀ r s, r ≤ s → ∀ᵐ ω ∂P, X r ω ≤ X s ω) ↔ P.map (X t) (Iio 0) = 0 := by
  obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
  refine ⟨fun h ↦ ?_, fun h0 ↦ (hX.forall_ae_le_iff hT).2 ?_⟩
  · obtain ⟨hσ, hν, hint, hb⟩ := (hX.forall_ae_le_iff hT).1 h
    exact hX.map_eval_Iio_zero_eq_zero hT hσ hν hint hb t
  · rcases (hX.hasLevyTriplet_map hT t).measure_Iio_zero_eq_zero_iff.1 h0 with ⟨hσ, hν, hint, hb⟩
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
    have htinf : (t : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [LevyTriplet.smul_gaussVar, mul_eq_zero] at hσ
      exact hσ.resolve_left ht
    · rw [LevyTriplet.smul_levyMeasure] at hν
      exact (Measure.ae_smul_measure_iff ht).1 hν
    · rw [LevyTriplet.smul_levyMeasure] at hint
      have hint' : Integrable (fun x ↦ min 1 x) ((t : ℝ≥0∞) • T.levyMeasure) := by
        simpa using hint
      exact (integrable_smul_measure ht0 htinf).1 hint'
    · rw [LevyTriplet.smul_drift_sub_integral] at hb
      exact (mul_nonneg_iff_of_pos_left htpos).1 hb

/-- **Subordinators, by the sign of one value.** Almost every path of a Lévy process is
nondecreasing if and only if the law of `X t` does not charge `(-∞, 0)`, for any one time
`t ≠ 0`. -/
theorem IsLevyProcess.ae_monotone_iff_map_eval_Iio_zero_eq_zero (hX : IsLevyProcess X P)
    {t : ℝ≥0} (ht : t ≠ 0) :
    (∀ᵐ ω ∂P, Monotone fun s ↦ X s ω) ↔ P.map (X t) (Iio 0) = 0 := by
  obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
  rw [hX.ae_monotone_iff hT, ← hX.forall_ae_le_iff hT,
    hX.forall_ae_le_iff_map_eval_Iio_zero_eq_zero ht]

/-- **The Laplace transform of a subordinator.** Let `X` be a Lévy process in law and `T` the
triplet of the law of `X 1`. If `X 1 ≥ 0` almost surely, then `E e^{-s X_t} = exp (-t Φ_T(s))` for
all `t ≥ 0` and `s ≥ 0`, where `Φ_T` is the Laplace exponent `TauCeti.laplaceExponent`. -/
theorem IsLevyProcessInLaw.integral_exp_neg (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (h0 : ∀ᵐ ω ∂P, 0 ≤ X 1 ω) (t : ℝ≥0) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * X t ω)) ∂P = Real.exp (-(t * laplaceExponent T s)) := by
  -- The law of `X 1` does not charge `(-∞, 0)`, so neither does the law of `X t`.
  have h1 : P.map (X 1) (Iio 0) = 0 := by
    rw [Measure.map_apply (hX.measurable 1) measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    exact h0.mono fun _ hω ↦ notMem_Iio.2 hω
  obtain ⟨hσ, hν, hint, hb⟩ := hT.measure_Iio_zero_eq_zero_iff.1 h1
  have ht := hX.map_eval_Iio_zero_eq_zero hT hσ hν hint hb t
  rw [← laplaceExponent_smul, ← (hX.hasLevyTriplet_map hT t).integral_exp_neg ht hs,
    integral_map (hX.aemeasurable t) (by fun_prop)]

end TauCeti
