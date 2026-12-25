/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Affine
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.Subordinator
import TauCeti.MeasureTheory.Measure.Update

/-!
# Examples: which Lévy processes are subordinators

The criterion `TauCeti.IsLevyProcess.ae_monotone_iff` on three Lévy processes, where the drift that
decides is `b - ∫_{(0, 1]} x dν` and not `b`, and a Lévy process in law for which it fails.

* A Lévy process with the triplet `(r, 0, r δ₁)` of a Poisson process has almost surely
  nondecreasing paths: the drift that remains is `r - r = 0`.
* The compensated Poisson process `X t - r t` has the triplet `(0, 0, r δ₁)`. The drift that
  remains is `-r`, so for `r > 0` its paths are not almost surely nondecreasing, although `b = 0`.
* The drift `t ↦ -t` has the triplet `(-1, 0, 0)`, and its paths are not almost surely
  nondecreasing.
* Changing the value of a Poisson process to `-1` at a random time whose law has no atoms gives a
  Lévy process in law whose triplet satisfies the four conditions and almost none of whose paths is
  nondecreasing. So the criterion fails without the càdlàg paths of a Lévy process.

The criterion is also restated with the conditions on the Lévy measure written as `ν (-∞, 0] = 0`
and `∫⁻ min 1 x dν < ∞`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 21.5.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.Subordinator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet} {r : ℝ≥0}

/-- The criterion with the conditions on the Lévy measure written as `ν (-∞, 0] = 0` and
`∫⁻ min 1 x dν < ∞`. -/
example (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) ↔ T.gaussVar = 0 ∧ T.levyMeasure (Iic 0) = 0 ∧
      ∫⁻ x, ENNReal.ofReal (min 1 x) ∂T.levyMeasure < ∞ ∧
      0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure := by
  -- A Lévy measure has no atom at `0`.
  have hIic : T.levyMeasure (Iic 0) = 0 ↔ ∀ᵐ x ∂T.levyMeasure, 0 ≤ x := by
    rw [← Iio_union_right, measure_union_null_iff, and_iff_left T.measure_zero, ae_iff]
    simp only [not_le, Iio_def]
  rw [hX.ae_monotone_iff hT, hIic]
  refine and_congr_right fun _ ↦ and_congr_right fun hν ↦ and_congr_left fun _ ↦ ?_
  rw [← hasFiniteIntegral_iff_ofReal (hν.mono fun x hx ↦ le_min zero_le_one hx)]
  exact and_iff_right (by fun_prop)

/-- **The Poisson process.** The triplet `(r, 0, r δ₁)` satisfies the four conditions: the drift
that remains is `r - r = 0`. A Lévy process with this triplet has almost surely nondecreasing
paths. -/
example (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω := by
  refine (hX.ae_monotone_iff hT).2 ⟨LevyTriplet.poisson_gaussVar r, ?_⟩
  rw [LevyTriplet.poisson_levyMeasure]
  exact ⟨Measure.ae_smul_measure (by simp) r, (integrable_dirac (by simp)).smul_measure_nnreal,
    by simp [setIntegral_dirac, NNReal.smul_def]⟩

/-- **The compensated Poisson process.** If `X` is a Lévy process with the triplet `(r, 0, r δ₁)`,
`r > 0`, then `X t - r t` has the triplet `(0, 0, r δ₁)`, whose drift is nonnegative, and its paths
are not almost surely nondecreasing: the drift that remains is `-r`. -/
example (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) (LevyTriplet.poisson r)) (hr : 0 < r) :
    ∃ T : LevyTriplet, HasLevyTriplet (P.map fun ω ↦ X 1 ω - r * (1 : ℝ≥0)) T ∧
      T.drift = 0 ∧ T.gaussVar = 0 ∧ T.levyMeasure = r • Measure.dirac 1 ∧
      ¬ ∀ᵐ ω ∂P, Monotone fun t : ℝ≥0 ↦ X t ω - r * t := by
  have hY : IsLevyProcess (fun t ω ↦ X t ω - r * t) P := by
    simpa [neg_add_eq_sub] using hX.affine (-r) 1
  let T := (LevyTriplet.poisson r).mapAffine one_ne_zero (-r)
  have hYT : HasLevyTriplet (P.map fun ω ↦ X 1 ω - r * (1 : ℝ≥0)) T := by
    have h := hT.map_mul_add one_ne_zero (-r : ℝ)
    rw [Measure.map_map (by fun_prop) (hX.measurable 1)] at h
    simpa [Function.comp_def, ← sub_eq_add_neg] using h
  have hb : T.drift = 0 := by simp [T]
  have hσ : T.gaussVar = 0 := by simp [T, LevyTriplet.mapAffine_gaussVar]
  have hν : T.levyMeasure = r • Measure.dirac 1 := by simp [T]
  refine ⟨T, hYT, hb, hσ, hν, fun h ↦ ?_⟩
  have hdrift : (r : ℝ) ≤ 0 := by
    simpa [hb, hν, setIntegral_dirac, NNReal.smul_def] using ((hY.ae_monotone_iff hYT).1 h).2.2.2
  exact hdrift.not_gt (NNReal.coe_pos.2 hr)

/-- **Negative drift.** The Lévy process `t ↦ -t` has the triplet `(-1, 0, 0)`, whose drift is
negative, and its paths are not almost surely nondecreasing. -/
example [IsProbabilityMeasure P] : ¬ ∀ᵐ _ω : Ω ∂P, Monotone fun t : ℝ≥0 ↦ (-1 : ℝ) * t := fun h ↦ by
  have hdrift := (((IsLevyProcess.drift (P := P) (-1)).ae_monotone_iff
    (T := LevyTriplet.gaussian (-1) 0) (by simp)).1 h).2.2.2
  norm_num at hdrift

/-- **The càdlàg paths matter.** Let `X` be a Poisson process of rate `r` and `U` a random time
whose law has no atoms, for example a uniform time independent of `X`. The process `Y` equal to `X`
except at the time `U`, where it is `-1`, is a Lévy process in law with the triplet `(r, 0, r δ₁)`,
which satisfies the four conditions. Almost none of its paths is nondecreasing, since
`Y U = -1 < 0 = Y 0`. -/
example {ℱ : Filtration ℝ≥0 mΩ} (hX : Probability.IsFilteredPoissonProcess ℱ r X P)
    {U : Ω → ℝ≥0} (hU : Measurable U) (hU₀ : ∀ t, P (U ⁻¹' {t}) = 0) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Function.update (X · ω) (U ω) (-1) t
    IsLevyProcessInLaw Y P ∧ HasLevyTriplet (P.map (Y 1)) (LevyTriplet.poisson r) ∧
      ∀ᵐ ω ∂P, ¬ Monotone fun t ↦ Y t ω := by
  intro Y
  refine ⟨hX.isLevyProcessInLaw.update hU hU₀ measurable_const, ?_, ?_⟩
  · rw [Measure.map_congr (update_ae_eq_of_measure_zero X U (fun _ ↦ -1) (hU₀ 1))]
    simpa using hasLevyTriplet_poisson_iff.2 (hX.hasLaw_eval 1).map_eq
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hU₀ 0), hX.eval_zero_ae_eq_zero]
      with ω hω h0 hmono
    have h := hmono (zero_le : 0 ≤ U ω)
    simp only [Y, Function.update_self, Function.update_of_ne (Ne.symm hω), h0] at h
    norm_num at h

end TauCeti.Examples.Subordinator
