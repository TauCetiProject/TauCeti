/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Affine
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet

/-!
# Examples: spectral positivity through the triplet

The criteria `TauCeti.IsLevyProcess.ae_forall_leftLim_le_iff` and `TauCeti.isSpectrallyPositive_iff`
on a Lévy process `N` with the triplet `(r, 0, r δ₁)`, that is, on a Poisson process of rate `r`
with almost surely càdlàg paths.

* For `c > 0`, `N t - c t` is spectrally positive: its Lévy measure is `r δ₁`, and the drift that
  remains is `(r - c) - r = -c < 0`.
* `N` is not spectrally positive: it has no negative jumps, but it meets the conditions for
  nondecreasing paths.
* For `r > 0`, `c t - N t` has the Lévy measure `r δ₋₁`, so its paths have negative jumps with
  positive probability, and it is not spectrally positive.

The criterion is also restated with the integrability of `min 1 x` written as
`∫⁻ min 1 x dν < ∞`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.SpectrallyPositive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X N : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet} {r : ℝ≥0}

/-- The criterion with the integrability of `min 1 x` written as `∫⁻ min 1 x dν < ∞`. -/
example (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T) :
    IsSpectrallyPositive X P ↔ T.levyMeasure (Iio 0) = 0 ∧
      ¬ (T.gaussVar = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 x) ∂T.levyMeasure < ∞ ∧
        0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) := by
  rw [isSpectrallyPositive_iff hX hT]
  refine and_congr_right fun hν ↦ ?_
  have hnn : 0 ≤ᵐ[T.levyMeasure] fun x ↦ min 1 x :=
    (measure_eq_zero_iff_ae_notMem.1 hν).mono fun x hx ↦ le_min zero_le_one (notMem_Iio.1 hx)
  rw [lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn]

/-- **The triplet of a Poisson process with drift.** Let `N` be a Poisson process of rate `r`. For
every real `c`, the law of `N 1 - c` has the triplet of the image of a Poisson law of mean `r` under
`x ↦ x - c`, that is, `(r - c, 0, r δ₁)`. -/
theorem hasLevyTriplet_map_poisson_sub_mul {ℱ : Filtration ℝ≥0 mΩ}
    (hN : IsFilteredPoissonProcess ℱ r N P) (c : ℝ) :
    HasLevyTriplet (P.map fun ω ↦ N 1 ω - c * (1 : ℝ≥0))
      ((LevyTriplet.poisson r).mapAffine one_ne_zero (-c)) := by
  have h := (hN.hasLevyTriplet_map_eval 1).map_mul_add one_ne_zero (-c)
  rw [Measure.map_map (by fun_prop) (hN.measurable 1)] at h
  simpa [Function.comp_def, ← sub_eq_add_neg] using h

/-- **A Poisson process with negative drift.** A Poisson process with almost surely càdlàg paths
minus a drift `c > 0` is spectrally positive. -/
theorem isSpectrallyPositive_poisson_sub_mul {ℱ : Filtration ℝ≥0 mΩ}
    (hN : IsFilteredPoissonProcess ℱ r N P) (hcad : ∀ᵐ ω ∂P, IsCadlag (N · ω)) {c : ℝ}
    (hc : 0 < c) : IsSpectrallyPositive (fun t ω ↦ N t ω - c * t) P := by
  have hX : IsLevyProcess (fun t ω ↦ N t ω - c * t) P := by
    simpa [neg_add_eq_sub] using
      (⟨hN.isLevyProcessInLaw, hcad⟩ : IsLevyProcess N P).affine (-c) 1
  refine (isSpectrallyPositive_iff hX (hasLevyTriplet_map_poisson_sub_mul hN c)).2
    ⟨by simp, fun h ↦ ?_⟩
  have hdrift : c ≤ 0 := by simpa [setIntegral_dirac, NNReal.smul_def] using h.2.2
  exact hdrift.not_gt hc

/-- **The Poisson process.** It has no negative jumps, but it is not spectrally positive: the drift
that remains is `r - r = 0`. -/
example (hN : IsLevyProcess N P) (hT : HasLevyTriplet (P.map (N 1)) (.poisson r)) :
    (∀ᵐ ω ∂P, ∀ t, Function.leftLim (fun s ↦ N s ω) t ≤ N t ω) ∧ ¬ IsSpectrallyPositive N P := by
  rw [hN.ae_forall_leftLim_le_iff hT, isSpectrallyPositive_iff hN hT]
  refine ⟨by simp, fun h ↦ h.2 ⟨by simp, ?_, by simp [setIntegral_dirac, NNReal.smul_def]⟩⟩
  rw [LevyTriplet.poisson_levyMeasure]
  exact (integrable_dirac (by simp)).smul_measure_nnreal

/-- **Negative jumps.** For `r > 0`, the process `c t - N t` has the Lévy measure `r δ₋₁`. Its
paths have negative jumps with positive probability, so it is not spectrally positive. -/
example (hN : IsLevyProcess N P) (hT : HasLevyTriplet (P.map (N 1)) (.poisson r)) (hr : 0 < r)
    (c : ℝ) :
    ∃ T : LevyTriplet, HasLevyTriplet (P.map fun ω ↦ c * (1 : ℝ≥0) - N 1 ω) T ∧
      T.levyMeasure = r • Measure.dirac (-1) ∧
      (¬ ∀ᵐ ω ∂P, ∀ t, Function.leftLim (fun s ↦ c * s - N s ω) t ≤ c * t - N t ω) ∧
      ¬ IsSpectrallyPositive (fun t ω ↦ c * t - N t ω) P := by
  have hY : IsLevyProcess (fun t ω ↦ c * t - N t ω) P := by
    simpa [sub_eq_add_neg] using hN.affine c (-1)
  let T := (LevyTriplet.poisson r).mapAffine (neg_ne_zero.2 one_ne_zero) c
  have hYT : HasLevyTriplet (P.map fun ω ↦ c * (1 : ℝ≥0) - N 1 ω) T := by
    have h := hT.map_mul_add (neg_ne_zero.2 one_ne_zero) c
    rw [Measure.map_map (by fun_prop) (hN.measurable 1)] at h
    simpa [Function.comp_def, neg_add_eq_sub] using h
  have hν : T.levyMeasure = r • Measure.dirac (-1) := by
    rw [LevyTriplet.mapAffine_levyMeasure, LevyTriplet.poisson_levyMeasure,
      Measure.map_smul _ (by fun_prop), Measure.map_dirac' (by fun_prop), mul_one]
  have hjump : ¬ ∀ᵐ ω ∂P, ∀ t,
      Function.leftLim (fun s ↦ c * s - N s ω) t ≤ c * t - N t ω := by
    rw [hY.ae_forall_leftLim_le_iff hYT, hν]
    simp [hr.ne']
  exact ⟨T, hYT, hν, hjump, fun h ↦ hjump h.ae_leftLim_le⟩

end TauCeti.Examples.SpectrallyPositive
