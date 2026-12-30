/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.InfinitelyDivisible.Gaussian
import TauCeti.Probability.InfinitelyDivisible.Uniqueness

/-!
# The Lévy–Khintchine triplet of a Cauchy law

The Cauchy law of location `m` and scale `s` is the stable law of index one without skewness. Its
triplet has drift `m`, no Gaussian part, and Lévy measure `ν(dx) = s dx / (π x²)`. For `s ≠ 0` the
small jumps are not absolutely summable: `∫ min (1, |x|) dν = ∞`.

## Main results

* `TauCeti.Probability.exists_hasLevyTriplet_cauchyMeasure`: `cauchyMeasure m s` has a triplet.
* `TauCeti.HasLevyTriplet.drift_of_cauchyMeasure`,
  `TauCeti.HasLevyTriplet.gaussVar_of_cauchyMeasure`,
  `TauCeti.HasLevyTriplet.levyMeasure_of_cauchyMeasure`: the three components of the triplet.
* `TauCeti.HasLevyTriplet.lintegral_min_one_abs_eq_top_of_cauchyMeasure`: its Lévy measure does not
  integrate `min 1 |x|`, for `s ≠ 0`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, section 14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- Every Cauchy law has a Lévy–Khintchine triplet. For `s = 0` the law is the Dirac mass at `m`.
The components are given by `TauCeti.HasLevyTriplet.drift_of_cauchyMeasure`,
`TauCeti.HasLevyTriplet.gaussVar_of_cauchyMeasure` and
`TauCeti.HasLevyTriplet.levyMeasure_of_cauchyMeasure`. -/
theorem exists_hasLevyTriplet_cauchyMeasure (m : ℝ) (s : ℝ≥0) :
    ∃ T : LevyTriplet, HasLevyTriplet (cauchyMeasure m s) T := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨.gaussian m 0, by simp⟩
  · rw [← stableMeasure_one_zero]
    exact ⟨_, hasLevyTriplet_stableMeasure ⟨one_pos, one_lt_two⟩ (by simp) hs m⟩

section

variable {m : ℝ} {s : ℝ≥0} {T : LevyTriplet}

/-- **The drift of a Cauchy law** is its location `m`. -/
theorem _root_.TauCeti.HasLevyTriplet.drift_of_cauchyMeasure
    (h : HasLevyTriplet (cauchyMeasure m s) T) : T.drift = m := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hT : HasLevyTriplet (cauchyMeasure m 0) (.gaussian m 0) := by simp
    simp [h.unique hT]
  · rw [← stableMeasure_one_zero] at h
    rw [h.unique (hasLevyTriplet_stableMeasure ⟨one_pos, one_lt_two⟩ (by simp) hs m),
      mapAffine_stableLevyTriplet_one_drift (by simp) hs]
    simp

/-- A Cauchy law has no Gaussian part. -/
theorem _root_.TauCeti.HasLevyTriplet.gaussVar_of_cauchyMeasure
    (h : HasLevyTriplet (cauchyMeasure m s) T) : T.gaussVar = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hT : HasLevyTriplet (cauchyMeasure m 0) (.gaussian m 0) := by simp
    simp [h.unique hT]
  · rw [← stableMeasure_one_zero] at h
    simp [h.unique (hasLevyTriplet_stableMeasure ⟨one_pos, one_lt_two⟩ (by simp) hs m),
      LevyTriplet.mapAffine_gaussVar]

/-- **The Lévy measure of a Cauchy law** of scale `s` is `s dx / (π x²)`. For `s = 0` it is
zero. -/
theorem _root_.TauCeti.HasLevyTriplet.levyMeasure_of_cauchyMeasure
    (h : HasLevyTriplet (cauchyMeasure m s) T) :
    T.levyMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (s / (Real.pi * x ^ 2)) := by
  rw [← stableMeasure_one_zero] at h
  -- At index one, the stable Lévy density is `1 / (π x²)`.
  have hdens (x : ℝ) : stableLevyDensity 1 0 x = 1 / (Real.pi * x ^ 2) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [stableLevyDensity_of_ne_zero ⟨one_pos, one_lt_two⟩ (by simp) hx]
      simp [one_add_one_eq_two, mul_comm]
  rw [h.levyMeasure_of_stableMeasure, stableLevyMeasure_def,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1 with x
  rw [Pi.smul_apply, smul_eq_mul, hdens, ← ENNReal.ofReal_mul (by positivity)]
  simp [div_eq_mul_inv]

/-- The Lévy measure `s dx / (π x²)` of a Cauchy law of scale `s ≠ 0` does not integrate
`min 1 |x|`. -/
theorem _root_.TauCeti.HasLevyTriplet.lintegral_min_one_abs_eq_top_of_cauchyMeasure
    (h : HasLevyTriplet (cauchyMeasure m s) T) (hs : s ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure = ∞ := by
  have hσ := h.gaussVar_of_cauchyMeasure
  rw [← stableMeasure_one_zero] at h
  by_contra hν
  exact lt_irrefl (1 : ℝ) <|
    (h.gaussVar_eq_zero_and_lintegral_lt_top_iff_of_stableMeasure hs).1 ⟨hσ, lt_top_iff_ne_top.2 hν⟩

end

end TauCeti.Probability
