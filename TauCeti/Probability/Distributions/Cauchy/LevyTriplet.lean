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

* `TauCeti.Probability.exists_hasLevyTriplet_cauchyMeasure`: the triplet of `cauchyMeasure m s`.
* `TauCeti.HasLevyTriplet.lintegral_min_one_abs_of_cauchyMeasure`: its Lévy measure does not
  integrate `min 1 |x|`, for `s ≠ 0`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, section 14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **The triplet of a Cauchy law.** The Cauchy law of location `m` and scale `s` has a triplet with
drift `m`, no Gaussian part, and Lévy measure `s dx / (π x²)`. For `s = 0` the law is the Dirac mass
at `m`, and the Lévy measure is zero. -/
theorem exists_hasLevyTriplet_cauchyMeasure (m : ℝ) (s : ℝ≥0) :
    ∃ T : LevyTriplet, HasLevyTriplet (cauchyMeasure m s) T ∧ T.drift = m ∧ T.gaussVar = 0 ∧
      T.levyMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (s / (Real.pi * x ^ 2)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨.gaussian m 0, by simp, by simp, by simp, by simp⟩
  have hT := hasLevyTriplet_stableMeasure (α := 1) (β := 0) ⟨one_pos, one_lt_two⟩ (by simp) hs m
  refine ⟨_, stableMeasure_one_zero s m ▸ hT, ?_, ?_, ?_⟩
  · rw [mapAffine_stableLevyTriplet_one_drift (by simp) hs]
    simp
  · simp [LevyTriplet.mapAffine_gaussVar]
  -- At index one, the stable Lévy density is `1 / (π x²)`.
  have hdens (x : ℝ) : stableLevyDensity 1 0 x = 1 / (Real.pi * x ^ 2) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [stableLevyDensity_of_ne_zero ⟨one_pos, one_lt_two⟩ (by simp) hx]
      simp [one_add_one_eq_two, mul_comm]
  rw [hT.levyMeasure_of_stableMeasure, stableLevyMeasure_def,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1 with x
  rw [Pi.smul_apply, smul_eq_mul, hdens, ← ENNReal.ofReal_mul (by positivity)]
  simp [div_eq_mul_inv]

/-- The Lévy measure `s dx / (π x²)` of a Cauchy law of scale `s ≠ 0` does not integrate
`min 1 |x|`. -/
theorem _root_.TauCeti.HasLevyTriplet.lintegral_min_one_abs_of_cauchyMeasure {m : ℝ} {s : ℝ≥0}
    {T : LevyTriplet} (h : HasLevyTriplet (cauchyMeasure m s) T) (hs : s ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure = ∞ := by
  obtain ⟨T', hT', -, hσ, -⟩ := exists_hasLevyTriplet_cauchyMeasure m s
  obtain rfl := h.unique hT'
  rw [← stableMeasure_one_zero] at h
  by_contra hν
  exact lt_irrefl (1 : ℝ) <|
    (h.gaussVar_eq_zero_and_lintegral_lt_top_iff_of_stableMeasure hs).1 ⟨hσ, lt_top_iff_ne_top.2 hν⟩

end TauCeti.Probability
