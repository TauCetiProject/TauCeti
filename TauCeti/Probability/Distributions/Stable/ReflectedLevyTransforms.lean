/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Stable.Levy.Basic
import TauCeti.Probability.Distributions.Levy.Reflection

/-!
# Exponential transforms of the reflected Lévy stable law

This file computes the exponential-integrability domain and transforms of the fully left-skewed
stable law of shape one half. This stable law is the reflection of a Lévy law, so its domain is
the nonnegative half-line.

The location shift `m + s` in the cumulant is the correction required by Nolan's `S₀`
parameterization. The corresponding right-skewed formulas follow directly from
`stableMeasure_one_half_one` and the existing Lévy transform API; for the reflection they follow
from the transforms of the reflected Lévy law
(`TauCeti/Probability/Distributions/Levy/Reflection.lean`), which reverse the domain.

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, chapter 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

/-- The exponential-integrability domain of a fully left-skewed stable law of shape one half is
the nonnegative half-line. -/
theorem integrableExpSet_id_stableMeasure_one_half_neg_one {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    integrableExpSet id (stableMeasure 2⁻¹ (-1) s m) = Ici 0 := by
  rw [stableMeasure_one_half_neg_one hs, ← Measure.neg_def]
  exact integrableExpSet_id_neg_levyMeasure (by exact_mod_cast hs) _

/-- The moment-generating function of a fully left-skewed stable law of shape one half on its
exponential-integrability domain. -/
theorem mgf_id_stableMeasure_one_half_neg_one (s : ℝ≥0) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mgf id (stableMeasure 2⁻¹ (-1) s m) t = exp ((m + s) * t - √(2 * s * t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [stableMeasure_zero_scale (by norm_num) (by norm_num), mgf_dirac']
    simp [mul_comm]
  rw [stableMeasure_one_half_neg_one (pos_iff_ne_zero.mpr hs), ← Measure.neg_def,
    mgf_id_neg_levyMeasure (by exact_mod_cast pos_iff_ne_zero.mpr hs) _ ht]
  congr 1
  ring

/-- The cumulant-generating function of a fully left-skewed stable law of shape one half on its
exponential-integrability domain. -/
theorem cgf_id_stableMeasure_one_half_neg_one (s : ℝ≥0) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cgf id (stableMeasure 2⁻¹ (-1) s m) t = (m + s) * t - √(2 * s * t) := by
  rw [cgf, mgf_id_stableMeasure_one_half_neg_one s m ht, log_exp]

end TauCeti.Probability
