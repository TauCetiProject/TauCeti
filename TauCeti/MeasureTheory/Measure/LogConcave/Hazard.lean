/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Hazard-rate monotonicity of one-dimensional log-concave functions

Let `g : ℝ → ℝ≥0∞` be log-concave and `μ = g(x) dx`. Then `μ (-∞, s] / g(s)` is nondecreasing and
`μ (t, ∞) / g(t)` is nonincreasing on the set where `g` is positive. We state both multiplicatively,
which needs neither positivity nor normalization: for every point `x₀`,
`g(x₀) μ (-∞, s] ≤ g(s) μ (-∞, x₀]` when `s ≤ x₀`, and `g(x₀) μ (t, ∞) ≤ g(t) μ (x₀, ∞)` when
`x₀ ≤ t`. For a probability density `g` with distribution function `F`, these say that `F / g` is
nondecreasing and `(1 - F) / g` is nonincreasing: log-concave laws have a monotone hazard rate.

Both follow from the two-point inequality `TauCeti.LogConcave.mul_le_mul_add_sub`, which expresses
the total positivity of order two of `(x, y) ↦ g(x - y)`, after writing the half-line masses as
`μ (-∞, s] = ∫_{u ≥ 0} g(s - u) du` and `μ (t, ∞) = ∫_{u > 0} g(t + u) du`.

## Main results

* `TauCeti.LogConcave.mul_withDensity_Iic_le`
* `TauCeti.LogConcave.mul_withDensity_Ioi_le`
* `TauCeti.LogConcave.mul_setLIntegral_withDensity_Iic_le` and
  `TauCeti.LogConcave.mul_setLIntegral_withDensity_Ioi_le`: the same bounds integrated over a
  half-line, `g(x₀) ∫_{s < t} μ (-∞, s] ds ≤ μ (-∞, t] μ (-∞, x₀]` for `t ≤ x₀` and
  `g(x₀) ∫_{t > s} μ (t, ∞) dt ≤ μ (s, ∞) μ (x₀, ∞)` for `x₀ ≤ s`.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.LogConcave

variable {g : ℝ → ℝ≥0∞}

/-- **`F / g` is nondecreasing to the left of any point.** For a log-concave `g` on `ℝ` and
`s ≤ x₀`, `g(x₀) μ (-∞, s] ≤ g(s) μ (-∞, x₀]`, where `μ = g(x) dx`. -/
theorem mul_withDensity_Iic_le (hg : LogConcave g) {s x₀ : ℝ} (hs : s ≤ x₀) :
    g x₀ * volume.withDensity g (Iic s) ≤ g s * volume.withDensity g (Iic x₀) := by
  have hgm := hg.measurable
  -- `μ (-∞, s] = ∫_{u ≥ 0} g(s - u) du`.
  have hshift (s : ℝ) : volume.withDensity g (Iic s) = ∫⁻ u in Ici 0, g (s - u) := by
    rw [withDensity_apply _ measurableSet_Iic, ← sub_self s, ← preimage_const_sub_Iic,
      (Measure.measurePreserving_sub_left volume s).setLIntegral_comp_preimage_emb
        (measurableEmbedding_subLeft s)]
  rw [hshift, hshift, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ici fun u hu ↦ ?_
  have h := hg.mul_le_mul_add_sub (s := s - u) (u := s) (t := x₀) (by linarith [mem_Ici.1 hu]) hs
  rw [show s - u + x₀ - s = x₀ - u by ring] at h
  exact (mul_comm _ _).trans_le h

/-- **`μ (t, ∞) / g(t)` is nonincreasing to the right of any point.** For a log-concave `g` on `ℝ`
and `x₀ ≤ t`, `g(x₀) μ (t, ∞) ≤ g(t) μ (x₀, ∞)`, where `μ = g(x) dx`. When `g` is a probability
density, `μ (t, ∞) = 1 - F(t)` for the distribution function `F`, and this says that `(1 - F) / g`
is nonincreasing on `[x₀, ∞) ∩ {g > 0}`. -/
theorem mul_withDensity_Ioi_le (hg : LogConcave g) {t x₀ : ℝ} (ht : x₀ ≤ t) :
    g x₀ * volume.withDensity g (Ioi t) ≤ g t * volume.withDensity g (Ioi x₀) := by
  have hgm := hg.measurable
  -- `μ (t, ∞) = ∫_{u > 0} g(t + u) du`.
  have hshift (t : ℝ) : volume.withDensity g (Ioi t) = ∫⁻ u in Ioi 0, g (t + u) := by
    rw [withDensity_apply _ measurableSet_Ioi, ← sub_self t, ← preimage_const_add_Ioi,
      (measurePreserving_add_left volume t).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft t)]
  rw [hshift t, hshift x₀, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
  have h := hg.mul_le_mul_add_sub (s := x₀) (u := t) (t := t + u) ht (by linarith [mem_Ioi.1 hu])
  rwa [show x₀ + (t + u) - t = x₀ + u by ring] at h

/-- **The hazard bound on the left, integrated.** For a log-concave `g` on `ℝ` and `t ≤ x₀`,
`g(x₀) ∫_{s < t} F(s) ds ≤ F(t) F(x₀)`, where `F(s) = μ (-∞, s]` for `μ = g(x) dx`. -/
theorem mul_setLIntegral_withDensity_Iic_le (hg : LogConcave g) {t x₀ : ℝ} (ht : t ≤ x₀) :
    g x₀ * ∫⁻ s in Iio t, volume.withDensity g (Iic s) ≤
      volume.withDensity g (Iic t) * volume.withDensity g (Iic x₀) := by
  refine (lintegral_const_mul_le _ _).trans ?_
  calc ∫⁻ s in Iio t, g x₀ * volume.withDensity g (Iic s)
      ≤ ∫⁻ s in Iio t, g s * volume.withDensity g (Iic x₀) :=
        setLIntegral_mono' measurableSet_Iio fun s hs ↦
          hg.mul_withDensity_Iic_le ((mem_Iio.1 hs).le.trans ht)
    _ = (∫⁻ s in Iio t, g s) * volume.withDensity g (Iic x₀) :=
        lintegral_mul_const _ hg.measurable
    _ ≤ volume.withDensity g (Iic t) * volume.withDensity g (Iic x₀) := by
        rw [← withDensity_apply _ measurableSet_Iio]
        gcongr
        exact Iio_subset_Iic_self

/-- **The hazard bound on the right, integrated.** For a log-concave `g` on `ℝ` and `x₀ ≤ s`,
`g(x₀) ∫_{t > s} G(t) dt ≤ G(s) G(x₀)`, where `G(t) = μ (t, ∞)` for `μ = g(x) dx`. -/
theorem mul_setLIntegral_withDensity_Ioi_le (hg : LogConcave g) {s x₀ : ℝ} (hs : x₀ ≤ s) :
    g x₀ * ∫⁻ t in Ioi s, volume.withDensity g (Ioi t) ≤
      volume.withDensity g (Ioi s) * volume.withDensity g (Ioi x₀) := by
  refine (lintegral_const_mul_le _ _).trans ?_
  calc ∫⁻ t in Ioi s, g x₀ * volume.withDensity g (Ioi t)
      ≤ ∫⁻ t in Ioi s, g t * volume.withDensity g (Ioi x₀) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦
          hg.mul_withDensity_Ioi_le (hs.trans (mem_Ioi.1 ht).le)
    _ = volume.withDensity g (Ioi s) * volume.withDensity g (Ioi x₀) := by
        rw [lintegral_mul_const _ hg.measurable, withDensity_apply _ measurableSet_Ioi,
          withDensity_apply _ measurableSet_Ioi]

end TauCeti.LogConcave
