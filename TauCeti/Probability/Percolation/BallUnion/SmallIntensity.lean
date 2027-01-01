/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Subcritical
import TauCeti.Probability.Percolation.BallUnion.InfiniteMoments
import TauCeti.Probability.Percolation.BallUnion.Moments

/-!
# Moments of the cluster of the Poisson Boolean model at small intensity

Let `D`, `|C|` and `#C` be the diameter, the volume and the number of balls of the cluster of the
origin in the Poisson Boolean model on `ℝ^d` with intensity `γ` and finite radius law `ν`. Write
`m_q = ∫ (max ρ 0) ^ q ν(dρ)` for the moments of the radius. This file proves that, for `s ≥ 0`, the
moments `E D ^ s`, `E |C| ^ (s / d)` and `E #C ^ (s / d)` are finite when `m_{d + s} < ∞` and
`γ * m_d` is at most the explicit constant `TauCeti.booleanSubcriticalConstant d`, which does not
depend on `s`. For the first two moments it is enough that `ν` is σ-finite and finite on `(0, ∞)`.

For `d ≥ 1` and `s > 0`, the moments are infinite at every positive intensity when `m_{d + s} = ∞`.
This gives a criterion for such `d` and `s`: each of the three moments is finite at all small
intensities if and only if `m_{d + s} < ∞`. So the radius needs `d` more moments than the diameter
of the cluster. In particular, when `m_d < ∞ = m_{d + s}` the cluster is almost surely bounded at
small intensities, while its diameter has an infinite moment of order `s`.

## Main results

* `TauCeti.lintegral_clusterDiam_rpow_lt_top_of_mul_le`,
  `TauCeti.lintegral_clusterVolume_rpow_lt_top_of_mul_le`,
  `TauCeti.lintegral_clusterBallCount_rpow_lt_top_of_mul_le`: for `s ≥ 0`, the three moments are
  finite when `m_{d + s} < ∞` and `γ * m_d` is at most the explicit constant.
* `TauCeti.eventually_lintegral_clusterDiam_rpow_lt_top_iff`,
  `TauCeti.eventually_lintegral_clusterVolume_rpow_lt_top_iff`,
  `TauCeti.eventually_lintegral_clusterBallCount_rpow_lt_top_iff`: for `d ≥ 1` and `s > 0`, each
  moment is finite at all small intensities if and only if `m_{d + s} < ∞`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Theorem 2.2 and Lemma 3.8, for the diameter. The constant is
  not explicit there.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: Theorem 2, for the three moments.
-/

public section

open Filter MeasureTheory Measure Set TauCeti.Probability

open scoped ENNReal NNReal Topology

namespace TauCeti

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ} {s : ℝ}

/-! ### Finite moments up to the explicit constant -/

section FiniteOnPositiveRadii

variable [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]

/-- **Moments of the diameter at small intensity.** For `s ≥ 0`, the diameter of the cluster of the
origin has a finite moment of order `s` when the radius law has a finite moment of order `d + s` and
`γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most `booleanSubcriticalConstant d`. -/
theorem lintegral_clusterDiam_rpow_lt_top_of_mul_le
    (h : (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanSubcriticalConstant d) (hs : 0 ≤ s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ μ, μ.clusterDiam ^ s ∂booleanLaw d γ ν < ∞ := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  exact (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterDiam_rpow_lt_top hs
    (tendsto_renormProb_atTop_of_volume (by simpa using le_booleanSubcriticalConstant_iff.1 h))
    (by simpa using hν)

/-- **Moments of the volume at small intensity.** For `s ≥ 0`, the volume of the cluster of the
origin has a finite moment of order `s / d` when the radius law has a finite moment of order `d + s`
and `γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most `booleanSubcriticalConstant d`. -/
theorem lintegral_clusterVolume_rpow_lt_top_of_mul_le
    (h : (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanSubcriticalConstant d) (hs : 0 ≤ s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ μ, μ.clusterVolume ^ (s / d) ∂booleanLaw d γ ν < ∞ := by
  have hD := lintegral_clusterDiam_rpow_lt_top_of_mul_le h hs hν
  rcases hs.eq_or_lt with rfl | hs
  · simp
  simpa using lintegral_clusterVolume_rpow_lt_top (N := id) hs hD.ne

end FiniteOnPositiveRadii

variable [IsFiniteMeasure ν]

/-- **Moments of the number of balls at small intensity.** For `s ≥ 0`, the number of balls centred
in the cluster of the origin has a finite moment of order `s / d` when the radius law has a finite
moment of order `d + s` and `γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most
`booleanSubcriticalConstant d`. -/
theorem lintegral_clusterBallCount_rpow_lt_top_of_mul_le
    (h : (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanSubcriticalConstant d) (hs : 0 ≤ s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ μ, μ.clusterBallCount ^ (s / d) ∂booleanLaw d γ ν < ∞ := by
  have hD := lintegral_clusterDiam_rpow_lt_top_of_mul_le h hs hν
  rcases hs.eq_or_lt with rfl | hs
  · simp
  simpa using (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterBallCount_rpow_lt_top hs
    hD.ne

/-! ### The moment criterion -/

/-- When the radius has a finite moment of order `d + s`, with `s ≥ 0`, all small intensities are
below the explicit constant. -/
private theorem eventually_mul_lt_of_lintegral_rpow_ne_top (hs : 0 ≤ s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∀ᶠ γ : ℝ≥0 in 𝓝 0,
      (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < booleanSubcriticalConstant d := by
  refine eventually_mul_lt_booleanSubcriticalConstant (ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨measure_ne_top ν univ, hν⟩) ?_)
  rw [← lintegral_one, ← lintegral_add_left measurable_const]
  refine lintegral_mono fun ρ ↦ ?_
  rcases le_total (ENNReal.ofReal ρ) 1 with hρ | hρ
  · exact (pow_le_one₀ zero_le hρ).trans le_self_add
  · rw [← ENNReal.rpow_natCast]
    exact (ENNReal.rpow_le_rpow_of_exponent_le hρ (le_add_of_nonneg_right hs)).trans le_add_self

/-- **The moment criterion for the diameter.** In dimension `d ≥ 1` and for `s > 0`, the diameter of
the cluster of the origin has a finite moment of order `s` at all small intensities if and only if
the radius law has a finite moment of order `d + s`. -/
theorem eventually_lintegral_clusterDiam_rpow_lt_top_iff (hd : d ≠ 0) (hs : 0 < s) :
    (∀ᶠ γ : ℝ≥0 in 𝓝 0, ∫⁻ μ, μ.clusterDiam ^ s ∂booleanLaw d γ ν < ∞) ↔
      ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hν ↦ ?_, fun hν ↦ ?_⟩
  · obtain ⟨γ, hγ, hlt⟩ := h.exists_gt
    exact hlt.ne (lintegral_clusterDiam_rpow_booleanLaw_eq_top hd hγ.ne' hs hν)
  · filter_upwards [eventually_mul_lt_of_lintegral_rpow_ne_top hs.le hν.ne] with γ hγ
    exact lintegral_clusterDiam_rpow_lt_top_of_mul_le hγ.le hs.le hν.ne

/-- **The moment criterion for the volume.** In dimension `d ≥ 1` and for `s > 0`, the volume of the
cluster of the origin has a finite moment of order `s / d` at all small intensities if and only if
the radius law has a finite moment of order `d + s`. -/
theorem eventually_lintegral_clusterVolume_rpow_lt_top_iff (hd : d ≠ 0) (hs : 0 < s) :
    (∀ᶠ γ : ℝ≥0 in 𝓝 0, ∫⁻ μ, μ.clusterVolume ^ (s / d) ∂booleanLaw d γ ν < ∞) ↔
      ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hν ↦ ?_, fun hν ↦ ?_⟩
  · obtain ⟨γ, hγ, hlt⟩ := h.exists_gt
    exact hlt.ne (lintegral_clusterVolume_rpow_booleanLaw_eq_top hd hγ.ne' hs hν)
  · filter_upwards [eventually_mul_lt_of_lintegral_rpow_ne_top hs.le hν.ne] with γ hγ
    exact lintegral_clusterVolume_rpow_lt_top_of_mul_le hγ.le hs.le hν.ne

/-- **The moment criterion for the number of balls.** In dimension `d ≥ 1` and for `s > 0`, the
number of balls centred in the cluster of the origin has a finite moment of order `s / d` at all
small intensities if and only if the radius law has a finite moment of order `d + s`. -/
theorem eventually_lintegral_clusterBallCount_rpow_lt_top_iff (hd : d ≠ 0) (hs : 0 < s) :
    (∀ᶠ γ : ℝ≥0 in 𝓝 0, ∫⁻ μ, μ.clusterBallCount ^ (s / d) ∂booleanLaw d γ ν < ∞) ↔
      ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hν ↦ ?_, fun hν ↦ ?_⟩
  · obtain ⟨γ, hγ, hlt⟩ := h.exists_gt
    exact hlt.ne (lintegral_clusterBallCount_rpow_booleanLaw_eq_top hd hγ.ne' hs hν)
  · filter_upwards [eventually_mul_lt_of_lintegral_rpow_ne_top hs.le hν.ne] with γ hγ
    exact lintegral_clusterBallCount_rpow_lt_top_of_mul_le hγ.le hs.le hν.ne

end TauCeti
