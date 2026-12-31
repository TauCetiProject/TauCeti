/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.MeasureTheory.Measure.RieszCapacity
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.MeasureTheory.Measure.RieszCapacity.Interval
import TauCeti.Probability.BrownianMotion.Vector.HausdorffDimension
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Norm.Moments

/-!
# The energy of the occupation measure of Brownian motion

Let `W` be a standard Brownian motion in a real inner-product space `E` of finite dimension `d`. Its
*occupation measure* over a set `I` of times is the image of Lebesgue measure on `I` under the path:
it gives a subset of `E` the time that the path spends there during `I`. Here it is written
`(nnvolume.restrict I).map (W · ω)`.

This file computes the expected Riesz energy of the occupation measure over a time interval
`[a, b]`. For `s < 2` and `s < d` the expected `s`-energy is

`2 (b - a) ^ (2 - s / 2) / ((1 - s / 2) (2 - s / 2)) * 2 ^ (-s / 2) Γ((d - s) / 2) / Γ(d / 2)`,

the `s / 2`-energy of the interval times the moment of order `-s` of the norm of a standard Gaussian
vector. The range of exponents is sharp: if `a < b` and `E` is not the zero space, the expected
energy is infinite for every other `s`. The condition `s < 2` comes from the energy of the time
interval, and `s < d` from the Gaussian moment.

It follows that almost surely, for all bounded sets of times at once, the occupation measure has
finite `s`-energy, for each fixed `s < min 2 d`. By the energy criterion this is the classical proof
that the range of Brownian motion in dimension `d ≥ 2` has Hausdorff dimension at least `2`.

## Main results

* `TauCeti.Probability.IsBrownian.lintegral_energy_map_nnvolume_Icc`: the expected energy above.
* `TauCeti.Probability.IsBrownian.lintegral_energy_map_nnvolume_Icc_lt_top_iff`: it is finite
  exactly if `s < 2` and `s < d`.
* `TauCeti.Probability.IsBrownian.ae_forall_isBounded_energy_map_nnvolume_lt_top`: almost
  surely, the occupation measure over every bounded set of times has finite `s`-energy if `s < 2`
  and `s < d`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 6.4.3 (p. 172) and equation (6.4.2).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability.IsBrownian

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E} {s : ℝ} {a b : ℝ≥0}

/-- The expected `s`-energy of the occupation measure over `[a, b]` is the `s / 2`-energy of the
interval times a Gaussian moment. -/
private lemma lintegral_energy_map_nnvolume_Icc_eq_mul (hW : IsBrownian W P) (s : ℝ) (a b : ℝ≥0) :
    ∫⁻ ω, energy s ((nnvolume.restrict (Icc a b)).map (W · ω)) ∂P =
      energy (s / 2) (volume.restrict (Icc (a : ℝ) b)) * ∫⁻ x, ‖x‖ₑ ^ (-s) ∂stdGaussian E := by
  simpa only [mul_div_cancel₀ s two_ne_zero, energy_nnvolume_restrict, NNReal.image_coe_Icc] using
    hW.lintegral_energy_map (nnvolume.restrict (Icc a b)) (s / 2)

/-- **Expected energy of the Brownian occupation measure.** In dimension `d`, for `s < 2` and
`s < d`, the occupation measure of a Brownian motion over the time interval `[a, b]` has expected
`s`-energy `2 (b - a) ^ (2 - s / 2) / ((1 - s / 2) (2 - s / 2))` times the moment
`2 ^ (-s / 2) Γ((d - s) / 2) / Γ(d / 2)` of a standard Gaussian vector. -/
theorem lintegral_energy_map_nnvolume_Icc (hW : IsBrownian W P) (hs : s < 2)
    (hsE : s < Module.finrank ℝ E) (hab : a ≤ b) :
    ∫⁻ ω, energy s ((nnvolume.restrict (Icc a b)).map (W · ω)) ∂P =
      ENNReal.ofReal (2 * (b - a : ℝ) ^ (2 - s / 2) / ((1 - s / 2) * (2 - s / 2)) *
        (2 ^ (-s / 2) * Real.Gamma ((Module.finrank ℝ E - s) / 2) /
          Real.Gamma (Module.finrank ℝ E / 2))) := by
  have hs1 : 0 < 1 - s / 2 := by linarith
  have hs2 : 0 < 2 - s / 2 := by linarith
  have hab' : (0 : ℝ) ≤ b - a := sub_nonneg.2 (NNReal.coe_le_coe.2 hab)
  rw [hW.lintegral_energy_map_nnvolume_Icc_eq_mul,
    energy_volume_restrict_Icc (by linarith) (NNReal.coe_le_coe.2 hab),
    lintegral_enorm_rpow_stdGaussian E (neg_lt_neg hsE), ← ENNReal.ofReal_mul (by positivity),
    ← sub_eq_add_neg]

/-- **The expected energy is finite exactly below `min 2 d`.** In positive dimension `d`, the
occupation measure of a Brownian motion over a nondegenerate time interval has finite expected
`s`-energy if and only if `s < 2` and `s < d`. In dimension zero the occupation measure is a point
mass, whose `s`-energy is finite also for `s = 0`. -/
theorem lintegral_energy_map_nnvolume_Icc_lt_top_iff [Nontrivial E] (hW : IsBrownian W P)
    (hab : a < b) :
    ∫⁻ ω, energy s ((nnvolume.restrict (Icc a b)).map (W · ω)) ∂P < ∞ ↔
      s < 2 ∧ s < Module.finrank ℝ E := by
  refine ⟨fun h ↦ ?_, fun h ↦
    hW.lintegral_energy_map_nnvolume_Icc h.1 h.2 hab.le ▸ ENNReal.ofReal_lt_top⟩
  rw [hW.lintegral_energy_map_nnvolume_Icc_eq_mul] at h
  have hab' : (a : ℝ) < b := NNReal.coe_lt_coe.2 hab
  have henergy : energy (s / 2) (volume.restrict (Icc (a : ℝ) b)) ≠ 0 := by
    rcases lt_or_ge (s / 2) 1 with hs | hs
    · have : 0 < 1 - s / 2 := by linarith
      have : 0 < 2 - s / 2 := by linarith
      have : (0 : ℝ) < b - a := sub_pos.2 hab'
      rw [energy_volume_restrict_Icc hs hab'.le]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · simp [energy_volume_restrict_Icc_eq_top hs hab']
  constructor
  · by_contra! hs
    have hmoment : ∫⁻ x, ‖x‖ₑ ^ (-s) ∂stdGaussian E ≠ 0 := by
      rw [Ne, lintegral_eq_zero_iff (by fun_prop)]
      intro h0
      obtain ⟨x, hx⟩ := h0.exists
      have : ¬s < 0 := by linarith
      simp [ENNReal.rpow_eq_zero_iff, this] at hx
    rw [energy_volume_restrict_Icc_eq_top (by linarith) hab', ENNReal.top_mul hmoment] at h
    exact h.ne rfl
  · have := ENNReal.lt_top_of_mul_ne_top_right h.ne henergy
    exact neg_lt_neg_iff.1
      ((lintegral_enorm_rpow_stdGaussian_lt_top_iff E Module.finrank_pos _).1 this)

/-- **The occupation measure has finite energy.** In dimension `d`, for `s < 2` and `s < d`, almost
surely, for all bounded sets of times at once, the occupation measure of a Brownian motion has
finite `s`-energy. -/
theorem ae_forall_isBounded_energy_map_nnvolume_lt_top (hW : IsBrownian W P) (hs : s < 2)
    (hsE : s < Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, Bornology.IsBounded I →
      energy s ((nnvolume.restrict I).map (W · ω)) < ∞ := by
  have h (n : ℕ) : ∀ᵐ ω ∂P, energy s ((nnvolume.restrict (Icc 0 (n : ℝ≥0))).map (W · ω)) < ∞ := by
    have hn : energy (s / 2) (nnvolume.restrict (Icc 0 (n : ℝ≥0))) ≠ ∞ := by
      rw [energy_nnvolume_restrict, NNReal.image_coe_Icc,
        energy_volume_restrict_Icc (by linarith) (by simp)]
      exact ENNReal.ofReal_ne_top
    simpa only [mul_div_cancel₀ s two_ne_zero] using
      hW.ae_energy_map_lt_top (by rwa [mul_div_cancel₀ s two_ne_zero]) hn
  filter_upwards [ae_all_iff.2 h, hW.ae_continuous] with ω hω hc I hI
  obtain ⟨T, hT⟩ := hI.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge T
  refine (energy_mono (Measure.map_mono (Measure.restrict_mono_set _ fun t ht ↦ ?_)
    hc.measurable) s).trans_lt (hω n)
  exact ⟨zero_le, (hT ht).trans hn⟩

end TauCeti.Probability.IsBrownian
