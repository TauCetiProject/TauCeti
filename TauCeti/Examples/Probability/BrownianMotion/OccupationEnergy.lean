/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.MeasureTheory.Measure.RieszCapacity
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.Probability.BrownianMotion.Vector.OccupationEnergy
import TauCeti.Probability.Distributions.Gaussian.Norm.Moments

/-!
# Examples for the energy of the Brownian occupation measure

The occupation measure of a planar Brownian motion over `[0, 1]` has expected `1`-energy
`(8 / 3) √(π / 2)`: the factor `8 / 3` is the `1 / 2`-energy of the time interval, and `√(π / 2)` is
the mean of `‖x‖⁻¹` for a standard Gaussian vector `x` in the plane.

In dimension three the mean of `‖x‖ ^ (-2)` is `1`, but the expected `2`-energy of the occupation
measure is infinite, because the unit time interval has infinite `1`-energy. On the line it is the
Gaussian moment that is infinite: the expected `1`-energy is infinite, although the
`1 / 2`-energy of the time interval is `8 / 3`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- In the plane, the mean of `‖x‖⁻¹` for a standard Gaussian vector `x` is `√(π / 2)`. -/
example (hE : Module.finrank ℝ E = 2) :
    ∫⁻ x, ‖x‖ₑ ^ (-1 : ℝ) ∂stdGaussian E = ENNReal.ofReal √(Real.pi / 2) := by
  rw [lintegral_enorm_rpow_stdGaussian E (by norm_num [hE]), hE]
  norm_num [Real.Gamma_one_half_eq, Real.rpow_neg, ← Real.sqrt_eq_rpow, Real.sqrt_div,
    Real.pi_pos.le, div_eq_inv_mul]

/-- In dimension three, the mean of `‖x‖ ^ (-2)` for a standard Gaussian vector `x` is `1`. -/
example (hE : Module.finrank ℝ E = 3) :
    ∫⁻ x, ‖x‖ₑ ^ (-2 : ℝ) ∂stdGaussian E = 1 := by
  have h : Real.Gamma (3 / 2) = 1 / 2 * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [lintegral_enorm_rpow_stdGaussian E (by norm_num [hE]), hE]
  norm_num [h, Real.Gamma_one_half_eq, Real.rpow_neg_one, hpi]

/-- The occupation measure of a planar Brownian motion over `[0, 1]` has expected `1`-energy
`(8 / 3) √(π / 2)`. -/
example (hE : Module.finrank ℝ E = 2) (hW : IsBrownian W P) :
    ∫⁻ ω, energy 1 ((nnvolume.restrict (Icc 0 1)).map (W · ω)) ∂P =
      ENNReal.ofReal (8 / 3 * √(Real.pi / 2)) := by
  rw [hW.lintegral_energy_map_nnvolume_Icc (by norm_num) (by norm_num [hE]) zero_le_one, hE]
  norm_num [Real.Gamma_one_half_eq, Real.rpow_neg, ← Real.sqrt_eq_rpow, Real.sqrt_div,
    Real.pi_pos.le, div_eq_inv_mul]

/-- In dimension three, the occupation measure over `[0, 1]` has infinite expected `2`-energy. -/
example (hE : Module.finrank ℝ E = 3) (hW : IsBrownian W P) :
    ∫⁻ ω, energy 2 ((nnvolume.restrict (Icc 0 1)).map (W · ω)) ∂P = ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  by_contra h
  simpa using
    (hW.lintegral_energy_map_nnvolume_Icc_lt_top_iff zero_lt_one).1 (lt_top_iff_ne_top.2 h)

/-- On the line, the occupation measure over `[0, 1]` has infinite expected `1`-energy. -/
example (hE : Module.finrank ℝ E = 1) (hW : IsBrownian W P) :
    ∫⁻ ω, energy 1 ((nnvolume.restrict (Icc 0 1)).map (W · ω)) ∂P = ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  by_contra h
  simpa [hE] using
    (hW.lintegral_energy_map_nnvolume_Icc_lt_top_iff zero_lt_one).1 (lt_top_iff_ne_top.2 h)
