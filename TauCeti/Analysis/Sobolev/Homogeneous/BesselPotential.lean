/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv

/-!
# The gradient seminorm on the Bessel-potential space `H¹`

The homogeneous Sobolev seminorm of the `L²` function represented by an element of `H¹`
is the square sum of its directional derivative norms. This identifies the Fourier-side
gradient term used in wave energies with a continuous function on `H¹`.
-/

public section

open MeasureTheory
open scoped ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The squared homogeneous gradient seminorm is the difference of the squared `H¹` and
`L²` norms, multiplied by `4π²`. The factor reflects Mathlib's Fourier normalization. -/
theorem eHomogeneousSobolevNorm_inclusionLp_one_sq (u : H^{1}(E, F)) :
    (Lp.eHomogeneousSobolevNorm (inclusionLp zero_le_one u) 1).toReal ^ 2 =
      (2 * Real.pi) ^ 2 * (‖u‖ ^ 2 - ‖inclusionLp zero_le_one u‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  let v := u.copy (0 + 1) (by norm_num)
  let d := fun i ↦ (lineDerivCLM (s := 0) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v).toLp
  have hd (i) : ∂_{b i} u.toDistr = (d i : 𝓢'(E, F)) := by
    rw [← toDistr_copy u (by norm_num : (1 : ℝ) = 0 + 1),
      ← toDistr_lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) (s := 0),
      ← toTemperedDistribution_toLp_zero]
  have h := Lp.eHomogeneousSobolevNorm_one_sq b (inclusionLp zero_le_one u)
    (d := d) (fun i ↦ by rw [toTemperedDistribution_inclusionLp]; exact hd i)
  have hreal : (Lp.eHomogeneousSobolevNorm (inclusionLp zero_le_one u) 1).toReal ^ 2 =
      ∑ i, ‖d i‖ ^ 2 := by
    simpa [ENNReal.toReal_sum] using congrArg ENNReal.toReal h
  have hnorm := norm_sq_eq_norm_sq_add_mul_sum_norm_sq b u
    (toTemperedDistribution_inclusionLp zero_le_one u).symm hd
  rw [hreal]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hπ] at hnorm
  nlinarith

/-- The squared homogeneous gradient seminorm is continuous on `H¹`. -/
theorem continuous_eHomogeneousSobolevNorm_inclusionLp_one_sq :
    Continuous fun u : H^{1}(E, F) ↦
      (Lp.eHomogeneousSobolevNorm (inclusionLp zero_le_one u) 1).toReal ^ 2 := by
  simp_rw [eHomogeneousSobolevNorm_inclusionLp_one_sq]
  fun_prop

end BesselPotentialSpace
