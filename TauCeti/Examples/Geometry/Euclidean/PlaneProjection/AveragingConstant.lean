/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Geometry.Euclidean.PlaneProjection.AveragingConstant
import TauCeti.MeasureTheory.Measure.RieszCapacity.Interval

/-!
# Values of the constant in the averaging identity for energies

The constant `C_α = ∫⁻ θ in Ico 0 π, |cos θ| ^ (-α)` is `π` at `α = 0`, `2` at `α = -1` and
`√π Γ(1/4) / Γ(3/4)` at `α = 1/2`. For Lebesgue measure on the unit segment `[0, 1] × {0}` and
`α < 1`, the integral over the directions of the energies of the projections is
`C_α · 2 / ((1 - α) (2 - α))`.
-/

open MeasureTheory Set TauCeti
open scoped ENNReal Real

example : ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-0 : ℝ) = ENNReal.ofReal π := by
  rw [setLIntegral_abs_cos_rpow_eq_ofReal_Gamma zero_lt_one]
  norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]

example : ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-(-1) : ℝ) = 2 := by
  have h : Real.Gamma (1 - -1 / 2) = 1 / 2 * √π := by
    rw [show (1 : ℝ) - -1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [setLIntegral_abs_cos_rpow_eq_ofReal_Gamma (by norm_num), h,
    show (1 - -1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, ← ENNReal.ofReal_ofNat 2]
  congr 1
  field_simp

example : ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-(1 / 2) : ℝ) =
    ENNReal.ofReal (√π * Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) := by
  rw [setLIntegral_abs_cos_rpow_eq_ofReal_Gamma (by norm_num)]
  norm_num

/-- The averaging identity for Lebesgue measure on the unit segment of the first axis. -/
example {α : ℝ} (hα : α < 1) :
    ∫⁻ θ in Ico 0 π, energy α (((volume.restrict (Icc (0 : ℝ) 1)).map
        (EuclideanSpace.single (0 : Fin 2))).map (planeLineProj θ)) =
      ENNReal.ofReal (√π * Real.Gamma ((1 - α) / 2) / Real.Gamma (1 - α / 2)) *
        ENNReal.ofReal (2 / ((1 - α) * (2 - α))) := by
  have hiso : Isometry (EuclideanSpace.single (0 : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2)) :=
    Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ => ℝ) 0)
  rw [setLIntegral_energy_map_planeLineProj, setLIntegral_abs_cos_rpow_eq_ofReal_Gamma hα,
    hiso.energy_map hiso.isClosedEmbedding.measurableEmbedding,
    energy_volume_restrict_Icc hα zero_le_one]
  simp
