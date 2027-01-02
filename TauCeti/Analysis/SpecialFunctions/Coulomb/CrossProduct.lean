/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import TauCeti.Analysis.SpecialFunctions.Coulomb.Ladder
import TauCeti.Analysis.SpecialFunctions.Coulomb.Origin
import TauCeti.Analysis.SpecialFunctions.Coulomb.PowerSeries

/-!
# Cross-product of consecutive Coulomb waves

The ladder relations make the cross-product constant on the positive half-line.
Its limit at the origin fixes the constant (DLMF [33.2.13](https://dlmf.nist.gov/33.2.E13)).
-/

public section

open Complex Filter Set Topology

namespace TauCeti

/-- The cross-product of consecutive regular and irregular waves (DLMF 33.2.13). -/
theorem coulombF_mul_coulombG_sub (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombF ℓ η ρ * coulombG (ℓ + 1) η ρ - coulombF (ℓ + 1) η ρ * coulombG ℓ η ρ =
      (((ℓ : ℝ) + 1) / Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) : ℝ) := by
  rw [← coulombC_div_mul_succ]
  set D : ℝ → ℂ := fun x ↦
    coulombF ℓ η x * coulombG (ℓ + 1) η x - coulombF (ℓ + 1) η x * coulombG ℓ η x with hD
  -- By the ladder relations the derivative vanishes.
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt D 0 x := fun x hx ↦ by
    have hF := hasDerivAt_coulomb_ladder (X := coulombF) (by simp) ℓ η (ne_of_gt hx)
    have hG := hasDerivAt_coulomb_ladder (X := coulombG) (by simp) ℓ η (ne_of_gt hx)
    exact ((hF.2.mul hG.1).sub (hF.1.mul hG.2)).congr_deriv (by ring)
  have hconst : ∀ x ∈ Ioi (0 : ℝ), D x = D ρ := fun x hx ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy ↦ (hder y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hder y hy).deriv) hx hρ
  -- The value is the limit at the origin, where `F_{ℓ+1} G_ℓ` vanishes to second order.
  have hφ (n : ℕ) : Tendsto (fun x : ℝ ↦ (coulombC n η : ℂ) * coulombFReduced n η x) (𝓝[>] 0)
      (𝓝 (coulombC n η)) := by
    have hc : Continuous fun x : ℝ ↦ (coulombC n η : ℂ) * coulombFReduced n η x :=
      continuous_const.mul ((differentiable_coulombFReduced n η).continuous.comp continuous_ofReal)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ((hφ ℓ).mul (tendsto_pow_mul_coulombG (ℓ + 1) η)).sub
    (((hφ (ℓ + 1)).mul hsq).mul (tendsto_pow_mul_coulombG ℓ η))
  have hD' : Tendsto D (𝓝[>] 0) (𝓝 (D ρ)) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hconst x hx).symm)
  have heq := tendsto_nhds_unique hD' (hlim.congr fun x ↦ ?_)
  · refine heq.trans ?_
    push_cast
    ring
  · simp only [hD, coulombF_eq_mul_coulombFReduced]
    ring

end TauCeti
