/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.PolarAngle
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Asymptotics

/-!
# Decay and asymptotics of the Fourier transform of the sphere

Let `d ≥ 2` and let `σ` be the uniform probability on the unit sphere of a real inner product
space of dimension `d`. Its Fourier transform
`σ̂(ξ) = ∫ exp (-2πi ⟪ξ, y⟫) dσ(y)` is a one-dimensional
integral in the polar angle. It decays like `(1 + |ξ|) ^ (-(d - 1) / 2)`
and has the leading asymptotic term
`c_d 2 ^ ((d - 1) / 2) Γ((d - 1) / 2) (2π|ξ|) ^ (-(d - 1) / 2) cos (2π|ξ| - (d - 1)π / 4)`.
The decay is one of the inputs to the Fourier restriction theorem for the sphere.

## Main results

* `TauCeti.integral_uniformSphereMeasure_cexp_eq_integral`: the polar-angle formula.
* `TauCeti.isBigO_integral_uniformSphereMeasure_cexp_sub_cos`: the leading asymptotic term.
* `TauCeti.exists_norm_integral_uniformSphereMeasure_cexp_le`: the decay bound.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter VIII, §3, display (26).
* DLMF, §10.7(i), formula 10.7.8.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Set
open scoped Real RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_uniformSphereMeasure_cexp_eq_besselZonal (ξ : E) :
    ∫ y : sphere (0 : E) 1,
        cexp (((-(2 * π * ⟪ξ, (y : E)⟫) : ℝ) : ℂ) * I) ∂Probability.uniformSphereMeasure E =
      besselZonal (Module.finrank ℝ E) ((-(2 * π) : ℝ) : ℂ) ‖ξ‖ := by
  rw [besselZonal_finrank_eq_integral_uniformSphereMeasure]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  congr 1
  push_cast
  ring

/-- **Polar-angle formula for the Fourier transform of the sphere.** In dimension `d ≥ 2`,
the mean of `exp (-2πi ⟪ξ, y⟫)` over the unit sphere is
`c_d ∫_{-1}^1 exp (-2πi |ξ| t) (1 - t²) ^ ((d - 3) / 2) dt`. -/
theorem integral_uniformSphereMeasure_cexp_eq_integral (hd : 2 ≤ Module.finrank ℝ E) (ξ : E) :
    ∫ y : sphere (0 : E) 1,
        cexp (((-(2 * π * ⟪ξ, (y : E)⟫) : ℝ) : ℂ) * I) ∂Probability.uniformSphereMeasure E =
      (Probability.polarConstant (Module.finrank ℝ E) : ℂ) *
        ∫ t in (-1 : ℝ)..1,
          cexp (((-(2 * π * ‖ξ‖ * t) : ℝ) : ℂ) * I) *
            (((1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) : ℝ) : ℂ) := by
  refine (Probability.integral_comp_inner_uniformSphereMeasure_eq_intervalIntegral
    (E := E) (F := ℂ) hd ξ (f := fun u : ℝ ↦ cexp (((-(2 * π * u) : ℝ) : ℂ) * I))
    (Continuous.aestronglyMeasurable (by fun_prop))).trans ?_
  simp only [Complex.real_smul, ← mul_assoc]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact mul_comm _ _

private theorem besselZonal_negative_frequency_eq (n : ℕ) (r : ℝ) :
    besselZonal n ((-(2 * π) : ℝ) : ℂ) r =
      besselZonal n (((2 * π * r : ℝ)) : ℂ) 1 := by
  have h := besselZonal_mul_right n (((2 * π : ℝ)) : ℂ) r 1
  rw [mul_one] at h
  have hneg : ((-(2 * π) : ℝ) : ℂ) = -(((2 * π : ℝ)) : ℂ) := by push_cast; ring
  rw [hneg, besselZonal_neg_left, h]
  push_cast
  rfl

/-- **Leading term of the Fourier transform of the sphere.** In dimension `d ≥ 2`, as `|ξ| → ∞`,
the Fourier transform equals
`c_d 2^((d-1)/2) Γ((d-1)/2) (2π|ξ|)^(-(d-1)/2) cos (2π|ξ| - (d-1)π/4)`,
up to an error `O(|ξ|^(-(d+1)/2))`. -/
theorem isBigO_integral_uniformSphereMeasure_cexp_sub_cos (hd : 2 ≤ Module.finrank ℝ E) :
    (fun ξ : E ↦
      (∫ y : sphere (0 : E) 1,
        cexp (((-(2 * π * ⟪ξ, (y : E)⟫) : ℝ) : ℂ) * I) ∂Probability.uniformSphereMeasure E) -
      ((Probability.polarConstant (Module.finrank ℝ E) *
        (2 : ℝ) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        Real.Gamma (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        (2 * π * ‖ξ‖) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
        Real.cos (2 * π * ‖ξ‖ - ((Module.finrank ℝ E : ℝ) - 1) * π / 4) : ℝ) : ℂ))
      =O[comap (fun ξ : E ↦ ‖ξ‖) atTop]
        fun ξ : E ↦ ‖ξ‖ ^ (-(((Module.finrank ℝ E : ℝ) + 1) / 2)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.1 (isBigO_besselZonal_sub_cos hd)
  set e : ℝ := -(((Module.finrank ℝ E : ℝ) + 1) / 2)
  refine isBigO_iff.2 ⟨|C| * (2 * π) ^ e, ?_⟩
  have hT : Tendsto (fun ξ : E ↦ ‖ξ‖) (comap (fun ξ : E ↦ ‖ξ‖) atTop) atTop :=
    tendsto_comap
  have hT' : Tendsto (fun ξ : E ↦ 2 * π * ‖ξ‖)
      (comap (fun ξ : E ↦ ‖ξ‖) atTop) atTop :=
    hT.const_mul_atTop (by positivity)
  filter_upwards [hT'.eventually hC, hT.eventually_gt_atTop 0] with ξ hξ hpos
  rw [integral_uniformSphereMeasure_cexp_eq_besselZonal,
    besselZonal_negative_frequency_eq]
  refine hξ.trans ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

/-- **Decay of the Fourier transform of the sphere.** In dimension `d ≥ 2`, the Fourier transform
of the uniform probability on the unit sphere is bounded by `C (1 + |ξ|) ^ (-(d - 1) / 2)` for
every frequency `ξ`. -/
theorem exists_norm_integral_uniformSphereMeasure_cexp_le (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      ‖∫ y : sphere (0 : E) 1,
        cexp (((-(2 * π * ⟪ξ, (y : E)⟫) : ℝ) : ℂ) * I) ∂Probability.uniformSphereMeasure E‖ ≤
        C * (1 + ‖ξ‖) ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselZonal_le hd
  refine ⟨C, hC0, fun ξ ↦ ?_⟩
  rw [integral_uniformSphereMeasure_cexp_eq_besselZonal, besselZonal_negative_frequency_eq]
  refine (hC _ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have hd' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · nlinarith [Real.two_le_pi, norm_nonneg ξ]
  · linarith

end TauCeti
