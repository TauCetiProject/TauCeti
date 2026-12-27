/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Density

/-!
# Normalized electric Hamiltonian

The normalized density is Schwartz. The divergence in the pointwise comparison
integrates to zero, so the Hamiltonian factors through two real L² pairings.
Holding the multiplier fixed at the reference leaves precisely the nonnegative
quadratic energy of the electric perturbation.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped RealInnerProductSpace

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

/-- The relative density is a Schwartz function, including in sectors with nonzero charge. -/
theorem exists_schwartzMap_eq_relativeDensity (z : ReferencePerturbation) :
    ∃ f : 𝓢(ℝ³, ℝ), ⇑f = relativeDensity b c z := by
  let K := bilinLeftCLM (innerSL ℝ) z.1.hasTemperateGrowth z.1
  let P := smulLeftCLM ℝ z.2 (referenceChargeDensity b c + divergenceCLM ℝ³ z.1)
  refine ⟨(2 : ℝ)⁻¹ • K - P - divergenceCLM ℝ³ (smulLeftCLM ℝ³ (referencePotential b c) z.1), ?_⟩
  funext x
  rw [relativeDensity_eq_sub_divergence]
  have hK : K x = ‖z.1 x‖ ^ 2 := by
    simp only [K, bilinLeftCLM_apply]
    exact (innerSL_apply_apply ℝ (z.1 x) (z.1 x)).trans (real_inner_self_eq_norm_sq _)
  simp only [P, sub_apply, smul_apply, hK, smulLeftCLM_apply_apply z.2.hasTemperateGrowth,
    smul_eq_mul, div_eq_inv_mul]

theorem integrable_relativeDensity (z : ReferencePerturbation) :
    Integrable (relativeDensity b c z) := by
  obtain ⟨f, hf⟩ := exists_schwartzMap_eq_relativeDensity b c z
  rw [← hf]
  exact f.integrable

/-- Electric energy with the multiplier term, relative to the matched reference. -/
def relativeEnergy (z : ReferencePerturbation) : ℝ := ∫ x, relativeDensity b c z x

theorem relativeEnergy_eq_integral (z : ReferencePerturbation) :
    relativeEnergy b c z = ∫ x, relativeDensity b c z x :=
  (rfl)

@[simp]
theorem relativeEnergy_zero : relativeEnergy b c 0 = 0 := by
  simp [relativeEnergy_eq_integral]

/-- The energy equals half the squared `L²` norm of the electric perturbation minus
the pairing of the multiplier perturbation with the total charge density. -/
theorem relativeEnergy_eq (z : ReferencePerturbation) :
    relativeEnergy b c z = (∫ x, ‖z.1 x‖ ^ 2) / 2 -
      ∫ x, z.2 x * (referenceChargeDensity b c + divergenceCLM ℝ³ z.1) x := by
  have hK : Integrable (fun x ↦ ‖z.1 x‖ ^ 2) := by
    simpa using (z.1.integrable_norm_pow_mul_norm_sq (μ := volume) 0)
  have hP := z.2.integrable_mul (μ := volume) (referenceChargeDensity b c + divergenceCLM ℝ³ z.1)
  let v := smulLeftCLM ℝ³ (referencePotential b c) z.1
  have hD : ∫ x, divergenceCLM ℝ³ v x = 0 := by
    simp_rw [divergenceCLM_apply]
    exact v.integral_trace_fderiv_eq_zero volume
  simp_rw [relativeEnergy_eq_integral, relativeDensity_eq_sub_divergence]
  rw [integral_sub ((hK.div_const 2).sub' hP) (divergenceCLM ℝ³ v).integrable, hD, sub_zero,
    integral_sub (hK.div_const 2) hP, integral_div]

/-- For `z = (u, φ)`, the relative energy is `‖u‖²/2 − ⟪φ, div (E₀ + u)⟫`,
with both the norm and the inner product taken in `L²`. -/
theorem relativeEnergy_eq_norm_sub_inner (z : ReferencePerturbation) :
    relativeEnergy b c z = ‖z.1.toLp 2 volume‖ ^ 2 / 2 -
      ⟪z.2.toLp 2 volume, (referenceChargeDensity b c + divergenceCLM ℝ³ z.1).toLp 2 volume⟫ := by
  rw [relativeEnergy_eq, norm_toLp_sq, inner_toLp]
  simp only [Real.inner_apply]

/-- With the multiplier fixed at its reference value, the relative energy is `(∫ ‖u‖²)/2`. -/
theorem relativeEnergy_mk_zero (u : 𝓢(ℝ³, ℝ³)) :
    relativeEnergy b c (u, 0) = (∫ x, ‖u x‖ ^ 2) / 2 := by
  simp [relativeEnergy_eq]

/-- The relative energy is nonnegative when the multiplier perturbation vanishes. -/
theorem relativeEnergy_mk_zero_nonneg (u : 𝓢(ℝ³, ℝ³)) : 0 ≤ relativeEnergy b c (u, 0) := by
  rw [relativeEnergy_mk_zero]
  positivity

/-- With the multiplier fixed, the relative energy vanishes exactly when `u = 0`. -/
@[simp]
theorem relativeEnergy_mk_zero_eq_zero_iff {u : 𝓢(ℝ³, ℝ³)} :
    relativeEnergy b c (u, 0) = 0 ↔ u = 0 := by
  rw [relativeEnergy_mk_zero, div_eq_zero_iff]
  simp [integral_norm_sq_eq_zero_iff]

end TauCeti.Maxwell
