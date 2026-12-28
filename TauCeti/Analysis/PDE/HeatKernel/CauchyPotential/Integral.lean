/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.Holder.Interpolation

/-!
# The heat semigroup as a time integral

For a bounded `C²` function `g` with bounded second derivative and values in a Banach space, and for
`0 ≤ t`, the change of the Cauchy potential `heatCauchyPotential g t x` from time `0` to time `t` is
the integral over `[0, t]` of the Cauchy potential of the Laplacian `Δ g`
(`TauCeti.heatCauchyPotential_sub_eq_integral`). This is Duhamel's identity at a single point.
`TauCeti.heatCauchyPotential_half_sub_eq_integral` is the identity for the semigroup at half speed,
the transition semigroup of Brownian motion.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.3.1.
-/

public section

open Laplacian

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {g : E → F} {M₀ M₂ : ℝ}

/-- **Duhamel's identity at a point.** For a bounded `C²` function `g` with bounded second
derivative and values in a Banach space, and for `0 ≤ t`, the difference
`heatCauchyPotential g t x - g x` is the integral of `heatCauchyPotential (Δ g) s x` over `s` in
`[0, t]`. -/
theorem heatCauchyPotential_sub_eq_integral (hg : ContDiff ℝ 2 g) (h₀ : ∀ y, ‖g y‖ ≤ M₀)
    (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatCauchyPotential g t x - g x = ∫ s in (0 : ℝ)..t, heatCauchyPotential (Δ g) s x := by
  -- A bounded function with bounded second derivative has a bounded first derivative.
  have h₁ (z : E) : ‖fderiv ℝ g z‖ ≤ 2 * M₀ + M₂ := by
    rw [← norm_iteratedFDeriv_one]
    simpa only [div_one, mul_one] using
      ContDiff.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_le (k := 0)
        (by simpa only [Nat.cast_zero, zero_add] using hg)
        (fun y ↦ norm_iteratedFDeriv_zero.trans_le (h₀ y))
        (fun y ↦ (norm_fderiv_fderiv g y).symm.trans_le (h₂ y)) one_pos z
  have hc {h : E → F} {M : ℝ} (hh : Continuous h) (hM : ∀ z, ‖h z‖ ≤ M) :
      Continuous fun s : ℝ ↦ heatCauchyPotential h s x :=
    (continuous_heatCauchyPotential hh hM).comp (f := fun s : ℝ ↦ (s, x)) (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hc hg.continuous h₀).continuousOn
    (fun s hs ↦ hasDerivAt_heatCauchyPotential hg h₀ h₁ h₂ hs.1 x)
    ((hc hg.continuous_laplacian fun z ↦ (norm_laplacian_le g z).trans
      (mul_le_mul_of_nonneg_left (h₂ z) (Nat.cast_nonneg _))).intervalIntegrable _ _)
  simpa using h.symm

/-- **Duhamel's identity at half speed.** For a bounded `C²` function `g` with bounded second
derivative and values in a Banach space, and for `0 ≤ t`, the difference
`heatCauchyPotential g (t / 2) x - g x` is the integral of
`2⁻¹ • heatCauchyPotential (Δ g) (s / 2) x` over `s` in `[0, t]`. -/
theorem heatCauchyPotential_half_sub_eq_integral (hg : ContDiff ℝ 2 g) (h₀ : ∀ y, ‖g y‖ ≤ M₀)
    (h₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatCauchyPotential g (t / 2) x - g x =
      ∫ s in (0 : ℝ)..t, (2⁻¹ : ℝ) • heatCauchyPotential (Δ g) (s / 2) x := by
  rw [heatCauchyPotential_sub_eq_integral hg h₀ h₂ (by positivity), intervalIntegral.integral_smul,
    intervalIntegral.inv_smul_integral_comp_div (fun s ↦ heatCauchyPotential (Δ g) s x) 2, zero_div]

end TauCeti
