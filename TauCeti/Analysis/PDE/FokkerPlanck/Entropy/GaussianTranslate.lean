/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FokkerPlanck.Entropy.Dissipation

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.FokkerPlanck.Entropy.Decay
import TauCeti.Probability.Distributions.Gibbs.Quadratic

/-!
# The entropy decay rate of the Gaussian translate flow

For the quadratic potential `V x = (κ / 2) ‖x‖²`, `κ > 0`, the Gibbs law is `π = N(0, κ⁻¹ I)`, and
the translates `N(e^{-κ t} a, κ⁻¹ I)` form a classical Fokker–Planck flow
(`TauCeti.isClassicalFokkerPlanckFlow_gaussianTranslate`). Its relative entropy with respect to
`π` is `(κ / 2) ‖e^{-κ t} a‖²`, which decays exactly at the rate `2 κ`.

Every classical flow for this potential decays at least at the rate `2 κ`, because `π` satisfies
the logarithmic Sobolev inequality with constant `κ⁻¹`. So on a nontrivial space `2 κ` is the
optimal exponential rate (`TauCeti.forall_klDiv_le_exp_mul_klDiv_div_two_mul_norm_sq_iff`). In
particular, on such a space no rate larger than `2 κ` can hold for all `κ`-strongly convex
potentials.

## Main results

* `TauCeti.klDiv_gaussianTranslate`: the relative entropy along the Gaussian translate flow.
* `TauCeti.klDiv_gaussianTranslate_eq_exp_mul`: it decays exactly like `exp (-2 κ t)`.
* `TauCeti.forall_klDiv_le_exp_mul_klDiv_div_two_mul_norm_sq_iff`: on a nontrivial space, the
  relative entropy decays at the rate `r` along every classical flow of the quadratic potential
  exactly when `r ≤ 2 κ`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 3.20, pp. 63–64.
-/

public section

open InformationTheory MeasureTheory Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {κ : ℝ}

/-- **The relative entropy along the Gaussian translate flow.** For `κ > 0`, the law with density
`exp (κ ⟪e^{-κ t} a, x⟫ - (κ / 2) ‖e^{-κ t} a‖²)` against the Gibbs law of `(κ / 2) ‖x‖²` has
relative entropy `(κ / 2) ‖e^{-κ t} a‖²`. -/
theorem klDiv_gaussianTranslate (hκ : 0 < κ) (a : E) (t : ℝ) :
    klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).withDensity fun x ↦ ENNReal.ofReal
        (Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - κ / 2 * ‖Real.exp (-κ * t) • a‖ ^ 2)))
        (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) =
      ENNReal.ofReal (κ / 2 * ‖Real.exp (-κ * t) • a‖ ^ 2) := by
  rw [withDensity_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq,
    klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq hκ]

/-- **Exact exponential decay along the Gaussian translate flow.** For `κ > 0`, the relative
entropy at time `t` is `exp (-2 κ (t - s))` times the relative entropy at time `s`. -/
theorem klDiv_gaussianTranslate_eq_exp_mul (hκ : 0 < κ) (a : E) (s t : ℝ) :
    klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).withDensity fun x ↦ ENNReal.ofReal
        (Real.exp (κ * ⟪Real.exp (-κ * t) • a, x⟫ - κ / 2 * ‖Real.exp (-κ * t) • a‖ ^ 2)))
        (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) =
      ENNReal.ofReal (Real.exp (-(2 * κ) * (t - s))) *
        klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).withDensity fun x ↦ ENNReal.ofReal
          (Real.exp (κ * ⟪Real.exp (-κ * s) • a, x⟫ - κ / 2 * ‖Real.exp (-κ * s) • a‖ ^ 2)))
          (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) := by
  rw [klDiv_gaussianTranslate hκ, klDiv_gaussianTranslate hκ,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have h : Real.exp (-κ * t) ^ 2 = Real.exp (-(2 * κ) * (t - s)) * Real.exp (-κ * s) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h]
  ring

/-- **The optimal rate of entropy decay for a quadratic potential.** On a nontrivial space and for
`κ > 0`, let `π` be the Gibbs law of `V x = (κ / 2) ‖x‖²`. The bound
`KL(h t π ‖ π) ≤ exp (-r (t - s)) KL(h s π ‖ π)` for `0 < s ≤ t` holds along every classical
Fokker–Planck flow `h` for `V` on `(0, ∞)` exactly when `r ≤ 2 κ`. -/
theorem forall_klDiv_le_exp_mul_klDiv_div_two_mul_norm_sq_iff [Nontrivial E] (hκ : 0 < κ)
    {r : ℝ} :
    (∀ h : ℝ → E → ℝ, IsClassicalFokkerPlanckFlow (fun x : E ↦ κ / 2 * ‖x‖ ^ 2) h (Ioi 0) →
      ∀ s t : ℝ, 0 < s → s ≤ t →
        klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).withDensity
            fun x ↦ ENNReal.ofReal (h t x)) (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) ≤
          ENNReal.ofReal (Real.exp (-r * (t - s))) *
            klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).withDensity
              fun x ↦ ENNReal.ofReal (h s x)) (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2)) ↔
      r ≤ 2 * κ := by
  refine ⟨fun H ↦ ?_, fun hr h hh s t hs hst ↦ ?_⟩
  · -- Compare the translate flow of a unit vector at the times `1` and `2`.
    obtain ⟨a, ha⟩ := exists_norm_eq E zero_le_one
    have h1 := H _ ((isClassicalFokkerPlanckFlow_gaussianTranslate hκ a).mono isOpen_Ioi
      (subset_univ _)) 1 2 one_pos one_le_two
    have hpos : 0 < κ / 2 * ‖Real.exp (-κ * 1) • a‖ ^ 2 := by
      rw [norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs]
      positivity
    rw [klDiv_gaussianTranslate_eq_exp_mul hκ a 1 2, klDiv_gaussianTranslate hκ,
      ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h1
    linarith
  · have hdiff : Differentiable ℝ fun x : E ↦ κ / 2 * ‖x‖ ^ 2 :=
      (differentiable_id.norm_sq ℝ).const_mul _
    refine (hh.klDiv_le_exp_mul_klDiv hdiff ordConnected_Ioi
      ((logSobolevInequality_gibbsMeasure_div_two_mul_norm_sq_iff hκ).2 le_rfl) hs
      (hs.trans_le hst) hst).trans ?_
    gcongr
    rw [div_inv_eq_mul]
    nlinarith [sub_nonneg.2 hst]

end TauCeti
