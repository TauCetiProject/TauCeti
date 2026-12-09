/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.MeasureTheory.Measure.Haar.ComplexRotation

/-!
# Reproducing formula for entire functions with an integrable Gaussian weight

Write `N = Fintype.card ι`, `|w|² = ∑ i, ‖w i‖²` and `⟨w, z⟩ = ∑ i, conj (w i) * z i` on
`ι → ℂ`, and let `μ = π^(-N) dw` be Lebesgue measure divided by `π^N`; the measure with density
`exp (-|w|²)` with respect to `μ` is a probability measure. For an entire function `F` on
`ι → ℂ` with `‖F‖₁ = ∫ |F(w)| exp (-|w|²/2) dμ < ∞`:

* `F` is reproduced by the Bargmann kernel: `∫ F(w) exp ⟨w, z⟩ exp (-|w|²) dμ = F(z)`;
* `|F(z)| exp (-|z|²/2) ≤ ‖F‖₁` for every `z`;
* `|F|² exp (-|w|²)` is integrable and `∫ |F(w)|² exp (-|w|²) dμ ≤ ‖F‖₁²`.

The first statement reduces, after the translation `w = z + u`, to the Gaussian mean value
property `∫ H(u) exp (-|u|²) dμ = H(0)` of an entire `H`. This holds because the measure and the
weight are invariant under the rotations `u ↦ e^{iθ} u` (`MeasureTheory.Measure.
integral_comp_smul_of_norm_eq_one`), and averaging over `θ` replaces `H(u)` by the circle average
of `λ ↦ H(λ u)`, which is `H(0)` (`DiffContOnCl.circleAverage`). The exponential case of the
reproducing formula is `TauCeti.integral_cexp_reproducing`.

## Main results

* `TauCeti.integral_mul_cexp_neg_sum_norm_sq`: the Gaussian mean value property, and
  `TauCeti.integral_mul_cexp_neg_sum_norm_sq_volume`, its form for Lebesgue measure.
* `TauCeti.integral_mul_cexp_reproducing`: the reproducing formula.
* `TauCeti.norm_mul_exp_neg_sum_norm_sq_div_two_le_integral`: the pointwise bound by `‖F‖₁`.
* `TauCeti.integrable_norm_sq_mul_exp_neg_sum_norm_sq`,
  `TauCeti.integral_norm_sq_mul_exp_neg_sum_norm_sq_le`: the weighted `L²` bound by `‖F‖₁`.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214,
  https://doi.org/10.1002/cpa.3160140303.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open MeasureTheory Complex
open scoped ComplexConjugate Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The Bargmann kernel against the Gaussian weight is bounded by Gaussians in both variables:
`|exp ⟨w, z⟩ exp (-|w|²)| ≤ exp (|z|²/2) exp (-|w|²/2)`, since `Re ⟨w, z⟩ ≤ |w|²/2 + |z|²/2`. -/
theorem norm_cexp_sum_conj_mul_mul_cexp_neg_sum_le (w z : ι → ℂ) :
    ‖cexp (∑ i, conj (w i) * z i) * cexp (-∑ i, (‖w i‖ : ℂ) ^ 2)‖ ≤
      Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2) := by
  simp only [norm_mul, norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have hre : (-∑ i, (‖w i‖ : ℂ) ^ 2).re = -∑ i, ‖w i‖ ^ 2 := by
    simp [← ofReal_pow]
  -- Each term satisfies `Re (conj a * b) ≤ |a| |b| ≤ |a|²/2 + |b|²/2`.
  have hterm (i : ι) : (conj (w i) * z i).re ≤ ‖w i‖ ^ 2 / 2 + ‖z i‖ ^ 2 / 2 := by
    have h := two_mul_le_add_sq ‖w i‖ ‖z i‖
    have h' := re_le_norm (conj (w i) * z i)
    rw [norm_mul, norm_conj] at h'
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum
  rw [hre, re_sum]
  linarith

/-- The reproducing integrand `F(w) exp ⟨w, z⟩ exp (-|w|²)` is dominated by `exp (|z|²/2)` times
the weight `|F(w)| exp (-|w|²/2)` of `‖F‖₁`. -/
private theorem norm_mul_cexp_sum_conj_mul_mul_cexp_neg_sum_le (F : (ι → ℂ) → ℂ)
    (w z : ι → ℂ) :
    ‖F w * (cexp (∑ i, conj (w i) * z i) * cexp (-∑ i, (‖w i‖ : ℂ) ^ 2))‖ ≤
      Real.exp ((∑ i, ‖z i‖ ^ 2) / 2) * (‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) := by
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_cexp_sum_conj_mul_mul_cexp_neg_sum_le w z)
    (norm_nonneg _)

/-- **Gaussian mean value property for Lebesgue measure.** For an entire function `H` on
`ι → ℂ` such that `H(u) exp (-|u|²)` is integrable, `∫ H(u) exp (-|u|²) du = π^N H(0)`, where
`N = Fintype.card ι` and `|u|² = ∑ i, ‖u i‖²`. -/
theorem integral_mul_cexp_neg_sum_norm_sq_volume {H : (ι → ℂ) → ℂ}
    (hH : Differentiable ℂ H) (hi : Integrable fun u ↦ H u * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2)) :
    ∫ u, H u * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2) = H 0 * (π : ℂ) ^ Fintype.card ι := by
  set g : (ι → ℂ) → ℂ := fun u ↦ H u * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2) with hg
  have hgc : Continuous g := by have := hH.continuous; fun_prop
  have hc (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hrot (θ : ℝ) (f : (ι → ℂ) → ℂ) :=
    volume.integral_comp_smul_of_norm_eq_one (hc θ) f
  have hrotn (θ : ℝ) (f : (ι → ℂ) → ℝ) :=
    volume.integral_comp_smul_of_norm_eq_one (hc θ) f
  -- Averaging over the angle, the inner integral is a circle average of `λ ↦ H (λ • u)`.
  have hcirc (u : ι → ℂ) : ∫ θ in Set.Ioc 0 (2 * π), g (circleMap 0 1 θ • u) =
      2 * π * (H 0 * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2)) := by
    have hmean := ((hH.comp (differentiable_id.smul_const u)).diffContOnCl
      (s := Metric.ball 0 |1|)).circleAverage
    simp only [Real.circleAverage_def, Function.comp_def, id_eq, zero_smul] at hmean
    simp only [hg, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    rw [integral_mul_const, ← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← hmean,
      real_smul]
    push_cast
    field_simp
  have hint : Integrable (Function.uncurry fun θ u ↦ g (circleMap 0 1 θ • u))
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) := by
    refine (integrable_prod_iff (hgc.comp (((continuous_circleMap 0 1).comp
      continuous_fst).smul continuous_snd)).aestronglyMeasurable).2
      ⟨ae_of_all _ fun θ ↦ ?_, ?_⟩
    · exact ((volume.measurePreserving_smul_of_norm_eq_one (hc θ)).integrable_comp
        hgc.aestronglyMeasurable).2 hi
    · exact (integrable_const (∫ u, ‖g u‖)).congr
        (ae_of_all _ fun θ ↦ (hrotn θ fun u ↦ ‖g u‖).symm)
  have hgauss : ∫ u : ι → ℂ, cexp (-∑ i, (‖u i‖ : ℂ) ^ 2) = (π : ℂ) ^ Fintype.card ι := by
    simpa using integral_cexp_neg_sum_mul_norm_sq_add (ι := ι) (a := fun _ ↦ 1) (by simp) 0 0
  have hswap : ∫ θ in Set.Ioc 0 (2 * π), ∫ u, g (circleMap 0 1 θ • u) =
      ∫ u, ∫ θ in Set.Ioc 0 (2 * π), g (circleMap 0 1 θ • u) :=
    integral_integral_swap hint
  rw [integral_congr_ae (ae_of_all _ fun θ ↦ hrot θ g),
    integral_congr_ae (ae_of_all _ hcirc)] at hswap
  simp only [setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le,
    integral_const_mul, hgauss, sub_zero, real_smul] at hswap
  have h2π : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast at hswap
  exact mul_left_cancel₀ h2π hswap

/-- **Gaussian mean value property.** For an entire function `H` on `ι → ℂ` such that
`H(u) exp (-|u|²)` is integrable, `∫ H(u) exp (-|u|²) dμ = H(0)` for the measure
`μ = π^(-N) du`, where `N = Fintype.card ι` and `|u|² = ∑ i, ‖u i‖²`. -/
theorem integral_mul_cexp_neg_sum_norm_sq {H : (ι → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hi : Integrable fun u ↦ H u * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2)) :
    ∫ u, H u * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) = H 0 := by
  rw [integral_smul_measure, integral_mul_cexp_neg_sum_norm_sq_volume hH hi,
    ENNReal.toReal_ofReal (by positivity), real_smul]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [mul_left_comm, ← mul_pow, one_div_mul_cancel hπ, one_pow, mul_one]

/-- **Reproducing formula.** Let `F` be an entire function on `ι → ℂ` with
`∫ |F(w)| exp (-|w|²/2) dw < ∞`. Then for every `z`,
`∫ F(w) exp (∑ i, conj (w i) z i) exp (-|w|²) dμ = F(z)` for the measure `μ = π^(-N) dw`,
where `N = Fintype.card ι` and `|w|² = ∑ i, ‖w i‖²`. -/
theorem integral_mul_cexp_reproducing {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) (z : ι → ℂ) :
    ∫ w, F w * (cexp (∑ i, conj (w i) * z i) * cexp (-∑ i, (‖w i‖ : ℂ) ^ 2))
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) = F z := by
  have hK : Integrable fun w ↦
      F w * (cexp (∑ i, conj (w i) * z i) * cexp (-∑ i, (‖w i‖ : ℂ) ^ 2)) := by
    have := hF.continuous
    refine (h1.const_mul (Real.exp ((∑ i, ‖z i‖ ^ 2) / 2))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun w ↦ norm_mul_cexp_sum_conj_mul_mul_cexp_neg_sum_le F w z)
  -- After the translation `w = z + u` the kernel becomes `exp (-⟨z, u⟩) exp (-|u|²)`.
  have hshift (u : ι → ℂ) : F (z + u) * (cexp (∑ i, conj ((z + u) i) * z i) *
      cexp (-∑ i, (‖(z + u) i‖ : ℂ) ^ 2)) =
      F (z + u) * cexp (-∑ i, conj (z i) * u i) * cexp (-∑ i, (‖u i‖ : ℂ) ^ 2) := by
    rw [mul_assoc, ← exp_add, ← exp_add]
    congr 2
    simp only [← mul_conj', Pi.add_apply, map_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← integral_add_left_eq_self _ z]
  simp only [hshift]
  have hH : Differentiable ℂ fun u ↦ F (z + u) * cexp (-∑ i, conj (z i) * u i) :=
    (hF.comp (differentiable_id.const_add z)).mul (by fun_prop)
  have hi := hK.comp_add_left z
  simp only [hshift] at hi
  simpa using integral_mul_cexp_neg_sum_norm_sq hH hi

/-- **Pointwise bound.** Let `F` be an entire function on `ι → ℂ` with
`‖F‖₁ = ∫ |F(w)| exp (-|w|²/2) dμ < ∞` for the measure `μ = π^(-N) dw`, where
`N = Fintype.card ι` and `|w|² = ∑ i, ‖w i‖²`. Then `|F(z)| exp (-|z|²/2) ≤ ‖F‖₁` for every `z`. -/
theorem norm_mul_exp_neg_sum_norm_sq_div_two_le_integral {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) (z : ι → ℂ) :
    ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) ≤
      ∫ w, ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
        ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) := by
  set A := Real.exp ((∑ i, ‖z i‖ ^ 2) / 2)
  -- Bound the norm of the reproducing integral by the integral of the norm.
  have hle : ‖F z‖ ≤ A * ∫ w, ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) := by
    rw [← integral_const_mul]
    refine (congrArg norm (integral_mul_cexp_reproducing hF h1 z)).symm.trans_le ?_
    exact norm_integral_le_of_norm_le ((h1.smul_measure ENNReal.ofReal_ne_top).const_mul A)
      (ae_of_all _ fun w ↦ norm_mul_cexp_sum_conj_mul_mul_cexp_neg_sum_le F w z)
  calc ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)
      ≤ A * (∫ w, ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
        ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume)) *
          Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = _ := by
        rw [mul_comm A, mul_assoc, ← Real.exp_add]
        ring_nf
        simp

/-- The weight of the `L²` norm is the square of the weight of the `L¹` norm, and the pointwise
bound turns one factor into `‖F‖₁`. -/
private theorem norm_sq_mul_exp_neg_sum_norm_sq_le {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) (z : ι → ℂ) :
    ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ≤
      (∫ w, ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
        ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume)) *
        (‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) := by
  have hsq : ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) =
      (‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) *
        (‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) := by
    rw [mul_mul_mul_comm, ← Real.exp_add, ← sq]
    ring_nf
  rw [hsq]
  exact mul_le_mul_of_nonneg_right (norm_mul_exp_neg_sum_norm_sq_div_two_le_integral hF h1 z)
    (by positivity)

/-- **Integrability of the `L²` weight.** For an entire function `F` on `ι → ℂ` with
`∫ |F(w)| exp (-|w|²/2) dw < ∞`, where `|w|² = ∑ i, ‖w i‖²`, the function
`|F(w)|² exp (-|w|²)` is integrable. -/
theorem integrable_norm_sq_mul_exp_neg_sum_norm_sq {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) :
    Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) := by
  have := hF.continuous
  refine (h1.const_mul (∫ w, ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
    ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_sq_mul_exp_neg_sum_norm_sq_le hF h1 w

/-- **The `L²` norm is bounded by the `L¹` norm.** Let `F` be an entire function on `ι → ℂ` with
`‖F‖₁ = ∫ |F(w)| exp (-|w|²/2) dμ < ∞` for the measure `μ = π^(-N) dw`, where
`N = Fintype.card ι` and `|w|² = ∑ i, ‖w i‖²`. Then `∫ |F(w)|² exp (-|w|²) dμ ≤ ‖F‖₁²`. -/
theorem integral_norm_sq_mul_exp_neg_sum_norm_sq_le {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) :
    ∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
        ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) ≤
      (∫ w, ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
        ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume)) ^ 2 := by
  rw [sq, ← integral_const_mul]
  exact integral_mono ((integrable_norm_sq_mul_exp_neg_sum_norm_sq hF h1).smul_measure
    ENNReal.ofReal_ne_top) ((h1.smul_measure ENNReal.ofReal_ne_top).const_mul _)
    (norm_sq_mul_exp_neg_sum_norm_sq_le hF h1)

end TauCeti
