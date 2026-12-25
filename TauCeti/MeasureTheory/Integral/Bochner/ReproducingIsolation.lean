/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Fubini reproducing-kernel isolation estimates

Let `(Θ, ρ)` be a probability space and `(H, μ)` an s-finite measure space. Suppose a family of
functions `W : Θ → H → 𝕜` with `‖W θ h‖ ≤ B` has `ρ`-mean `∫ θ, W θ h ∂ρ = m h * a` for a kernel
`m : H → 𝕜` and a nonzero scalar `a : 𝕜`, and suppose a target function `K₀ : H → 𝕜` is
approximated by functions `K θ` with `‖K θ h - K₀ h‖ ≤ δ * w h`, where `0 ≤ δ`, such that
`∫ h, K θ h * ψ h * W θ h ∂μ = 0` for almost every `θ`. If one slice `K θ₀` satisfies the
reproducing identity `∫ h, (K θ₀ h * ψ h) * m h ∂μ = I • K θ₀ h₀` with `I > 0`, and
`∫ h, w h * ‖ψ h‖ ∂μ ≤ C * I` with `w h₀ ≤ 1`, then, under the integrability assumptions needed for
Fubini's theorem and for the slices and the weight `w * ‖ψ‖`, the point value `K₀ h₀` is small:
`‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ`.

The motivating case bounds the value at the identity `h₀ = 1` of a theta kernel `K₀` on a real
unitary group `H`. There `F` is a holomorphic form, `x` is a point where `‖F‖` exceeds half its
supremum, `a` is the conjugate of `F x`, and the functions `W θ` are the conjugates of the
translates `h ↦ F (x * h)` twisted by a circle `Θ`, whose average over the circle is `a` times the
conjugate `m` of the basic holomorphic function of the same weight. Thus `B / ‖a‖ ≤ 2`, and the
estimate says that `K₀ 1` is of the order of the error `δ` as soon as kernels close to `K₀` pair to
zero with `F` near such points `x`.

## Main results

* `TauCeti.norm_integral_mul_le_of_norm_sub_le_of_integral_eq_zero`: perturbation bound
  `‖∫ h, K₁ h * ψ h * W h ∂μ‖ ≤ 2 * δ * B * ∫ h, w h * ‖ψ h‖ ∂μ` when `‖W h‖ ≤ B`, `K₁` and `K₂` are
  both within `δ * w` of `K₀`, and `∫ h, K₂ h * ψ h * W h ∂μ = 0`, for integrable `K₂ * ψ * W` and
  `w * ‖ψ‖`.
* `TauCeti.norm_apply_le_of_ae_integral_eq_zero_of_integral_eq_smul`: the combined isolation
  estimate `‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ` described above.

## Provenance

Adapted from `New.Data.norm_apply_one_le_of_forall_isPeak` (and its helpers
`integral_mul_norm_apply_one_mul_le` and `norm_integral_mul_holMinorsPi_mul_le`) in
`grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `UnitAddCircle`, `GInf D.E s`,
`holMinorsPi`, and `ℂ` to an arbitrary probability space `(Θ, ρ)`, an arbitrary s-finite measure
space `(H, μ)`, and an arbitrary normed division ring `𝕜` that is a normed `ℝ`-algebra.
-/

public section

open MeasureTheory

namespace TauCeti

section Perturbation

variable {H 𝕜 : Type*} [MeasurableSpace H] {μ : Measure H}
  [NonUnitalNormedRing 𝕜] [NormedSpace ℝ 𝕜]

/-- **Orthogonal perturbation bound.** If, almost everywhere, `K₁` and `K₂` are both within `δ * w`
of `K₀` and `‖W h‖ ≤ B`, if `K₂ * ψ * W` and `w * ‖ψ‖` are `μ`-integrable, and if
`∫ h, K₂ h * ψ h * W h ∂μ = 0`, then
`‖∫ h, K₁ h * ψ h * W h ∂μ‖ ≤ 2 * δ * B * ∫ h, w h * ‖ψ h‖ ∂μ`. -/
theorem norm_integral_mul_le_of_norm_sub_le_of_integral_eq_zero
    {K₀ K₁ K₂ ψ W : H → 𝕜} {w : H → ℝ} {B δ : ℝ}
    (hW : ∀ᵐ h ∂μ, ‖W h‖ ≤ B)
    (hK₁ : ∀ᵐ h ∂μ, ‖K₁ h - K₀ h‖ ≤ δ * w h)
    (hK₂ : ∀ᵐ h ∂μ, ‖K₂ h - K₀ h‖ ≤ δ * w h)
    (horth : ∫ h : H, K₂ h * ψ h * W h ∂μ = 0)
    (hint₂ : Integrable (fun h : H ↦ K₂ h * ψ h * W h) μ)
    (hint_w : Integrable (fun h : H ↦ w h * ‖ψ h‖) μ) :
    ‖∫ h : H, K₁ h * ψ h * W h ∂μ‖ ≤ 2 * δ * B * ∫ h : H, w h * ‖ψ h‖ ∂μ := by
  have hpt : ∀ᵐ h ∂μ,
      ‖K₁ h * ψ h * W h - K₂ h * ψ h * W h‖ ≤ 2 * δ * B * (w h * ‖ψ h‖) := by
    filter_upwards [hW, hK₁, hK₂] with h hWh h₁ h₂
    have hdiff := norm_sub_le_of_le h₁ h₂
    rw [sub_sub_sub_cancel_right] at hdiff
    calc ‖K₁ h * ψ h * W h - K₂ h * ψ h * W h‖
      _ = ‖(K₁ h - K₂ h) * ψ h * W h‖ := by rw [sub_mul, sub_mul]
      _ ≤ (δ * w h + δ * w h) * ‖ψ h‖ * B :=
          norm_mul_le_of_le (norm_mul_le_of_le hdiff le_rfl) hWh
      _ = 2 * δ * B * (w h * ‖ψ h‖) := by ring
  rw [← integral_const_mul]
  -- If `K₁ * ψ * W` is not integrable, the left side is `0` and `hpt` makes the right side
  -- nonnegative.
  by_cases hint₁ : Integrable (fun h : H ↦ K₁ h * ψ h * W h) μ
  · rw [← sub_zero (∫ h : H, K₁ h * ψ h * W h ∂μ), ← horth, ← integral_sub hint₁ hint₂]
    exact norm_integral_le_of_norm_le (hint_w.const_mul _) hpt
  · rw [integral_undef hint₁, norm_zero]
    exact integral_nonneg_of_ae (hpt.mono fun h hh ↦ (norm_nonneg _).trans hh)

end Perturbation

section FubiniIsolation

variable {Θ H 𝕜 : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {μ : Measure H} [SFinite μ]
  [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]

/-- **Reproducing-kernel isolation estimate.** Let `(Θ, ρ)` be a probability space, `(H, μ)` an
s-finite measure space, and `0 ≤ δ`. Suppose that

* `‖W θ h‖ ≤ B` and `‖K θ h - K₀ h‖ ≤ δ * w h` for all `θ` and `h`;
* `∫ θ, W θ h ∂ρ = m h * a` for almost every `h`, with `a ≠ 0`;
* `∫ h, K θ h * ψ h * W θ h ∂μ = 0` for almost every `θ`;
* `∫ h, (K θ₀ h * ψ h) * m h ∂μ = I • K θ₀ h₀` at one parameter `θ₀`, with `0 < I`;
* `(θ, h) ↦ K θ₀ h * ψ h * W θ h` is integrable for `ρ.prod μ`, `K θ * ψ * W θ` is `μ`-integrable
  for almost every `θ`, and `w * ‖ψ‖` is `μ`-integrable;
* `∫ h, w h * ‖ψ h‖ ∂μ ≤ C * I` and `w h₀ ≤ 1`.

Then `‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ`. -/
theorem norm_apply_le_of_ae_integral_eq_zero_of_integral_eq_smul
    {K₀ ψ m : H → 𝕜} {W K : Θ → H → 𝕜} {w : H → ℝ} {a : 𝕜} {I B C δ : ℝ}
    (hI : 0 < I) (ha : a ≠ 0) (hδ : 0 ≤ δ) (θ₀ : Θ) (h₀ : H)
    (hW_mean : ∀ᵐ h ∂μ, ∫ θ : Θ, W θ h ∂ρ = m h * a)
    (hW_le : ∀ θ : Θ, ∀ h : H, ‖W θ h‖ ≤ B)
    (hK_close : ∀ θ : Θ, ∀ h : H, ‖K θ h - K₀ h‖ ≤ δ * w h)
    (hK_orth : ∀ᵐ θ ∂ρ, ∫ h : H, K θ h * ψ h * W θ h ∂μ = 0)
    (hrepro : ∫ h : H, (K θ₀ h * ψ h) * m h ∂μ = I • K θ₀ h₀)
    (hprod : Integrable (Function.uncurry fun θ h ↦ (K θ₀ h * ψ h) * W θ h) (ρ.prod μ))
    (hint_K : ∀ᵐ θ ∂ρ, Integrable (fun h : H ↦ K θ h * ψ h * W θ h) μ)
    (hint_w : Integrable (fun h : H ↦ w h * ‖ψ h‖) μ)
    (hw_int : ∫ h : H, w h * ‖ψ h‖ ∂μ ≤ C * I)
    (hw₀ : w h₀ ≤ 1) :
    ‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW_le θ₀ h₀)
  -- Step 1: bound almost every slice integral by the perturbation estimate.
  have hslice : ∀ᵐ θ ∂ρ, ‖∫ h : H, (K θ₀ h * ψ h) * W θ h ∂μ‖ ≤ 2 * δ * B * (C * I) := by
    filter_upwards [hK_orth, hint_K] with θ horth hint
    exact (norm_integral_mul_le_of_norm_sub_le_of_integral_eq_zero (.of_forall (hW_le θ))
      (.of_forall (hK_close θ₀)) (.of_forall (hK_close θ)) horth hint hint_w).trans
      (mul_le_mul_of_nonneg_left hw_int (by positivity))
  -- Step 2: average over `θ` via Fubini and evaluate the mean using `hrepro`.
  have hmean := norm_integral_mul_le_of_mean hW_mean hprod hslice
  have heval : ∫ h : H, (K θ₀ h * ψ h) * (m h * a) ∂μ = (I • K θ₀ h₀) * a := by
    simp_rw [← hrepro, ← mul_assoc]
    by_cases hf : Integrable (fun h : H ↦ K θ₀ h * ψ h * m h) μ
    · exact integral_mul_const_of_integrable hf
    · rw [integral_undef hf, zero_mul,
        integral_undef (mt (integrable_mul_const_iff ha.isUnit _).1 hf)]
  rw [heval, norm_mul, norm_smul, Real.norm_of_nonneg hI.le] at hmean
  -- Step 3: divide by `I * ‖a‖` and apply the triangle inequality at `h₀`.
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hK₀_bound : ‖K θ₀ h₀‖ ≤ 2 * B * C / ‖a‖ * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    have hmul : I * (‖K θ₀ h₀‖ * ‖a‖) ≤ I * (2 * B * C * δ) := by linarith
    exact le_of_mul_le_mul_left hmul hI
  have hdiff : ‖K θ₀ h₀ - K₀ h₀‖ ≤ δ :=
    (hK_close θ₀ h₀).trans (mul_le_of_le_one_right hδ hw₀)
  linarith [norm_le_norm_add_norm_sub (K θ₀ h₀) (K₀ h₀)]

end FubiniIsolation

end TauCeti
