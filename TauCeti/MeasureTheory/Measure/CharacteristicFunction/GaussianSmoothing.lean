/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian smoothing of a finite measure through its characteristic function

On a finite-dimensional real inner product space `V`, the Gaussian `ξ ↦ exp (-π ‖ξ‖²)` is its own
Fourier transform for the character `ξ ↦ exp (2 π i ⟪w, ξ⟫)`. Integrating this identity against
a finite measure `ρ` expresses the Gaussian smoothing `∫ exp (-π ‖w - z‖²) dρ(w)` of `ρ` at `z`
as the Gaussian average of the characteristic function of `ρ` at `2 π ξ`, twisted by the phase
`exp (-2 π i ⟪z, ξ⟫)`. Bounding the phase by one gives the same bound at every centre `z`, and
since `exp (-π ‖w - z‖²) ≥ exp (-π r²)` on the closed ball of radius `r` about `z`, the mass of
every such ball is at most `exp (π r²) ∫ ‖charFun ρ (2 π ξ)‖ exp (-π ‖ξ‖²) dξ`.

This is a Gaussian analogue of Esseen's concentration inequality
(`MeasureTheory.measureReal_closedBall_le_integral_norm_charFun`, on `ℝ`): it holds in every
dimension and needs no smoothing kernel of compact Fourier support. For a sum of independent
random variables the characteristic function is a product, so this bounds the small-ball
probabilities of the sum by a Gaussian average of the product of the characteristic functions of
the summands.

## Main results

* `MeasureTheory.ofReal_integral_exp_neg_pi_sq_norm_sub`: the Gaussian smoothing of `ρ` at `z`
  as a Gaussian average of the twisted characteristic function.
* `MeasureTheory.integral_exp_neg_pi_sq_norm_sub_le`: the Gaussian smoothing of `ρ` at any centre
  is at most `∫ ‖charFun ρ (2 π ξ)‖ exp (-π ‖ξ‖²) dξ`.
* `MeasureTheory.measureReal_closedBall_le_exp_mul_integral_norm_charFun`: the mass of a closed
  ball of radius `r` is at most `exp (π r²)` times that integral.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, identity (9) and the proofs of Lemmas 4.2 and 4.3, https://arxiv.org/abs/0708.2895.
-/

public section

open Complex Metric Real Set
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Gaussian `ξ ↦ exp (-b ‖ξ‖²)`, `b > 0`, is integrable on a finite-dimensional real inner
product space. -/
theorem integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable fun ξ : V ↦ rexp (-b * ‖ξ‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := b)
    (by simpa using hb) 0 0).norm
  simpa [Complex.norm_exp, ← ofReal_pow, ofReal_re] using h

/-- The Gaussian `ξ ↦ exp (-π ‖ξ‖²)` is its own Fourier transform:
`∫ exp (2 π i ⟪w, ξ⟫) exp (-π ‖ξ‖²) dξ = exp (-π ‖w‖²)`. This is Mathlib's
`GaussianFourier.integral_cexp_neg_mul_sq_norm_add` at `b = π` and `c = 2 π i`, in the form used
below. -/
private theorem integral_cexp_inner_mul_exp_neg_pi_mul_sq_norm (w : V) :
    ∫ ξ : V, cexp ((2 * π * ⟪w, ξ⟫ : ℝ) * I) * rexp (-π * ‖ξ‖ ^ 2) = rexp (-π * ‖w‖ ^ 2) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V) (b := π)
    (by simpa using pi_pos) (2 * π * I) w
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  rw [div_self hπ, one_cpow, one_mul] at h
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [ofReal_exp]
    congr 1
    field_simp
    push_cast
    ring_nf
    rw [I_sq]
    ring

/-- **Gaussian smoothing through the characteristic function.** For a finite measure `ρ` on a
finite-dimensional real inner product space and a point `z`, the Gaussian smoothing
`∫ exp (-π ‖w - z‖²) dρ(w)` equals the average of `exp (-2 π i ⟪z, ξ⟫) charFun ρ (2 π ξ)` against
the Gaussian weight `exp (-π ‖ξ‖²) dξ`. -/
theorem ofReal_integral_exp_neg_pi_sq_norm_sub (ρ : Measure V) [IsFiniteMeasure ρ] (z : V) :
    ((∫ w, rexp (-π * ‖w - z‖ ^ 2) ∂ρ : ℝ) : ℂ) =
      ∫ ξ, cexp ((-(2 * π * ⟪z, ξ⟫) : ℝ) * I) * charFun ρ ((2 * π) • ξ) *
        rexp (-π * ‖ξ‖ ^ 2) := by
  have hF : Integrable (Function.uncurry fun (w ξ : V) ↦
      cexp ((2 * π * ⟪w - z, ξ⟫ : ℝ) * I) * rexp (-π * ‖ξ‖ ^ 2)) (ρ.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod (integrable_exp_neg_mul_sq_norm pi_pos)).mono'
      (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg (exp_pos _).le, one_mul]
  calc ((∫ w, rexp (-π * ‖w - z‖ ^ 2) ∂ρ : ℝ) : ℂ)
      = ∫ w, (∫ ξ, cexp ((2 * π * ⟪w - z, ξ⟫ : ℝ) * I) * rexp (-π * ‖ξ‖ ^ 2)) ∂ρ := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only
        rw [integral_cexp_inner_mul_exp_neg_pi_mul_sq_norm]
    _ = ∫ ξ, ∫ w, cexp ((2 * π * ⟪w - z, ξ⟫ : ℝ) * I) * rexp (-π * ‖ξ‖ ^ 2) ∂ρ :=
        integral_integral_swap hF
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        have hw (w : V) : cexp ((2 * π * ⟪w - z, ξ⟫ : ℝ) * I) * rexp (-π * ‖ξ‖ ^ 2) =
            cexp ((-(2 * π * ⟪z, ξ⟫) : ℝ) * I) * cexp (⟪w, (2 * π) • ξ⟫ * I) *
              rexp (-π * ‖ξ‖ ^ 2) := by
          rw [← Complex.exp_add, inner_sub_left, real_inner_smul_right]
          push_cast
          ring_nf
        simp_rw [hw, integral_mul_const, integral_const_mul, charFun_apply]

/-- For a finite measure `ρ` on a finite-dimensional real inner product space, the Gaussian
smoothing `∫ exp (-π ‖w - z‖²) dρ(w)` at any centre `z` is at most the Gaussian average
`∫ ‖charFun ρ (2 π ξ)‖ exp (-π ‖ξ‖²) dξ` of the modulus of the characteristic function. -/
theorem integral_exp_neg_pi_sq_norm_sub_le (ρ : Measure V) [IsFiniteMeasure ρ] (z : V) :
    ∫ w, rexp (-π * ‖w - z‖ ^ 2) ∂ρ ≤
      ∫ ξ, ‖charFun ρ ((2 * π) • ξ)‖ * rexp (-π * ‖ξ‖ ^ 2) := by
  have h := congrArg norm (ofReal_integral_exp_neg_pi_sq_norm_sub ρ z)
  rw [norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ (exp_pos _).le)] at h
  rw [h]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  dsimp only
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
    Real.norm_of_nonneg (exp_pos _).le]

/-- **Gaussian concentration inequality.** For a finite measure `ρ` on a finite-dimensional real
inner product space, every closed ball of radius `r` has mass at most
`exp (π r²) ∫ ‖charFun ρ (2 π ξ)‖ exp (-π ‖ξ‖²) dξ`. -/
theorem measureReal_closedBall_le_exp_mul_integral_norm_charFun (ρ : Measure V)
    [IsFiniteMeasure ρ] (z : V) (r : ℝ) :
    ρ.real (closedBall z r) ≤
      rexp (π * r ^ 2) * ∫ ξ, ‖charFun ρ ((2 * π) • ξ)‖ * rexp (-π * ‖ξ‖ ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_exp_neg_pi_sq_norm_sub_le ρ z)
    (exp_pos _).le)
  rw [← integral_const_mul, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    ((integrable_const (rexp (π * r ^ 2))).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_))
    (ae_of_all _ fun w ↦ ?_)
  · rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add]
    exact exp_le_exp.2 (by nlinarith [sq_nonneg ‖w - z‖, pi_pos])
  · by_cases hw : w ∈ closedBall z r
    · have hwz : ‖w - z‖ ≤ r := mem_closedBall_iff_norm.1 hw
      rw [indicator_of_mem hw, Pi.one_apply]
      dsimp only
      rw [← Real.exp_add]
      have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwz 2) pi_pos.le
      exact one_le_exp (by linarith)
    · rw [indicator_of_notMem hw]
      positivity

end MeasureTheory
