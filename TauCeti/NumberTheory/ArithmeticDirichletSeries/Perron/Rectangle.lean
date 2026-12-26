/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Truncated Perron integrals on pole-free rectangles

A bounded holomorphic multiplier allows the right edge of a truncated Perron integral to
be estimated by the other three edges. This is the pole-free case of the classical
Perron contour method.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- If the multiplier is holomorphic and bounded by `M` on a rectangle whose left abscissa
`σ` is positive, the right-edge Perron integral is bounded by the contribution
`2 T M x^σ / σ` from the left edge and `2 (c - σ) M x^c / T` from the horizontal edges.
The integral is parametrized by the ordinate without the contour factor `I`. -/
theorem norm_integral_mul_perronIntegrand_le_of_differentiableOn
    {G : ℂ → ℂ} {x σ c T M : ℝ} (hx : 1 ≤ x) (hσ : 0 < σ) (hσc : σ ≤ c) (hT : 0 < T)
    (hG : DifferentiableOn ℂ G (Icc σ c ×ℂ Icc (-T) T))
    (hM : ∀ s ∈ Icc σ c ×ℂ Icc (-T) T, ‖G s‖ ≤ M) :
    ‖∫ t in -T..T, G (c + t * I) * perronIntegrand x c t‖ ≤
      M * (2 * T * x ^ σ / σ + 2 * (c - σ) * x ^ c / T) := by
  let F (s : ℂ) := G s * ((x : ℂ) ^ s / s)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hd : DifferentiableOn ℂ F (Icc σ c ×ℂ Icc (-T) T) := by
    have hp := differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx₀.ne'))
    refine hG.mul (hp.differentiableOn.div differentiableOn_id fun s hs ↦ ?_)
    exact fun hz ↦ hσ.not_ge ((mem_reProdIm.mp hs).1.1.trans_eq (by simp [hz]))
  have hbound {u v : ℝ} (hu : u ∈ Icc σ c) (hv : v ∈ Icc (-T) T) :
      ‖F (u + v * I)‖ ≤ M * ‖perronIntegrand x u v‖ := by
    simp only [F, ← perronIntegrand_def, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ (mem_reProdIm.mpr (by simpa using And.intro hu hv)))
      (norm_nonneg _)
  have hM₀ := (norm_nonneg _).trans (hM _ ((mem_reProdIm (z := ⟨σ, -T⟩)).mpr
    ⟨⟨le_rfl, hσc⟩, ⟨le_rfl, by linarith⟩⟩))
  have hleft : ‖∫ t in -T..T, F (σ + t * I)‖ ≤ M * (x ^ σ / σ) * (2 * T) := by
    convert intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ F (σ + t * I)) (a := -T) (b := T) (C := M * (x ^ σ / σ)) ?_ using 1
    · rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
      ring
    intro t ht
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
    refine (hbound ⟨le_rfl, hσc⟩ ⟨ht.1.le, ht.2⟩).trans (mul_le_mul_of_nonneg_left ?_ hM₀)
    rw [norm_perronIntegrand hx₀]
    exact div_le_div_of_nonneg_left (by positivity) hσ
      (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t]))
  have hhorizontal {t : ℝ} (ht : t ∈ Icc (-T) T) (ht' : T ≤ |t|) :
      ‖∫ u in σ..c, F (u + t * I)‖ ≤ M * (x ^ c / T) * (c - σ) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hσc)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le hσc] at hu
    exact (hbound ⟨hu.1.le, hu.2⟩ ht).trans (mul_le_mul_of_nonneg_left
      ((norm_perronIntegrand_le_of_le_abs hx₀.le hT ht').trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hu.2) hT.le)) hM₀)
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn F ⟨σ, -T⟩ ⟨c, T⟩
    (by simpa [uIcc_of_le hσc, uIcc_of_le (by linarith : -T ≤ T)] using hd)
  have hbot := hhorizontal (t := -T) ⟨le_rfl, by linarith⟩ (by simp [abs_of_pos hT])
  have htop := hhorizontal (t := T) ⟨by linarith, le_rfl⟩ (by simp [abs_of_pos hT])
  have heq : I * (∫ t in -T..T, F (c + t * I)) =
      (I * (∫ t in -T..T, F (σ + t * I)) + (∫ u in σ..c, F (u + T * I))) -
        ∫ u in σ..c, F (u + (-T) * I) := by
    simp only [smul_eq_mul, ofReal_neg] at hrect
    linear_combination hrect
  have hF (t : ℝ) : G (c + t * I) * perronIntegrand x c t = F (c + t * I) :=
    congrArg (G (c + t * I) * ·) (perronIntegrand_def x c t)
  have hnorm (z : ℂ) : ‖I * z‖ = ‖z‖ := by rw [norm_mul, norm_I, one_mul]
  simp_rw [hF]
  rw [← hnorm, heq]
  refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simp only [ofReal_neg, hnorm] at hbot ⊢
  convert add_le_add (add_le_add hleft htop) hbot using 1
  ring

end TauCeti
