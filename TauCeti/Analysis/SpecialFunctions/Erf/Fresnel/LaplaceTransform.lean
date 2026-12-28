/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations
import TauCeti.Analysis.SpecialFunctions.Erf.LaplaceTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Laplace transforms of the Fresnel integrals

For `Re a > 0` this file evaluates the Laplace transforms of DLMF §7.14(ii), for the Fresnel
integrals of argument `t` and of argument `√(2t/π)`:

* the transforms of `C(t)` and `S(t)` at `a` are `f(a/π)/a` and `g(a/π)/a`, where `f` and `g` are
  the auxiliary functions `TauCeti.fresnelAuxF` and `TauCeti.fresnelAuxG`;
* the transforms of `C(√(2t/π))` and `S(√(2t/π))` at `a` are
  `√(√(a² + 1) ± a) / (2a √(a² + 1))`, with principal square roots.

Since `C ± iS` is `(1 ± i)/2` times `erf` on one of the rays `ph z = ∓π/4`, they follow from the
transforms of `erf (bt)` and `erf √(bt)`, whose ranges include these boundary rays. As there, the
statements use `TauCeti.HasLaplace` and so include absolute convergence.

## Main results

* `TauCeti.hasLaplace_fresnelC`, `TauCeti.hasLaplace_fresnelS`: DLMF 7.14.5 and 7.14.6.
* `TauCeti.hasLaplace_fresnelC_sqrt`, `TauCeti.hasLaplace_fresnelS_sqrt`: DLMF 7.14.7 and 7.14.8.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.14(ii)](https://dlmf.nist.gov/7.14.ii),
  7.14.5–7.14.8.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

variable {a : ℂ}

/-- The transforms of `C` and `S` from those of `C + iS` and `C − iS`. -/
private theorem hasLaplace_re_im_of_add_sub {C S : ℝ → ℂ} {p q : ℂ}
    (hp : HasLaplace (fun t ↦ C t + I * S t) a p) (hq : HasLaplace (fun t ↦ C t - I * S t) a q) :
    HasLaplace C a ((p + q) / 2) ∧ HasLaplace S a ((p - q) / (2 * I)) := by
  constructor
  · convert (hp.fun_add hq).fun_const_smul (2 : ℂ)⁻¹ using 1
    · ext t
      simp only [smul_eq_mul]
      ring
    · rw [smul_eq_mul, div_eq_inv_mul]
  · convert (hp.fun_sub hq).fun_const_smul (2 * I)⁻¹ using 1
    · ext t
      simp only [smul_eq_mul]
      field_simp
      ring
    · rw [smul_eq_mul, div_eq_inv_mul]

/-! ### Linear argument -/

/-- The transforms of `C(t) ± iS(t)`, from that of `erf (bt)` at `b = √π (1 ∓ i)/2`. -/
private theorem hasLaplace_fresnelC_add_sub_I_mul_fresnelS (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelC t + I * fresnelS t) a
        ((fresnelAuxF (a / π) + I * fresnelAuxG (a / π)) / a) ∧
      HasLaplace (fun t : ℝ ↦ fresnelC t - I * fresnelS t) a
        ((fresnelAuxF (a / π) - I * fresnelAuxG (a / π)) / a) := by
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  have hπ0 : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hπ2 : (√π : ℂ) ^ 2 = π := Complex.sq_ofReal_sqrt Real.pi_pos.le
  have hm : (1 - I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg re h
  have hp := Complex.one_add_I_ne_zero
  have hpm : (1 + I) * (1 - I) = 2 := by linear_combination -I_sq
  -- the two parameters
  have harg {b b' : ℂ} (hb : b ≠ 0) (hbb : 2 * b * b' = π) : a / (2 * b) = b' * (a / π) := by
    rw [← hbb]
    have : b' ≠ 0 := by
      rintro rfl
      simp [eq_comm, Real.pi_ne_zero] at hbb
    field_simp
  have key {b b' : ℂ} (hb : b ≠ 0) (hbs : |b.im| ≤ b.re) (hbb : 2 * b * b' = π) :
      HasLaplace (fun t : ℝ ↦ Complex.erf (b * t)) a
        (cexp ((b' * (a / π)) ^ 2) * Complex.erfc (b' * (a / π)) / a) := by
    have h := hasLaplace_erf_mul hbs hb ha
    rwa [show a ^ 2 / (4 * b ^ 2) = (a / (2 * b)) ^ 2 by rw [div_pow, mul_pow]; norm_num,
      harg hb hbb] at h
  constructor
  · have h := (key (b := (√π : ℂ) * (1 - I) / 2) (b' := (√π : ℂ) * (1 + I) / 2)
      (by simp [hπ0, hm]) (by simp [abs_div, abs_of_pos hπ])
      (by linear_combination (√π : ℂ) ^ 2 / 2 * hpm + hπ2)).fun_const_smul ((1 + I) / 2)
    simp only [smul_eq_mul, ← fresnelC_add_I_mul_fresnelS] at h
    convert h using 1
    have hg := fresnelAuxG_sub_I_mul_fresnelAuxF (a / π)
    generalize cexp (((√π : ℂ) * (1 + I) / 2 * (a / π)) ^ 2) = E at *
    generalize Complex.erfc ((√π : ℂ) * (1 + I) / 2 * (a / π)) = W at *
    rw [← mul_div_assoc]
    congr 1
    linear_combination I * hg + (fresnelAuxF (a / π) - E * W / 2) * I_sq
  · have h := (key (b := (√π : ℂ) * (1 + I) / 2) (b' := (√π : ℂ) * (1 - I) / 2)
      (by simp [hπ0, hp]) (by simp [abs_div, abs_of_pos hπ])
      (by linear_combination (√π : ℂ) ^ 2 / 2 * hpm + hπ2)).fun_const_smul ((1 - I) / 2)
    simp only [smul_eq_mul, ← fresnelC_sub_I_mul_fresnelS] at h
    convert h using 1
    have hg := fresnelAuxG_add_I_mul_fresnelAuxF (a / π)
    generalize cexp (((√π : ℂ) * (1 - I) / 2 * (a / π)) ^ 2) = E at *
    generalize Complex.erfc ((√π : ℂ) * (1 - I) / 2 * (a / π)) = W at *
    rw [← mul_div_assoc]
    congr 1
    linear_combination -I * hg + (fresnelAuxF (a / π) - E * W / 2) * I_sq

/-- **DLMF 7.14.5**: for `Re a > 0`, `∫₀^∞ e^{−at} C(t) dt = f(a/π) / a`. -/
theorem hasLaplace_fresnelC (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelC t) a (fresnelAuxF (a / π) / a) := by
  obtain ⟨hp, hq⟩ := hasLaplace_fresnelC_add_sub_I_mul_fresnelS ha
  convert (hasLaplace_re_im_of_add_sub hp hq).1 using 1
  ring

/-- **DLMF 7.14.6**: for `Re a > 0`, `∫₀^∞ e^{−at} S(t) dt = g(a/π) / a`. -/
theorem hasLaplace_fresnelS (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelS t) a (fresnelAuxG (a / π) / a) := by
  obtain ⟨hp, hq⟩ := hasLaplace_fresnelC_add_sub_I_mul_fresnelS ha
  convert (hasLaplace_re_im_of_add_sub hp hq).2 using 1
  field_simp
  ring

/-! ### Square-root argument -/

private theorem sqrt_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : sqrt w ≠ 0 :=
  sqrt_eq_zero_iff.not.2 fun h ↦ by simp [h] at hw

/-- The transforms of `C(√(2t/π)) ± iS(√(2t/π))` are `1/(√2 a √(a ∓ i))`, from that of `erf √(bt)`
at `b = ∓i`. -/
private theorem hasLaplace_fresnelC_add_sub_I_mul_fresnelS_sqrt (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelC √(2 * t / π) + I * fresnelS √(2 * t / π)) a
        (1 / (√2 * a * sqrt (a - I))) ∧
      HasLaplace (fun t : ℝ ↦ fresnelC √(2 * t / π) - I * fresnelS √(2 * t / π)) a
        (1 / (√2 * a * sqrt (a + I))) := by
  have h2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero two_pos
  have h22 : (√2 : ℂ) ^ 2 = 2 := Complex.sq_ofReal_sqrt_two
  have hπ0 : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hp0 := sqrt_ne_zero_of_re_pos (w := a + I) (by simpa using ha)
  have hq0 := sqrt_ne_zero_of_re_pos (w := a - I) (by simpa using ha)
  have hI : sqrt I = (√2 : ℂ)⁻¹ * (1 + I) := by rw [sqrt_I, Real.sqrt_inv, ofReal_inv]
  have hnI : sqrt (-I) = (√2 : ℂ)⁻¹ * (1 - I) := by rw [sqrt_neg_I, Real.sqrt_inv, ofReal_inv]
  -- `(√π/2) c √(2t/π) = √(bt)` when `√b = c/√2`
  have harg {b c : ℂ} (hb : sqrt b = (√2 : ℂ)⁻¹ * c) {t : ℝ} (ht : 0 < t) :
      (√π : ℂ) * c / 2 * (√(2 * t / π) : ℝ) = sqrt (b * t) := by
    rw [mul_comm b, sqrt_ofReal_mul ht.le, sqrt_ofReal_of_nonneg ht.le, hb,
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    push_cast
    field_simp
    rw [h22]
  constructor
  · have h := (hasLaplace_erf_sqrt (b := -I) ha (by simpa using ha)).fun_const_smul ((1 + I) / 2)
    convert (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h using 1
    · rw [smul_eq_mul, hnI, ← sub_eq_add_neg]
      field_simp
      linear_combination I_sq
    · simp only [smul_eq_mul]
      rw [← harg hnI ht, ← fresnelC_add_I_mul_fresnelS]
  · have h := (hasLaplace_erf_sqrt (b := I) ha (by simpa using ha)).fun_const_smul ((1 - I) / 2)
    convert (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h using 1
    · rw [smul_eq_mul, hI]
      field_simp
      linear_combination I_sq
    · simp only [smul_eq_mul]
      rw [← harg hI ht, ← fresnelC_sub_I_mul_fresnelS]

/-- With `p = √(a + i)` and `q = √(a − i)`, `Re a > 0`, one has `pq = √(a² + 1)`,
`(p + q)/√2 = √(√(a² + 1) + a)` and `(p − q)/(i√2) = √(√(a² + 1) − a)`. -/
private theorem sqrt_add_I_sqrt_sub_I (ha : 0 < a.re) :
    sqrt (a + I) * sqrt (a - I) = sqrt (a ^ 2 + 1) ∧
      (sqrt (a + I) + sqrt (a - I)) / √2 = sqrt (sqrt (a ^ 2 + 1) + a) ∧
      (sqrt (a + I) - sqrt (a - I)) / (I * √2) = sqrt (sqrt (a ^ 2 + 1) - a) := by
  have h2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero two_pos
  have h22 : (√2 : ℂ) ^ 2 = 2 := Complex.sq_ofReal_sqrt_two
  have hp : 0 < (sqrt (a + I)).re := (sqrt_re_pos_iff _).2 (Or.inl (by simpa using ha))
  have hq : 0 < (sqrt (a - I)).re := (sqrt_re_pos_iff _).2 (Or.inl (by simpa using ha))
  have hp2 := sq_sqrt (a + I)
  have hq2 := sq_sqrt (a - I)
  have hpq : sqrt (a + I) * sqrt (a - I) = sqrt (a ^ 2 + 1) := by
    rw [sqrt, sqrt, sqrt, ← mul_cpow_of_re_pos (by simpa using ha) (by simpa using ha)]
    congr 1
    linear_combination -I_sq
  set p := sqrt (a + I)
  set q := sqrt (a - I)
  have hsum : 0 < (p + q).re := by
    rw [add_re]
    positivity
  have hsum0 : p + q ≠ 0 := fun h ↦ by simp [h] at hsum
  refine ⟨hpq, ?_, ?_⟩
  · rw [← hpq, ← sqrt_sq_of_re_pos (z := (p + q) / √2)]
    · congr 1
      rw [div_pow, h22]
      linear_combination hp2 / 2 + hq2 / 2
    · rw [div_ofReal_re]
      positivity
  · -- `p − q = 2i/(p + q)` has positive imaginary part
    have hdiff : (p - q) / (I * √2) = √2 / (p + q) := by
      field_simp
      linear_combination hp2 - hq2 - I * h22
    rw [← hpq, ← sqrt_sq_of_re_pos (z := (p - q) / (I * √2))]
    · congr 1
      rw [div_pow, mul_pow, h22, I_sq]
      linear_combination -hp2 / 2 - hq2 / 2
    · rw [hdiff, div_re, ofReal_im, zero_mul, zero_div, add_zero, ofReal_re]
      have := normSq_pos.2 hsum0
      positivity

/-- **DLMF 7.14.7**: for `Re a > 0`, with principal square roots,
`∫₀^∞ e^{−at} C(√(2t/π)) dt = √(√(a² + 1) + a) / (2a √(a² + 1))`. -/
theorem hasLaplace_fresnelC_sqrt (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelC √(2 * t / π)) a
      (sqrt (sqrt (a ^ 2 + 1) + a) / (2 * a * sqrt (a ^ 2 + 1))) := by
  obtain ⟨hp, hq⟩ := hasLaplace_fresnelC_add_sub_I_mul_fresnelS_sqrt ha
  obtain ⟨h1, h2, -⟩ := sqrt_add_I_sqrt_sub_I ha
  have hp0 := sqrt_ne_zero_of_re_pos (w := a + I) (by simpa using ha)
  have hq0 := sqrt_ne_zero_of_re_pos (w := a - I) (by simpa using ha)
  convert (hasLaplace_re_im_of_add_sub hp hq).1 using 1
  rw [← h2, ← h1]
  field_simp

/-- **DLMF 7.14.8**: for `Re a > 0`, with principal square roots,
`∫₀^∞ e^{−at} S(√(2t/π)) dt = √(√(a² + 1) − a) / (2a √(a² + 1))`. -/
theorem hasLaplace_fresnelS_sqrt (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelS √(2 * t / π)) a
      (sqrt (sqrt (a ^ 2 + 1) - a) / (2 * a * sqrt (a ^ 2 + 1))) := by
  obtain ⟨hp, hq⟩ := hasLaplace_fresnelC_add_sub_I_mul_fresnelS_sqrt ha
  obtain ⟨h1, -, h2⟩ := sqrt_add_I_sqrt_sub_I ha
  have hp0 := sqrt_ne_zero_of_re_pos (w := a + I) (by simpa using ha)
  have hq0 := sqrt_ne_zero_of_re_pos (w := a - I) (by simpa using ha)
  convert (hasLaplace_re_im_of_add_sub hp hq).2 using 1
  rw [← h2, ← h1]
  field_simp

end TauCeti
