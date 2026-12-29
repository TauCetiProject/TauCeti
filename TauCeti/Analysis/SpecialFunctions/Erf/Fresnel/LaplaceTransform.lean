/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations
import TauCeti.Analysis.SpecialFunctions.Erf.LaplaceTransform
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Laplace transforms of the Fresnel integrals

For `Re a > 0` this file evaluates the Laplace transforms of DLMF §7.14(ii), for the Fresnel
integrals of argument `t` and of argument `√(2t/π)`, and those of `cos t²` and `sin t²`:

* the transforms of `C(t)` and `S(t)` at `a` are `f(a/π)/a` and `g(a/π)/a`, where `f` and `g` are
  the auxiliary functions `TauCeti.fresnelAuxF` and `TauCeti.fresnelAuxG`;
* the transforms of `C(√(2t/π))` and `S(√(2t/π))` at `a` are
  `√(√(a² + 1) ± a) / (2a √(a² + 1))`, with principal square roots;
* the transforms of `cos t²` and `sin t²` at `a` are `√(π/2) f(a/√(2π))` and `√(π/2) g(a/√(2π))`.

Since `C ± iS` is `(1 ± i)/2` times `erf` on one of the rays `ph z = ∓π/4`, they follow from the
transforms of `erf (bt)` and `erf √(bt)`, whose ranges include these boundary rays. The transforms
of `cos t²` and `sin t²` follow from those of `C` and `S`, whose derivatives are `cos (πt²/2)` and
`sin (πt²/2)`. As for `erf`, the statements use `TauCeti.HasLaplace` and so include absolute
convergence.

## Main results

* `TauCeti.hasLaplace_fresnelC`, `TauCeti.hasLaplace_fresnelS`: DLMF 7.14.5 and 7.14.6.
* `TauCeti.hasLaplace_fresnelC_sqrt`, `TauCeti.hasLaplace_fresnelS_sqrt`: DLMF 7.14.7 and 7.14.8.
* `TauCeti.hasLaplace_cos_sq`, `TauCeti.hasLaplace_sin_sq`: DLMF 7.7.15 and 7.7.16.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.14(ii)](https://dlmf.nist.gov/7.14.ii),
  7.14.5–7.14.8, and [§7.7(ii)](https://dlmf.nist.gov/7.7.ii), 7.7.15–7.7.16.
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

/-- For `cc' = 2` and `|ph c| ≤ π/4`, the transform of `(c'/2) erf (√π c t/2)`, with the argument of
`erfc` written in terms of `c'` and `a/π`. -/
private theorem hasLaplace_mul_erf_sqrt_pi_mul (ha : 0 < a.re) {c c' p : ℂ} (hc : |c.im| ≤ c.re)
    (hcc : c * c' = 2)
    (hp : c' / 2 * (cexp ((√π * c' / 2 * (a / π)) ^ 2) *
      Complex.erfc (√π * c' / 2 * (a / π))) = p) :
    HasLaplace (fun t : ℝ ↦ c' / 2 * Complex.erf (√π * c / 2 * t)) a (p / a) := by
  have hπ0 : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hπ2 : (√π : ℂ) ^ 2 = π := Complex.sq_ofReal_sqrt Real.pi_pos.le
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (hcc ▸ two_ne_zero)
  have hb : (√π : ℂ) * c / 2 = (√π / 2 : ℝ) * c := by
    push_cast
    ring
  have h := (hasLaplace_erf_mul (b := √π * c / 2) (by
    rw [hb, im_ofReal_mul, re_ofReal_mul, abs_mul, abs_of_nonneg (by positivity)]
    gcongr) (by simp [hπ0, hc0]) ha).fun_const_smul (c' / 2)
  have harg : a / (2 * (√π * c / 2)) = √π * c' / 2 * (a / π) := by
    rw [← hπ2]
    field_simp
    linear_combination -a * hcc
  rw [show a ^ 2 / (4 * (√π * c / 2) ^ 2) = (a / (2 * (√π * c / 2))) ^ 2 by ring, harg] at h
  simpa only [smul_eq_mul, ← hp, mul_div_assoc] using h

/-- The transforms of `C(t) ± iS(t)`, from that of `erf (bt)` at `b = √π (1 ∓ i)/2`. -/
private theorem hasLaplace_fresnelC_add_sub_I_mul_fresnelS (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelC t + I * fresnelS t) a
        ((fresnelAuxF (a / π) + I * fresnelAuxG (a / π)) / a) ∧
      HasLaplace (fun t : ℝ ↦ fresnelC t - I * fresnelS t) a
        ((fresnelAuxF (a / π) - I * fresnelAuxG (a / π)) / a) := by
  have hpm : (1 + I) * (1 - I) = 2 := by linear_combination -I_sq
  constructor
  · simp only [fresnelC_add_I_mul_fresnelS]
    refine hasLaplace_mul_erf_sqrt_pi_mul ha (by simp) (by rw [mul_comm, hpm]) ?_
    linear_combination -I * fresnelAuxG_sub_I_mul_fresnelAuxF (a / π) -
      (fresnelAuxF (a / π) - cexp ((√π * (1 + I) / 2 * (a / π)) ^ 2) *
        Complex.erfc (√π * (1 + I) / 2 * (a / π)) / 2) * I_sq
  · simp only [fresnelC_sub_I_mul_fresnelS]
    refine hasLaplace_mul_erf_sqrt_pi_mul ha (by simp) hpm ?_
    linear_combination I * fresnelAuxG_add_I_mul_fresnelAuxF (a / π) -
      (fresnelAuxF (a / π) - cexp ((√π * (1 - I) / 2 * (a / π)) ^ 2) *
        Complex.erfc (√π * (1 - I) / 2 * (a / π)) / 2) * I_sq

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

/-- For `cc' = 2` and `√b = c/√2`, the transform of `(c'/2) erf ((√π c/2) √(2t/π))`, whose argument
is `√(bt)`. -/
private theorem hasLaplace_mul_erf_sqrt_pi_mul_sqrt (ha : 0 < a.re) {b c c' : ℂ}
    (hb : sqrt b = (√2 : ℂ)⁻¹ * c) (hcc : c * c' = 2) (hab : 0 < (a + b).re) :
    HasLaplace (fun t : ℝ ↦ c' / 2 * Complex.erf (√π * c / 2 * √(2 * t / π))) a
      (1 / (√2 * a * sqrt (a + b))) := by
  have h2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero two_pos
  have hπ0 : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have ha0 : a ≠ 0 := ne_zero_of_re_pos ha
  have hab0 := sqrt_ne_zero_of_re_pos hab
  have h := (hasLaplace_erf_sqrt (b := b) ha hab).fun_const_smul (c' / 2)
  convert (hasLaplace_congr_Ioi fun t (ht : 0 < t) ↦ ?_).1 h using 1
  · rw [smul_eq_mul, hb]
    field_simp
    linear_combination -hcc
  · rw [smul_eq_mul, sqrt_mul_ofReal b ht.le, hb, Real.sqrt_div (by positivity),
      Real.sqrt_mul zero_le_two]
    congr 2
    push_cast
    field_simp
    rw [Complex.sq_ofReal_sqrt_two, mul_comm]

/-- The transforms of `C(√(2t/π)) ± iS(√(2t/π))` are `1/(√2 a √(a ∓ i))`, from that of `erf √(bt)`
at `b = ∓i`. -/
private theorem hasLaplace_fresnelC_add_sub_I_mul_fresnelS_sqrt (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ fresnelC √(2 * t / π) + I * fresnelS √(2 * t / π)) a
        (1 / (√2 * a * sqrt (a - I))) ∧
      HasLaplace (fun t : ℝ ↦ fresnelC √(2 * t / π) - I * fresnelS √(2 * t / π)) a
        (1 / (√2 * a * sqrt (a + I))) := by
  have hpm : (1 + I) * (1 - I) = 2 := by linear_combination -I_sq
  constructor
  · simp only [fresnelC_add_I_mul_fresnelS, sub_eq_add_neg a]
    exact hasLaplace_mul_erf_sqrt_pi_mul_sqrt ha (by rw [sqrt_neg_I, Real.sqrt_inv, ofReal_inv])
      (by rw [mul_comm, hpm]) (by simpa using ha)
  · simp only [fresnelC_sub_I_mul_fresnelS]
    exact hasLaplace_mul_erf_sqrt_pi_mul_sqrt ha (by rw [sqrt_I, Real.sqrt_inv, ofReal_inv])
      hpm (by simpa using ha)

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
    rw [← sqrt_mul_of_re_pos (by simpa using ha) (by simpa using ha)]
    congr 1
    linear_combination -I_sq
  set p := sqrt (a + I)
  set q := sqrt (a - I)
  have hsum : 0 < (p + q).re := by
    rw [add_re]
    positivity
  have hsum0 : p + q ≠ 0 := ne_zero_of_re_pos hsum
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
  have hp0 := sqrt_ne_zero_of_re_pos (z := a + I) (by simpa using ha)
  have hq0 := sqrt_ne_zero_of_re_pos (z := a - I) (by simpa using ha)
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
  have hp0 := sqrt_ne_zero_of_re_pos (z := a + I) (by simpa using ha)
  have hq0 := sqrt_ne_zero_of_re_pos (z := a - I) (by simpa using ha)
  convert (hasLaplace_re_im_of_add_sub hp hq).2 using 1
  rw [← h2, ← h1]
  field_simp

/-! ### Quadratic phases -/

/-- If `G` is a primitive of `t ↦ g (πt²/2)` on the real line with `G 0 = 0`, `|g| ≤ 1` on the real
line, and the transform of `G` at `s` is `F(s/π)/s`, then the transform of `g (t²)` at `a` is
`√(π/2) F(a/√(2π))`. -/
private theorem hasLaplace_comp_sq (ha : 0 < a.re) {G g F : ℂ → ℂ} (hg : Continuous g)
    (hg1 : ∀ t : ℝ, ‖g t‖ ≤ 1) (hG0 : G 0 = 0)
    (hG : ∀ z, HasDerivAt G (g (π * z ^ 2 / 2)) z)
    (hL : ∀ s : ℂ, 0 < s.re → HasLaplace (fun t : ℝ ↦ G t) s (F (s / π) / s)) :
    HasLaplace (fun t : ℝ ↦ g (t ^ 2)) a (√(π / 2) * F (a / √(2 * π))) := by
  have hc : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < (a / √(2 / π)).re := by
    rw [div_ofReal_re]
    positivity
  have hcont : Continuous fun t : ℝ ↦ cexp (-(a / √(2 / π)) * t) • g (π * t ^ 2 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ cexp (-(a / √(2 / π)) * t)).smul
      (hg.comp (by fun_prop))
  have h := hasLaplace_deriv (hG 0).comp_ofReal.continuousAt.continuousWithinAt
    (fun t _ ↦ (hG t).comp_ofReal) (hL _ hs)
    (integrableOn_Ioi_of_norm_le_mul_exp_neg_mul (C := 1) hs hcont.aestronglyMeasurable
      fun t _ ↦ by
        rw [norm_smul, neg_mul, Complex.norm_exp_neg_mul_ofReal, mul_comm]
        gcongr
        simpa using hg1 (π * t ^ (2 : ℕ) / 2))
  have hs0 : a / √(2 / π) ≠ 0 := ne_zero_of_re_pos hs
  have harg : a / √(2 / π) / π = a / √(2 * π) := by
    rw [div_div, ← ofReal_mul]
    congr 2
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two, div_mul_eq_mul_div, mul_div_assoc,
      Real.div_sqrt]
  rw [ofReal_zero, hG0, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hs0, harg] at h
  convert h.comp_mul_left hc using 1
  · ext t
    congr 1
    have h2 : (√(2 / π) : ℂ) ^ 2 = 2 / π := by
      rw [Complex.sq_ofReal_sqrt (by positivity)]
      push_cast
      rfl
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [ofReal_mul, mul_pow, h2]
    field_simp
  · rw [Complex.real_smul, ← Real.sqrt_inv, inv_div]

/-- **DLMF 7.7.15**: for `Re a > 0`, `∫₀^∞ e^{−at} cos (t²) dt = √(π/2) f(a/√(2π))`. -/
theorem hasLaplace_cos_sq (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ Complex.cos (t ^ 2)) a (√(π / 2) * fresnelAuxF (a / √(2 * π))) :=
  hasLaplace_comp_sq ha Complex.continuous_cos
    (fun t ↦ by simpa [← ofReal_cos] using Real.abs_cos_le_one t) fresnelC_zero hasDerivAt_fresnelC
    fun _ ↦ hasLaplace_fresnelC

/-- **DLMF 7.7.16**: for `Re a > 0`, `∫₀^∞ e^{−at} sin (t²) dt = √(π/2) g(a/√(2π))`. -/
theorem hasLaplace_sin_sq (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ Complex.sin (t ^ 2)) a (√(π / 2) * fresnelAuxG (a / √(2 * π))) :=
  hasLaplace_comp_sq ha Complex.continuous_sin
    (fun t ↦ by simpa [← ofReal_sin] using Real.abs_sin_le_one t) fresnelS_zero hasDerivAt_fresnelS
    fun _ ↦ hasLaplace_fresnelS

end TauCeti
