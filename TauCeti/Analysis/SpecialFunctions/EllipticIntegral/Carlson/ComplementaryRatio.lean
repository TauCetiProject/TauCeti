/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The ratio of Carlson's complementary complete integrals

For a complex number `y` off the two cuts `(-∞, 0]` and `[1, ∞)`, the complete elliptic integrals
at the complementary parameters `y` and `1 - y` are, in Carlson's form, `R_F(0, 1 - y, 1)` and
`R_F(0, y, 1)`. This file shows that their ratio has positive real part. Equivalently,
`i R_F(0, y, 1) / R_F(0, 1 - y, 1)` lies in the upper half-plane, which is what makes it the
parameter `τ` of a lattice, and of theta functions, attached to the squared modulus `y`.

The argument is a pointwise estimate. If `z` and `w` lie in the slit plane and `z + w` is a
positive real number, then the principal square roots of `z` and `w` make an acute angle. This
applies to `z = s + y` and `w = t + (1 - y)`, and integrating over `s` and `t` gives the claim for
the two integrals.

## Main results

* `Complex.re_cpow_neg_half_mul_conj_cpow_neg_half_pos`: the pointwise estimate.
* `Complex.re_carlsonRF_zero_left_one_pos`, `Complex.carlsonRF_zero_left_one_ne_zero`:
  `R_F(0, y, 1)` has positive real part, so is nonzero, for every `y` in the slit plane.
* `Complex.re_carlsonRF_mul_conj_carlsonRF_one_sub_pos`: `R_F(0, y, 1)` and `R_F(0, 1 - y, 1)`
  make an acute angle.
* `Complex.re_carlsonRF_div_carlsonRF_one_sub_pos`: their ratio has positive real part.

## References

* NIST *Digital Library of Mathematical Functions*, §19.25(i) and §22.2,
  <https://dlmf.nist.gov/19.25.i> and <https://dlmf.nist.gov/22.2>.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Complex

/-- If `z` and `w` lie in the slit plane and have a positive real sum, then `z ^ (-1/2)` and
`w ^ (-1/2)` make an acute angle. -/
theorem re_cpow_neg_half_mul_conj_cpow_neg_half_pos {z w : ℂ} (hz : z ∈ slitPlane)
    (hw : w ∈ slitPlane) {c : ℝ} (hc : 0 < c) (hzw : z + w = c) :
    0 < (z ^ (-(1 / 2) : ℂ) * conj (w ^ (-(1 / 2) : ℂ))).re := by
  have hp := (cpow_one_half_re_pos_iff z).2 hz
  have hr := (cpow_one_half_re_pos_iff w).2 hw
  have hsq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    simpa only [one_div] using cpow_ofNat_inv_pow x 2
  rw [← hsq z, ← hsq w] at hzw
  rw [cpow_neg, cpow_neg]
  generalize z ^ (1 / 2 : ℂ) = p at hp hzw ⊢
  generalize w ^ (1 / 2 : ℂ) = r at hr hzw ⊢
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr
  have h₁ := congrArg re hzw
  have h₂ := congrArg im hzw
  simp only [pow_two, add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im] at h₁ h₂
  have h₃ : p.re * p.im = -(r.re * r.im) := by linarith
  -- `(p.re² + r.re²) (r.re² - p.im²) = c r.re²`, so `p.im² < r.re²`.
  have h₄ : (p.re ^ 2 + r.re ^ 2) * (r.re ^ 2 - p.im ^ 2) = c * r.re ^ 2 := by
    linear_combination r.re ^ 2 * h₁ - (p.re * p.im - r.re * r.im) * h₃
  have h₅ : 0 < r.re ^ 2 - p.im ^ 2 := by
    refine pos_of_mul_pos_right (a := p.re ^ 2 + r.re ^ 2) ?_ (by positivity)
    rw [h₄]
    positivity
  have h₆ : r.re * (p.re * r.re + p.im * r.im) = p.re * (r.re ^ 2 - p.im ^ 2) := by
    linear_combination p.im * h₃
  have h₇ : 0 < p.re * r.re + p.im * r.im := by
    refine pos_of_mul_pos_right (a := r.re) ?_ hr.le
    rw [h₆]
    exact mul_pos hp h₅
  have h₈ : (p⁻¹ * conj r⁻¹).re = (p.re * r.re + p.im * r.im) / (normSq p * normSq r) := by
    simp only [mul_re, conj_re, conj_im, inv_re, inv_im]
    ring
  rw [h₈]
  exact div_pos h₇ (mul_pos (normSq_pos.2 hp0) (normSq_pos.2 hr0))

/-- If every value of an integrable function makes an acute angle with `a`, so does its
integral. -/
private theorem re_mul_conj_setIntegral_pos {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) {a : ℂ}
    (h : ∀ t ∈ Ioi (0 : ℝ), 0 < (a * conj (f t)).re) :
    0 < (a * conj (∫ t in Ioi (0 : ℝ), f t)).re := by
  have hg : IntegrableOn (fun t ↦ a * conj (f t)) (Ioi 0) :=
    (conjCLE.toContinuousLinearMap.integrable_comp hf).const_mul a
  have he : a * conj (∫ t in Ioi (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), a * conj (f t) := by
    rw [integral_const_mul, integral_conj]
  rw [he, ← RCLike.re_eq_complex_re, ← integral_re hg]
  exact TauCeti.setIntegral_pos_of_ae_pos (by simp) hg.re
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall h))

/-- In the integrand of `R_F(0, w, 1)` the two factors without `w` are positive real numbers. -/
private theorem exists_carlsonRF_integrand_eq_mul {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ,
      ((t : ℂ) + 0) ^ (-(1 / 2) : ℂ) * ((t : ℂ) + w) ^ (-(1 / 2) : ℂ) *
        ((t : ℂ) + 1) ^ (-(1 / 2) : ℂ) = r * ((t : ℂ) + w) ^ (-(1 / 2) : ℂ) := by
  refine ⟨t ^ (-(1 / 2) : ℝ) * (t + 1) ^ (-(1 / 2) : ℝ), by positivity, fun w ↦ ?_⟩
  rw [ofReal_mul, ofReal_cpow ht.le, ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- Carlson's complete integral `R_F(0, y, 1)` has positive real part for `y` in the slit
plane. -/
theorem re_carlsonRF_zero_left_one_pos {y : ℂ} (hy : y ∈ slitPlane) :
    0 < (carlsonRF 0 y 1).re := by
  have key := re_mul_conj_setIntegral_pos (a := 1)
    (integrableOn_carlsonRF_integrand (x := 0) (Or.inr rfl) hy one_mem_slitPlane) fun t ht ↦ by
      obtain ⟨r, hr, hf⟩ := exists_carlsonRF_integrand_eq_mul ht
      have h := (cpow_one_half_re_pos_iff _).2 (TauCeti.ofReal_add_mem_slitPlane hy (le_of_lt ht))
      rw [hf, one_mul, conj_re, re_ofReal_mul, cpow_neg, inv_re]
      exact mul_pos hr (div_pos h (normSq_pos.2 (ne_zero_of_re_pos h)))
  rw [one_mul, conj_re] at key
  rw [carlsonRF_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  exact mul_pos one_half_pos (by simpa using key)

/-- Carlson's complete integral `R_F(0, y, 1)` does not vanish for `y` in the slit plane. -/
theorem carlsonRF_zero_left_one_ne_zero {y : ℂ} (hy : y ∈ slitPlane) : carlsonRF 0 y 1 ≠ 0 :=
  ne_zero_of_re_pos (re_carlsonRF_zero_left_one_pos hy)

/-- **Carlson's complementary complete integrals make an acute angle**: for `y` off the cuts
`(-∞, 0]` and `[1, ∞)`, the product of `R_F(0, y, 1)` and the conjugate of `R_F(0, 1 - y, 1)` has
positive real part. -/
theorem re_carlsonRF_mul_conj_carlsonRF_one_sub_pos {y : ℂ} (hy : y ∈ slitPlane)
    (hy' : 1 - y ∈ slitPlane) :
    0 < (carlsonRF 0 y 1 * conj (carlsonRF 0 (1 - y) 1)).re := by
  have hi {w : ℂ} (hw : w ∈ slitPlane) :=
    integrableOn_carlsonRF_integrand (x := 0) (Or.inr rfl) hw one_mem_slitPlane
  have key := re_mul_conj_setIntegral_pos (hi hy')
    (a := ∫ s in Ioi (0 : ℝ), ((s : ℂ) + 0) ^ (-(1 / 2) : ℂ) * ((s : ℂ) + y) ^ (-(1 / 2) : ℂ) *
      ((s : ℂ) + 1) ^ (-(1 / 2) : ℂ)) fun t ht ↦ by
    rw [← conj_re, map_mul, conj_conj, mul_comm]
    refine re_mul_conj_setIntegral_pos (hi hy) fun s hs ↦ ?_
    obtain ⟨a, ha, hfa⟩ := exists_carlsonRF_integrand_eq_mul ht
    obtain ⟨b, hb, hfb⟩ := exists_carlsonRF_integrand_eq_mul hs
    have hpos := re_cpow_neg_half_mul_conj_cpow_neg_half_pos
      (TauCeti.ofReal_add_mem_slitPlane hy' (le_of_lt ht))
      (TauCeti.ofReal_add_mem_slitPlane hy (le_of_lt hs)) (c := t + s + 1)
      (by have := mem_Ioi.1 ht; have := mem_Ioi.1 hs; positivity) (by push_cast; ring)
    rw [hfa, hfb, map_mul, conj_ofReal, mul_mul_mul_comm, ← ofReal_mul, re_ofReal_mul]
    exact mul_pos (mul_pos ha hb) hpos
  rw [carlsonRF_def, carlsonRF_def, map_mul, mul_mul_mul_comm,
    show (1 / 2 : ℂ) * conj (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num [map_ofNat],
    re_ofReal_mul]
  exact mul_pos (by norm_num) key

/-- **The ratio of Carlson's complementary complete integrals has positive real part**: for `y`
off the cuts `(-∞, 0]` and `[1, ∞)`, `Re (R_F(0, y, 1) / R_F(0, 1 - y, 1)) > 0`. -/
theorem re_carlsonRF_div_carlsonRF_one_sub_pos {y : ℂ} (hy : y ∈ slitPlane)
    (hy' : 1 - y ∈ slitPlane) : 0 < (carlsonRF 0 y 1 / carlsonRF 0 (1 - y) 1).re := by
  have h := re_carlsonRF_mul_conj_carlsonRF_one_sub_pos hy hy'
  have h0 : carlsonRF 0 (1 - y) 1 ≠ 0 := carlsonRF_zero_left_one_ne_zero hy'
  rw [div_eq_mul_inv, inv_def, ← mul_assoc, re_mul_ofReal]
  exact mul_pos h (inv_pos.2 (normSq_pos.2 h0))

end Complex
