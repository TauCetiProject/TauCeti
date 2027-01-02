/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
import TauCeti.Analysis.Complex.Basic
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
positive real number, then the principal square roots of `z` and `w` make an acute angle
(`Complex.re_cpow_neg_half_mul_conj_cpow_neg_half_pos`). This applies to `z = s + y` and
`w = t + (1 - y)`, and integrating over `s` and `t` gives the claim for the two integrals.

## Main results

* `Complex.re_carlsonRF_pos`, `Complex.carlsonRF_ne_zero`: for real `x ≥ 0` and `z > 0`,
  `R_F(x, y, z)` has positive real part, so is nonzero, for every `y` in the slit plane.
* `Complex.re_carlsonRF_zero_left_one_pos`, `Complex.carlsonRF_zero_left_one_ne_zero`:
  the case `R_F(0, y, 1)` of the complete integral.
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

/-- In the integrand of `R_F(x, w, z)` with real `x ≥ 0` and `z > 0` the two factors without `w` are
positive real numbers. -/
private theorem exists_carlsonRF_integrand_eq_mul {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 < z)
    (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ,
      ((t : ℂ) + x) ^ (-(1 / 2) : ℂ) * ((t : ℂ) + w) ^ (-(1 / 2) : ℂ) *
        ((t : ℂ) + z) ^ (-(1 / 2) : ℂ) = r * ((t : ℂ) + w) ^ (-(1 / 2) : ℂ) := by
  refine ⟨(t + x) ^ (-(1 / 2) : ℝ) * (t + z) ^ (-(1 / 2) : ℝ), by positivity, fun w ↦ ?_⟩
  rw [ofReal_mul, ofReal_cpow (by positivity), ofReal_cpow (by positivity)]
  push_cast
  ring

/-- Carlson's integral `R_F(x, y, z)` has positive real part for real `x ≥ 0` and `z > 0` and for
complex `y` in the slit plane. For real `y` this is part of `Complex.carlsonRF_pos`. -/
theorem re_carlsonRF_pos {x z : ℝ} {y : ℂ} (hx : 0 ≤ x) (hy : y ∈ slitPlane) (hz : 0 < z) :
    0 < (carlsonRF x y z).re := by
  have key := reCLM.map_setIntegral_pos_of_ae_pos (μ := volume) (by simp)
    (integrableOn_carlsonRF_integrand (TauCeti.ofReal_mem_slitPlane_union_zero hx) hy
      (ofReal_mem_slitPlane.2 hz))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      obtain ⟨r, hr, hf⟩ := exists_carlsonRF_integrand_eq_mul hx hz ht
      have h := (cpow_one_half_re_pos_iff _).2 (TauCeti.ofReal_add_mem_slitPlane hy (le_of_lt ht))
      rw [hf, reCLM_apply, re_ofReal_mul, cpow_neg]
      exact mul_pos hr (inv_re_pos.2 h))
  rw [carlsonRF_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  exact mul_pos one_half_pos (by simpa using key)

/-- Carlson's integral `R_F(x, y, z)` does not vanish for real `x ≥ 0` and `z > 0` and for complex
`y` in the slit plane. -/
theorem carlsonRF_ne_zero {x z : ℝ} {y : ℂ} (hx : 0 ≤ x) (hy : y ∈ slitPlane) (hz : 0 < z) :
    carlsonRF x y z ≠ 0 :=
  ne_zero_of_re_pos (re_carlsonRF_pos hx hy hz)

/-- Carlson's complete integral `R_F(0, y, 1)` has positive real part for `y` in the slit
plane. -/
theorem re_carlsonRF_zero_left_one_pos {y : ℂ} (hy : y ∈ slitPlane) :
    0 < (carlsonRF 0 y 1).re :=
  mod_cast re_carlsonRF_pos le_rfl hy one_pos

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
  have key := TauCeti.re_mul_conj_setIntegral_pos_of_ae_pos (μ := volume) (by simp) (hi hy')
    (a := ∫ s in Ioi (0 : ℝ), ((s : ℂ) + 0) ^ (-(1 / 2) : ℂ) * ((s : ℂ) + y) ^ (-(1 / 2) : ℂ) *
      ((s : ℂ) + 1) ^ (-(1 / 2) : ℂ)) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
    rw [RCLike.re_eq_complex_re, ← conj_re, map_mul, conj_conj, mul_comm]
    refine TauCeti.re_mul_conj_setIntegral_pos_of_ae_pos (by simp) (hi hy)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    obtain ⟨a, ha, hfa⟩ := exists_carlsonRF_integrand_eq_mul le_rfl one_pos ht
    obtain ⟨b, hb, hfb⟩ := exists_carlsonRF_integrand_eq_mul le_rfl one_pos hs
    rw [ofReal_zero, ofReal_one] at hfa hfb
    have hpos := re_cpow_neg_half_mul_conj_cpow_neg_half_pos
      (TauCeti.ofReal_add_mem_slitPlane hy' (le_of_lt ht))
      (TauCeti.ofReal_add_mem_slitPlane hy (le_of_lt hs)) (c := t + s + 1)
      (by have := mem_Ioi.1 ht; have := mem_Ioi.1 hs; positivity) (by push_cast; ring)
    rw [RCLike.re_eq_complex_re, hfa, hfb, map_mul, conj_ofReal, mul_mul_mul_comm, ← ofReal_mul,
      re_ofReal_mul]
    exact mul_pos (mul_pos ha hb) hpos)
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
