/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.NumberTheory.DedekindSum
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Checks for the cotangent form of Dedekind sums

A residue route to the reciprocity law of Dedekind sums writes
`s(h, c) = (1 / (4c)) ∑_{j=1}^{c-1} cot(π j / c) cot(π h j / c)` and integrates
`cot(π z) cot(π h z) cot(π c z)` around a rectangle one period wide. The residue at the integer
pole is `−(h² + c² + 1) / (3π h c)`, and the residues sum to `−1/π`. Tau Ceti proves the
reciprocity law `TauCeti.dedekindSum_add_dedekindSum` by counting lattice points instead, so these
checks test the cotangent normalization and the integer-pole residue against the Dedekind sum
`TauCeti.dedekindSum`.

* At `(h, c) = (2, 3)` the two terms are `cot(π/3) cot(2π/3)` and `cot(2π/3) cot(4π/3)`, both
  `−1/3`, so the cotangent form gives `(1/12)(−1/3 − 1/3) = −1/18 = s(2, 3)`. The normalization
  `1 / (2c)` would give `−1/9`.
* At `(h, c) = (1, 1)` the integrand is `cot³(π z)`, with a triple pole at `0` and no poles at
  fractions. Its residue there is `−1/π = −3/(3π)`, the integer-pole residue at `h = c = 1`, and
  `s(1, 1) = 0 = 3/12 − 1/4`. The residue comes from `TauCeti.Contour.residue_deriv_eq_zero`:
  off the integers `(cot²(π z))′ = −2π (cot³(π z) + cot(π z))`, so the residue of `cot³(π z)` is
  minus the residue `1/π` of `cot(π z)`.
-/

public section

open Real Filter Finset Topology TauCeti.Contour

namespace TauCeti.Examples.DedekindSumCotangent

/-! ### The cotangent form at `(h, c) = (2, 3)` -/

/-- `cot(π/3) = √3/3`. -/
theorem cot_pi_div_three : cot (π / 3) = √3 / 3 := by
  rw [Real.cot_eq_cos_div_sin, cos_pi_div_three, sin_pi_div_three,
    div_div_div_cancel_right₀ two_ne_zero, Real.sqrt_div_self']

/-- `cot(2π/3) = −√3/3`. -/
theorem cot_two_pi_div_three : cot (2 * π / 3) = -(√3 / 3) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub,
    neg_div, ← Real.cot_eq_cos_div_sin, cot_pi_div_three]

/-- `cot(4π/3) = √3/3`. -/
theorem cot_four_pi_div_three : cot (4 * π / 3) = √3 / 3 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.cot_eq_cos_div_sin, cos_add_pi, sin_add_pi,
    neg_div_neg_eq, ← Real.cot_eq_cos_div_sin, cot_pi_div_three]

/-- The cotangent sum for `(h, c) = (2, 3)` has the two terms `j = 1, 2`. -/
theorem sum_cot_mul_cot_two_three :
    ∑ j ∈ Ioo (0 : ℤ) 3, cot (π * j / 3) * cot (π * 2 * j / 3) =
      cot (π / 3) * cot (2 * π / 3) + cot (2 * π / 3) * cot (4 * π / 3) := by
  rw [show Ioo (0 : ℤ) 3 = {1, 2} by decide, sum_pair (by norm_num)]
  push_cast
  rw [show π * 1 / 3 = π / 3 by ring, show π * 2 * 1 / 3 = 2 * π / 3 by ring,
    show π * 2 / 3 = 2 * π / 3 by ring, show π * 2 * 2 / 3 = 4 * π / 3 by ring]

/-- **The cotangent form at `(h, c) = (2, 3)`.** Both terms are `−1/3`, so the normalization
`1 / (4c)` gives `(1/12)(−1/3 − 1/3) = −1/18`, which is `s(2, 3) = 1/18 − 1/9` by the defining
sum. The normalization `1 / (2c)` would give `−1/9`. -/
example : cot (π / 3) * cot (2 * π / 3) = -1 / 3 ∧ cot (2 * π / 3) * cot (4 * π / 3) = -1 / 3 ∧
    (1 / (4 * 3) : ℝ) * ∑ j ∈ Ioo (0 : ℤ) 3, cot (π * j / 3) * cot (π * 2 * j / 3) =
      dedekindSum 2 3 ∧
    dedekindSum 2 3 = -1 / 18 ∧
    (1 / (2 * 3) : ℝ) * ∑ j ∈ Ioo (0 : ℤ) 3, cot (π * j / 3) * cot (π * 2 * j / 3) =
      -1 / 9 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h23 : dedekindSum 2 3 = -1 / 18 := by
    rw [dedekindSum_def, show Ioo (0 : ℤ) 3 = {1, 2} by decide, sum_pair (by decide)]
    norm_num
  rw [sum_cot_mul_cot_two_three, cot_pi_div_three, cot_two_pi_div_three, cot_four_pi_div_three,
    h23]
  refine ⟨by linear_combination (-1 / 9 : ℝ) * h3, by linear_combination (-1 / 9 : ℝ) * h3, ?_,
    rfl, by linear_combination (-1 / 27 : ℝ) * h3⟩
  push_cast
  linear_combination (-1 / 54 : ℝ) * h3

/-! ### The residue route at `(h, c) = (1, 1)` -/

/-- `sin(π z)` has derivative `π` at `0`. -/
theorem hasDerivAt_sin_pi_mul_zero : HasDerivAt (fun z : ℂ ↦ Complex.sin (π * z)) π 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (π : ℂ)).csin

/-- Where `sin(π z) ≠ 0`, `cot(π z)` has derivative `−π / sin²(π z)`. -/
theorem hasDerivAt_cot_pi_mul {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Complex.cot (π * w)) (-π / Complex.sin (π * z) ^ 2) z :=
  ((Complex.hasDerivAt_cot hz).comp z ((hasDerivAt_id' z).const_mul (π : ℂ))).congr_deriv
    (by ring)

/-- `cot(π z) = cos(π z) / sin(π z)` has residue `1/π` at the simple zero `0` of the
denominator. -/
theorem residue_cot_pi_mul : residue (fun z : ℂ ↦ Complex.cot (π * z)) 0 = 1 / π := by
  simp_rw [Complex.cot_eq_cos_div_sin]
  rw [residue_div_of_zero_deriv_ne_zero (by fun_prop) (by fun_prop) (by simp)
    (by rw [hasDerivAt_sin_pi_mul_zero.deriv]; exact_mod_cast pi_ne_zero),
    hasDerivAt_sin_pi_mul_zero.deriv]
  simp

/-- **A triple pole.** `cot(π z)` has a simple pole at `0`, so `cot³(π z)` has a triple one. -/
example : meromorphicOrderAt (fun z : ℂ ↦ Complex.cot (π * z) ^ 3) 0 = -3 := by
  have hcot : (fun z : ℂ ↦ Complex.cot (π * z)) =
      fun z ↦ Complex.cos (π * z) / Complex.sin (π * z) :=
    funext fun z ↦ Complex.cot_eq_cos_div_sin _
  rw [fun_meromorphicOrderAt_pow (by rw [hcot]; fun_prop), hcot,
    meromorphicOrderAt_div_eq_neg_one (by fun_prop) (by simp) (by fun_prop) (by simp)
      (by rw [hasDerivAt_sin_pi_mul_zero.deriv]; exact_mod_cast pi_ne_zero)]
  rfl

/-- **The residue at the integer pole.** The residue of `cot³(π z)` at `0` is
`−1/π = −(1² + 1² + 1) / (3π · 1 · 1)`. Off the integers
`(cot²(π z))′ = −2π (cot³(π z) + cot(π z))`, which has residue `0`, so the residue of
`cot³(π z)` is minus the residue `1/π` of `cot(π z)`. -/
example : residue (fun z : ℂ ↦ Complex.cot (π * z) ^ 3) 0 = -1 / π ∧
    (-1 / π : ℂ) = -(1 ^ 2 + 1 ^ 2 + 1) / (3 * π * 1 * 1) := by
  refine ⟨?_, by ring⟩
  have hsin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Complex.sin (π * z) ≠ 0 :=
    hasDerivAt_sin_pi_mul_zero.eventually_ne (by exact_mod_cast pi_ne_zero)
  have hdiff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cot (π * w)) z :=
    hsin.mono fun z hz ↦ (hasDerivAt_cot_pi_mul hz).differentiableAt
  have hderiv {z : ℂ} (hz : Complex.sin (π * z) ≠ 0) :
      deriv (fun w : ℂ ↦ Complex.cot (π * w) ^ 2) z =
        -2 * π * (Complex.cot (π * z) ^ 3 + Complex.cot (π * z)) := by
    rw [((hasDerivAt_cot_pi_mul hz).fun_pow 2).deriv, Complex.cot_eq_cos_div_sin]
    norm_num
    field_simp
    linear_combination Complex.cos (π * z) * Complex.sin_sq_add_cos_sq (π * z)
  have h3 : residue (fun z : ℂ ↦ Complex.cot (π * z) ^ 3 + Complex.cot (π * z)) 0 = 0 := by
    rw [residue_congr_nhdsNE (g := fun z ↦ -(2 * π : ℂ)⁻¹ *
      deriv (fun w : ℂ ↦ Complex.cot (π * w) ^ 2) z), residue_const_mul, residue_deriv_eq_zero,
      mul_zero]
    filter_upwards [hsin] with z hz
    rw [hderiv hz]
    field_simp
  -- The residues of `cot³(π z)` and `cot(π z)` add up to that of their sum, which is `0`.
  have hadd := residue_add (hdiff.mono fun z h ↦ h.fun_pow 3) hdiff
  rw [residue_cot_pi_mul] at hadd
  linear_combination hadd.symm.trans h3

/-- **Reciprocity at `(1, 1)`.** `s(1, 1) = 0 = 3/12 − 1/4`: there are no poles at fractions. -/
example : dedekindSum 1 1 = 0 ∧ ((1 : ℚ) ^ 2 + 1 ^ 2 + 1) / (12 * 1 * 1) - 1 / 4 = 0 :=
  ⟨dedekindSum_one_right 1, by norm_num⟩

end TauCeti.Examples.DedekindSumCotangent
