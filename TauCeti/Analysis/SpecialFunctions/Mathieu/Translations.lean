/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Complex.EvenAnalytic

/-!
# Translations of Mathieu's equation and the half-period identities

The coefficient `a - 2q cos 2z` of Mathieu's equation has period `π`, and a translation by `π / 2`
changes the sign of `q`. So `z ↦ w (z ± π)` solves the equation with the same parameters as `w`
does, and `z ↦ w (z ± π / 2)` solves the one with `q` replaced by `-q` (DLMF 28.2.4). Expanding
these translates in the basic solutions `w_I`, `w_II` gives the translation formulas
DLMF 28.2.7 and 28.2.8, and the identities DLMF 28.2.9 to 28.2.13, which express the values of
`w_I`, `w_II` and their derivatives at the period `π` by those at the half-period `π / 2`.

## Main results

* `TauCeti.IsMathieuSolution.comp_add_pi`, `TauCeti.IsMathieuSolution.comp_sub_pi`: the translates
  `z ↦ w (z ± π)` of a solution are solutions.
* `TauCeti.IsMathieuSolution.comp_add_pi_div_two`, `TauCeti.IsMathieuSolution.comp_sub_pi_div_two`:
  the translates `z ↦ w (z ± π / 2)` solve Mathieu's equation with parameters `a`, `-q`.
* `TauCeti.IsMathieuSolution.apply_add_pi`, `TauCeti.IsMathieuSolution.apply_sub_pi`:
  `w (z ± π) = w (±π) w_I(z) + w' (±π) w_II(z)` for every solution `w`.
* `TauCeti.IsMathieuSolution.apply_add_pi_div_two`,
  `TauCeti.IsMathieuSolution.deriv_apply_add_pi_div_two`,
  `TauCeti.IsMathieuSolution.apply_pi_div_two_sub`,
  `TauCeti.IsMathieuSolution.deriv_apply_pi_div_two_sub`: the expansions of `w (π / 2 ± z)` and
  `w' (π / 2 ± z)` in the basic solutions with parameters `a`, `-q`.
* `TauCeti.mathieuWI_pi_div_two_neg`, `TauCeti.mathieuWII_pi_div_two_neg`,
  `TauCeti.deriv_mathieuWI_pi_div_two_neg`, `TauCeti.deriv_mathieuWII_pi_div_two_neg`: the values
  at `π / 2` of the basic solutions with parameters `a`, `-q` and of their derivatives:
  `w_I(π/2; a, -q) = w_II'(π/2; a, q)`, `w_II(π/2; a, -q) = w_II(π/2; a, q)`,
  `w_I'(π/2; a, -q) = w_I'(π/2; a, q)`, `w_II'(π/2; a, -q) = w_I(π/2; a, q)`.
* `TauCeti.mathieuWI_add_pi`, `TauCeti.mathieuWI_sub_pi`, `TauCeti.mathieuWII_add_pi`,
  `TauCeti.mathieuWII_sub_pi`: the translation formulas DLMF 28.2.7 and 28.2.8.
* `TauCeti.mathieuWI_pi`, `TauCeti.deriv_mathieuWII_pi`,
  `TauCeti.mathieuWI_pi_eq_deriv_mathieuWII_pi`, `TauCeti.mathieuWI_pi_sub_one`,
  `TauCeti.mathieuWI_pi_add_one`, `TauCeti.deriv_mathieuWI_pi`, `TauCeti.mathieuWII_pi`: the
  half-period identities DLMF 28.2.9 to 28.2.13.
* `TauCeti.mathieuWI_pi_eq_one_iff`, `TauCeti.mathieuWI_pi_eq_neg_one_iff`: `w_I(π) = ±1` in terms
  of the zeros of the four boundary values at `π / 2`.
* `TauCeti.mathieuWI_pi_neg`: `w_I(π; a, -q) = w_I(π; a, q)` (DLMF 28.2.16, second equality).
* `TauCeti.exists_analyticOnNhd_mathieuWI_pi_eq_comp_sq`: `w_I(π; a, q)` is an entire function of
  `(a, q²)`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §19.3, Example 3, p. 411.
* *NIST Digital Library of Mathematical Functions*, equations 28.2.4, 28.2.7–28.2.13 and 28.2.16.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Mathieu/Basic/Properties.lean` (`DLMF.Mathieu.IsMathieuSolution.comp_add_pi`,
`comp_add_half_pi`, `mathieuWI_add_pi`, `mathieuWI_pi_sub_one`, `mathieuWI_half_pi_neg_q` and
their companions) and `DLMF/Mathieu/Basic/Floquet.lean` (`DLMF.Mathieu.mathieuWI_pi_neg_q`). The
proofs here expand the half-period translate (by `π / 2`) of a solution in the basic solutions with
parameters `a`, `-q`.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

variable {a q : ℂ} {w : ℂ → ℂ}

section Translations

/-- If the translation by `c` turns the coefficient `q cos 2z` into `q' cos 2z`, then the
translate `z ↦ w (z + c)` of a solution of Mathieu's equation with parameters `a`, `q` solves the
equation with parameters `a`, `q'`. -/
private theorem IsMathieuSolution.comp_add_const (hw : IsMathieuSolution a q w) {c q' : ℂ}
    (hc : ∀ z, q * Complex.cos (2 * (z + c)) = q' * Complex.cos (2 * z)) :
    IsMathieuSolution a q' fun z ↦ w (z + c) := by
  refine .mk (hw.differentiable.comp (differentiable_id.add_const c)) fun z ↦ ?_
  have h : deriv (fun z ↦ w (z + c)) = fun z ↦ deriv w (z + c) :=
    funext fun z ↦ deriv_comp_add_const w c z
  rw [h, deriv_comp_add_const (deriv w) c z]
  linear_combination hw.deriv_deriv_add (z + c) + 2 * w (z + c) * hc z

/-- The translate `z ↦ w (z + π)` of a solution of Mathieu's equation is a solution, since the
coefficient `a - 2q cos 2z` has period `π` (DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_add_pi (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a q fun z ↦ w (z + π) :=
  hw.comp_add_const fun z ↦ by rw [mul_add, Complex.cos_add_two_pi]

/-- The translate `z ↦ w (z - π)` of a solution of Mathieu's equation is a solution
(DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_sub_pi (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a q fun z ↦ w (z - π) := by
  simpa only [sub_eq_add_neg] using hw.comp_add_const (c := -π) (q' := q) fun z ↦ by
    rw [mul_add, mul_neg, ← sub_eq_add_neg, Complex.cos_sub_two_pi]

/-- The translate `z ↦ w (z + π / 2)` of a solution of Mathieu's equation with parameters `a`, `q`
solves the equation with parameters `a`, `-q`, since `cos (2z + π) = -cos 2z` (DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_add_pi_div_two (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a (-q) fun z ↦ w (z + π / 2) :=
  hw.comp_add_const fun z ↦ by
    rw [mul_add, mul_div_cancel₀ _ (two_ne_zero' ℂ), Complex.cos_add_pi, mul_neg, neg_mul]

/-- The translate `z ↦ w (z - π / 2)` of a solution of Mathieu's equation with parameters `a`, `q`
solves the equation with parameters `a`, `-q` (DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_sub_pi_div_two (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a (-q) fun z ↦ w (z - π / 2) := by
  simpa only [sub_eq_add_neg] using hw.comp_add_const (c := -(π / 2)) (q' := -q) fun z ↦ by
    rw [mul_add, mul_neg, mul_div_cancel₀ _ (two_ne_zero' ℂ), ← sub_eq_add_neg,
      Complex.cos_sub_pi, mul_neg, neg_mul]

/-- The translate by `π` of a solution `w` of Mathieu's equation in the basic solutions:
`w (z + π) = w(π) w_I(z) + w'(π) w_II(z)`. -/
theorem IsMathieuSolution.apply_add_pi (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π) = w π * mathieuWI a q z + deriv w π * mathieuWII a q z := by
  simpa only [zero_add, deriv_comp_add_const] using hw.comp_add_pi.eq_add z

/-- The translate by `-π` of a solution `w` of Mathieu's equation in the basic solutions:
`w (z - π) = w(-π) w_I(z) + w'(-π) w_II(z)`. -/
theorem IsMathieuSolution.apply_sub_pi (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z - π) = w (-π) * mathieuWI a q z + deriv w (-π) * mathieuWII a q z := by
  simpa only [zero_sub, deriv_comp_sub_const] using hw.comp_sub_pi.eq_add z

/-- The translate by `π / 2` of a solution `w` of Mathieu's equation with parameters `a`, `q` in
the basic solutions with parameters `a`, `-q`:
`w (z + π/2) = w(π/2) w_I(z; a, -q) + w'(π/2) w_II(z; a, -q)`. -/
theorem IsMathieuSolution.apply_add_pi_div_two (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π / 2) =
      w (π / 2) * mathieuWI a (-q) z + deriv w (π / 2) * mathieuWII a (-q) z := by
  simpa only [zero_add, deriv_comp_add_const] using hw.comp_add_pi_div_two.eq_add z

/-- The derivative of a solution `w` of Mathieu's equation with parameters `a`, `q` at `z + π / 2`
in the basic solutions with parameters `a`, `-q`:
`w' (z + π/2) = w(π/2) w_I'(z; a, -q) + w'(π/2) w_II'(z; a, -q)`. -/
theorem IsMathieuSolution.deriv_apply_add_pi_div_two (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv w (z + π / 2) =
      w (π / 2) * deriv (mathieuWI a (-q)) z + deriv w (π / 2) * deriv (mathieuWII a (-q)) z := by
  simpa only [zero_add, deriv_comp_add_const] using hw.comp_add_pi_div_two.deriv_eq_add z

/-- The reflection in `π / 4` of a solution `w` of Mathieu's equation with parameters `a`, `q` in
the basic solutions with parameters `a`, `-q`:
`w (π/2 - z) = w(π/2) w_I(z; a, -q) - w'(π/2) w_II(z; a, -q)`. -/
theorem IsMathieuSolution.apply_pi_div_two_sub (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (π / 2 - z) =
      w (π / 2) * mathieuWI a (-q) z - deriv w (π / 2) * mathieuWII a (-q) z := by
  rw [sub_eq_neg_add, hw.apply_add_pi_div_two, mathieuWI_neg, mathieuWII_neg, mul_neg,
    sub_eq_add_neg]

/-- The derivative of a solution `w` of Mathieu's equation with parameters `a`, `q` at
`π / 2 - z` in the basic solutions with parameters `a`, `-q`:
`w' (π/2 - z) = -w(π/2) w_I'(z; a, -q) + w'(π/2) w_II'(z; a, -q)`. -/
theorem IsMathieuSolution.deriv_apply_pi_div_two_sub (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv w (π / 2 - z) =
      -(w (π / 2) * deriv (mathieuWI a (-q)) z) +
        deriv w (π / 2) * deriv (mathieuWII a (-q)) z := by
  rw [sub_eq_neg_add, hw.deriv_apply_add_pi_div_two, deriv_mathieuWI_neg, deriv_mathieuWII_neg,
    mul_neg]

end Translations

section HalfPeriod

variable (a q)

/-- `w_I(π/2; a, -q) = w_II'(π/2; a, q)`. -/
theorem mathieuWI_pi_div_two_neg :
    mathieuWI a (-q) (π / 2) = deriv (mathieuWII a q) (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).apply_pi_div_two_sub (π / 2)
  rw [sub_self, mathieuWI_zero] at hI
  rw [sub_self, mathieuWII_zero] at hII
  linear_combination deriv (mathieuWI a q) (π / 2) * hII -
    deriv (mathieuWII a q) (π / 2) * hI -
    mathieuWI a (-q) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- `w_II(π/2; a, -q) = w_II(π/2; a, q)`. -/
@[simp]
theorem mathieuWII_pi_div_two_neg :
    mathieuWII a (-q) (π / 2) = mathieuWII a q (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).apply_pi_div_two_sub (π / 2)
  rw [sub_self, mathieuWI_zero] at hI
  rw [sub_self, mathieuWII_zero] at hII
  linear_combination mathieuWI a q (π / 2) * hII - mathieuWII a q (π / 2) * hI -
    mathieuWII a (-q) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- `w_I'(π/2; a, -q) = w_I'(π/2; a, q)`. -/
@[simp]
theorem deriv_mathieuWI_pi_div_two_neg :
    deriv (mathieuWI a (-q)) (π / 2) = deriv (mathieuWI a q) (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).deriv_apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).deriv_apply_pi_div_two_sub (π / 2)
  rw [sub_self, deriv_mathieuWI_zero] at hI
  rw [sub_self, deriv_mathieuWII_zero] at hII
  linear_combination deriv (mathieuWII a q) (π / 2) * hI -
    deriv (mathieuWI a q) (π / 2) * hII -
    deriv (mathieuWI a (-q)) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- `w_II'(π/2; a, -q) = w_I(π/2; a, q)`. -/
theorem deriv_mathieuWII_pi_div_two_neg :
    deriv (mathieuWII a (-q)) (π / 2) = mathieuWI a q (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).deriv_apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).deriv_apply_pi_div_two_sub (π / 2)
  rw [sub_self, deriv_mathieuWI_zero] at hI
  rw [sub_self, deriv_mathieuWII_zero] at hII
  linear_combination mathieuWII a q (π / 2) * hI - mathieuWI a q (π / 2) * hII -
    deriv (mathieuWII a (-q)) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- `w_I(π) = w_I(π/2) w_II'(π/2) + w_I'(π/2) w_II(π/2)`. -/
theorem mathieuWI_pi :
    mathieuWI a q π = mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) +
      deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2) := by
  have h := (isMathieuSolution_mathieuWI a q).apply_add_pi_div_two (π / 2)
  rwa [add_halves, mathieuWI_pi_div_two_neg, mathieuWII_pi_div_two_neg] at h

/-- `w_II'(π) = w_I(π/2) w_II'(π/2) + w_I'(π/2) w_II(π/2)`. -/
theorem deriv_mathieuWII_pi :
    deriv (mathieuWII a q) π = mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) +
      deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2) := by
  have h := (isMathieuSolution_mathieuWII a q).deriv_apply_add_pi_div_two (π / 2)
  rw [add_halves, deriv_mathieuWI_pi_div_two_neg, deriv_mathieuWII_pi_div_two_neg] at h
  linear_combination h

/-- **DLMF 28.2.9**: `w_I(π) = w_II'(π)`. -/
theorem mathieuWI_pi_eq_deriv_mathieuWII_pi :
    mathieuWI a q π = deriv (mathieuWII a q) π := by
  rw [mathieuWI_pi, deriv_mathieuWII_pi]

/-- **DLMF 28.2.10**: `w_I(π) - 1 = 2 w_I'(π/2) w_II(π/2)`. -/
theorem mathieuWI_pi_sub_one :
    mathieuWI a q π - 1 = 2 * deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2) := by
  linear_combination mathieuWI_pi a q + wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- **DLMF 28.2.11**: `w_I(π) + 1 = 2 w_I(π/2) w_II'(π/2)`. -/
theorem mathieuWI_pi_add_one :
    mathieuWI a q π + 1 = 2 * mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) := by
  linear_combination mathieuWI_pi a q - wronskian_mathieuWI_mathieuWII a q (π / 2)

variable {a q} in
/-- `w_I(π; a, q) = 1` if and only if `w_I'(π/2; a, q) = 0` or `w_II(π/2; a, q) = 0`: the
eigenvalues `a` of the problem of period `π` are those of the boundary conditions
`w'(0) = w'(π/2) = 0` and `w(0) = w(π/2) = 0`. -/
theorem mathieuWI_pi_eq_one_iff : mathieuWI a q π = 1 ↔
    deriv (mathieuWI a q) (π / 2) = 0 ∨ mathieuWII a q (π / 2) = 0 := by
  rw [← sub_eq_zero, mathieuWI_pi_sub_one, mul_eq_zero, mul_eq_zero,
    or_iff_right (two_ne_zero (α := ℂ))]

variable {a q} in
/-- `w_I(π; a, q) = -1` if and only if `w_I(π/2; a, q) = 0` or `w_II'(π/2; a, q) = 0`: the
eigenvalues `a` of the problem of antiperiod `π` are those of the boundary conditions
`w'(0) = w(π/2) = 0` and `w(0) = w'(π/2) = 0`. -/
theorem mathieuWI_pi_eq_neg_one_iff : mathieuWI a q π = -1 ↔
    mathieuWI a q (π / 2) = 0 ∨ deriv (mathieuWII a q) (π / 2) = 0 := by
  rw [← sub_eq_zero, sub_neg_eq_add, mathieuWI_pi_add_one, mul_eq_zero, mul_eq_zero,
    or_iff_right (two_ne_zero (α := ℂ))]

/-- **DLMF 28.2.12**: `w_I'(π) = 2 w_I(π/2) w_I'(π/2)`. -/
theorem deriv_mathieuWI_pi :
    deriv (mathieuWI a q) π = 2 * mathieuWI a q (π / 2) * deriv (mathieuWI a q) (π / 2) := by
  have h := (isMathieuSolution_mathieuWI a q).deriv_apply_add_pi_div_two (π / 2)
  rw [add_halves, deriv_mathieuWI_pi_div_two_neg, deriv_mathieuWII_pi_div_two_neg] at h
  linear_combination h

/-- **DLMF 28.2.13**: `w_II(π) = 2 w_II(π/2) w_II'(π/2)`. -/
theorem mathieuWII_pi :
    mathieuWII a q π = 2 * mathieuWII a q (π / 2) * deriv (mathieuWII a q) (π / 2) := by
  have h := (isMathieuSolution_mathieuWII a q).apply_add_pi_div_two (π / 2)
  rw [add_halves, mathieuWI_pi_div_two_neg, mathieuWII_pi_div_two_neg] at h
  linear_combination h

/-- **DLMF 28.2.16**, second equality: `w_I(π; a, -q) = w_I(π; a, q)`. The identity holds at
`z = π` and not for all `z`. -/
@[simp]
theorem mathieuWI_pi_neg : mathieuWI a (-q) π = mathieuWI a q π := by
  rw [mathieuWI_pi a (-q), mathieuWI_pi_div_two_neg, mathieuWII_pi_div_two_neg,
    deriv_mathieuWI_pi_div_two_neg, deriv_mathieuWII_pi_div_two_neg, mathieuWI_pi a q]
  ring

/-- `w_I(π; a, q)` is an entire function of `(a, q²)`: there is `F`, analytic on `ℂ × ℂ`, with
`w_I(π; a, q) = F (a, q ^ 2)` for all `a` and `q`. -/
theorem exists_analyticOnNhd_mathieuWI_pi_eq_comp_sq :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ a q, mathieuWI a q π = F (a, q ^ 2) := by
  have hf : AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ mathieuWI x.1 x.2 π) univ := fun x _ ↦
    AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ ↦ mathieuWI p.2.1 p.2.2 p.1)
      (f := fun x : ℂ × ℂ ↦ ((π : ℂ), x.1, x.2)) (analyticOnNhd_mathieuWI _ (mem_univ _))
      (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))
  obtain ⟨F, hF, h⟩ := hf.exists_comp_sq_eq_of_even fun a q ↦ mathieuWI_pi_neg a q
  exact ⟨F, hF, fun a q ↦ (h a q).symm⟩

end HalfPeriod

section TranslationFormulas

variable (a q)

/-- **DLMF 28.2.7**, upper sign: `w_I(z + π) = w_I(π) w_I(z) + w_I'(π) w_II(z)`. -/
theorem mathieuWI_add_pi (z : ℂ) :
    mathieuWI a q (z + π) =
      mathieuWI a q π * mathieuWI a q z + deriv (mathieuWI a q) π * mathieuWII a q z :=
  (isMathieuSolution_mathieuWI a q).apply_add_pi z

/-- **DLMF 28.2.7**, lower sign: `w_I(z - π) = w_I(π) w_I(z) - w_I'(π) w_II(z)`. -/
theorem mathieuWI_sub_pi (z : ℂ) :
    mathieuWI a q (z - π) =
      mathieuWI a q π * mathieuWI a q z - deriv (mathieuWI a q) π * mathieuWII a q z := by
  rw [(isMathieuSolution_mathieuWI a q).apply_sub_pi, mathieuWI_neg, deriv_mathieuWI_neg,
    neg_mul, sub_eq_add_neg]

/-- **DLMF 28.2.8**, upper sign: `w_II(z + π) = w_II(π) w_I(z) + w_II'(π) w_II(z)`. -/
theorem mathieuWII_add_pi (z : ℂ) :
    mathieuWII a q (z + π) =
      mathieuWII a q π * mathieuWI a q z + deriv (mathieuWII a q) π * mathieuWII a q z :=
  (isMathieuSolution_mathieuWII a q).apply_add_pi z

/-- **DLMF 28.2.8**, lower sign: `w_II(z - π) = -w_II(π) w_I(z) + w_II'(π) w_II(z)`. -/
theorem mathieuWII_sub_pi (z : ℂ) :
    mathieuWII a q (z - π) =
      -(mathieuWII a q π * mathieuWI a q z) + deriv (mathieuWII a q) π * mathieuWII a q z := by
  rw [(isMathieuSolution_mathieuWII a q).apply_sub_pi, mathieuWII_neg, deriv_mathieuWII_neg,
    neg_mul]

end TranslationFormulas

end TauCeti
