/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Mathieu.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.SpecialFunctions.Mathieu.Translations

/-!
# Parity and periodicity of solutions of Mathieu's equation

The coefficient `a - 2q cos 2z` of Mathieu's equation is even about `0` and about `π / 2`. So a
solution `w` is even about one of these points if and only if its derivative vanishes there, and
odd about it if and only if its value vanishes there. For an even or odd solution, a symmetry about
`π / 2` is the same as period or antiperiod `π`. The four combinations are the boundary conditions
at `0` and `π / 2` that single out the Mathieu functions `ce_{2n}`, `ce_{2n+1}`, `se_{2n+1}` and
`se_{2n+2}`.

## Main results

* `TauCeti.IsMathieuSolution.even_iff`, `TauCeti.IsMathieuSolution.odd_iff`: a solution `w` is even
  if and only if `w'(0) = 0`, and odd if and only if `w(0) = 0`.
* `TauCeti.IsMathieuSolution.forall_pi_div_two_sub_eq_add_iff`,
  `TauCeti.IsMathieuSolution.forall_pi_div_two_sub_eq_neg_add_iff`: the same about `π / 2`.
* `TauCeti.IsMathieuSolution.periodic_iff_of_even`,
  `TauCeti.IsMathieuSolution.antiperiodic_iff_of_even`,
  `TauCeti.IsMathieuSolution.periodic_iff_of_odd`,
  `TauCeti.IsMathieuSolution.antiperiodic_iff_of_odd`: for an even or odd solution, period or
  antiperiod `π` in terms of the value or the derivative at `π / 2`.

## References

* *NIST Digital Library of Mathematical Functions*, §28.2(v), Table 28.2.1 and equations
  28.2.21–28.2.22, <https://dlmf.nist.gov/28.2.v>, and §28.2(vi), Table 28.2.2,
  <https://dlmf.nist.gov/28.2.vi>.

The statements are the counterparts for Mathieu's equation in the complex domain of those for
Hill's equation on the real line in `TauCeti/Analysis/ODE/Hill/Reflection.lean`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {a q : ℂ} {w : ℂ → ℂ}

/-- A solution of Mathieu's equation is even if and only if `w'(0) = 0`. -/
theorem IsMathieuSolution.even_iff (hw : IsMathieuSolution a q w) :
    Function.Even w ↔ deriv w 0 = 0 :=
  ⟨fun h ↦ h.deriv_zero, fun h ↦ congrFun <|
    hw.comp_neg.eq_of_eq_of_deriv_eq (z₀ := 0) hw (by simp) (by simp [deriv_comp_neg, h])⟩

/-- A solution of Mathieu's equation is odd if and only if `w(0) = 0`. -/
theorem IsMathieuSolution.odd_iff (hw : IsMathieuSolution a q w) :
    Function.Odd w ↔ w 0 = 0 := by
  refine ⟨fun h ↦ h.map_zero, fun h z ↦ ?_⟩
  have hv := congrFun (hw.comp_neg.eq_of_eq_of_deriv_eq (z₀ := 0) (hw.smul (-1)) (by simp [h])
    (by simp [deriv_comp_neg])) z
  simpa using hv

/-- A solution of Mathieu's equation is even about `π / 2`, `w (π / 2 - z) = w (π / 2 + z)` for all
`z`, if and only if `w'(π / 2) = 0`. -/
theorem IsMathieuSolution.forall_pi_div_two_sub_eq_add_iff (hw : IsMathieuSolution a q w) :
    (∀ z, w (π / 2 - z) = w (π / 2 + z)) ↔ deriv w (π / 2) = 0 := by
  have h := hw.comp_add_pi_div_two.even_iff
  rw [deriv_comp_add_const, zero_add] at h
  simpa only [Function.Even, add_comm _ (π / 2 : ℂ), ← sub_eq_add_neg] using h

/-- A solution of Mathieu's equation is odd about `π / 2`, `w (π / 2 - z) = -w (π / 2 + z)` for all
`z`, if and only if `w(π / 2) = 0`. -/
theorem IsMathieuSolution.forall_pi_div_two_sub_eq_neg_add_iff (hw : IsMathieuSolution a q w) :
    (∀ z, w (π / 2 - z) = -w (π / 2 + z)) ↔ w (π / 2) = 0 := by
  have h := hw.comp_add_pi_div_two.odd_iff
  rw [zero_add] at h
  simpa only [Function.Odd, add_comm _ (π / 2 : ℂ), ← sub_eq_add_neg] using h

/-- An even solution of Mathieu's equation has period `π` if and only if `w'(π / 2) = 0`. -/
theorem IsMathieuSolution.periodic_iff_of_even (hw : IsMathieuSolution a q w)
    (heven : Function.Even w) : Function.Periodic w π ↔ deriv w (π / 2) = 0 := by
  rw [← hw.forall_pi_div_two_sub_eq_add_iff, ← heven.periodic_iff_forall_sub_eq_add, two_nsmul,
    add_halves]

/-- An even solution of Mathieu's equation has antiperiod `π` if and only if `w(π / 2) = 0`. -/
theorem IsMathieuSolution.antiperiodic_iff_of_even (hw : IsMathieuSolution a q w)
    (heven : Function.Even w) : Function.Antiperiodic w π ↔ w (π / 2) = 0 := by
  rw [← hw.forall_pi_div_two_sub_eq_neg_add_iff, ← heven.antiperiodic_iff_forall_sub_eq_neg_add,
    two_nsmul, add_halves]

/-- An odd solution of Mathieu's equation has period `π` if and only if `w(π / 2) = 0`. -/
theorem IsMathieuSolution.periodic_iff_of_odd (hw : IsMathieuSolution a q w)
    (hodd : Function.Odd w) : Function.Periodic w π ↔ w (π / 2) = 0 := by
  rw [← hw.forall_pi_div_two_sub_eq_neg_add_iff, ← hodd.periodic_iff_forall_sub_eq_neg_add,
    two_nsmul, add_halves]

/-- An odd solution of Mathieu's equation has antiperiod `π` if and only if `w'(π / 2) = 0`. -/
theorem IsMathieuSolution.antiperiodic_iff_of_odd (hw : IsMathieuSolution a q w)
    (hodd : Function.Odd w) : Function.Antiperiodic w π ↔ deriv w (π / 2) = 0 := by
  rw [← hw.forall_pi_div_two_sub_eq_add_iff, ← hodd.antiperiodic_iff_forall_sub_eq_add, two_nsmul,
    add_halves]

end TauCeti
