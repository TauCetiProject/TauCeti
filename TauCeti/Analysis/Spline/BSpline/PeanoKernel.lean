/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.MeasureTheory.Integral.TruncatedPower
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Spline.BSpline.DividedDifference
import TauCeti.Order.Fin.Basic

/-!
# The B-spline as a Peano kernel

`Monotone.dividedDifference_eq_integral_bSpline` expresses a divided difference on
nondecreasing knots with distinct endpoints. For a function of class `C^(n + 1)` on
an open set containing the knot span, it integrates the derivative of order `n + 1`
against the degree-`n` B-spline and divides by `n!` times the span length.
It combines `TauCeti.bSpline_eq_dividedDifference` with
`Monotone.dividedDifference_eq_integral_dividedDifference_truncatedPower` to replace
point evaluations and derivatives at multiple knots by a single integral.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  Chapter 4, (7.16), p. 123 and Chapter 5, (2.1) and (2.7).
-/

public section

open Set

namespace TauCeti

/-- **The B-spline as a Peano kernel.** For a function of class `C^(n + 1)` near the
knot span, the divided difference of order `n + 1` is the integral of its derivative
of order `n + 1` against the degree-`n` B-spline, divided by the product of `n!` and
the span length. The knots must be nondecreasing and the span must have positive length. -/
theorem _root_.Monotone.dividedDifference_eq_integral_bSpline {t : ℕ → ℝ}
    (ht : Monotone t) (n i : ℕ)
    (hne : t i < t (i + n + 1)) (f : ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hxU : Icc (t i) (t (i + n + 1)) ⊆ U) (hf : ContDiffOn ℝ (n + 1) f U) :
    dividedDifference f (n + 1) (fun j : Fin (n + 2) => t (i + j)) =
      (∫ y in t i..t (i + n + 1), iteratedDeriv (n + 1) f y * bSpline t n i y) /
        (n.factorial * (t (i + n + 1) - t i)) := by
  have hmem (j : Fin (n + 2)) : t (i + j) ∈ Icc (t i) (t (i + n + 1)) :=
    ht.mapsTo_Icc ⟨by omega, by omega⟩
  have hc : ContinuousOn (iteratedDeriv (n + 1) f) U :=
    ((hf.of_le (by simp)).iteratedDeriv_of_isOpen (m := 0) hU).continuousOn
  have hd (k : ℕ) (hk : k ≤ n) (y : ℝ) (hy : y ∈ Icc (t i) (t (i + n + 1))) :
      DifferentiableAt ℝ (iteratedDeriv k f) y := by
    have hlt : (k : WithTop ℕ∞) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
    exact (hf.differentiableOn_iteratedDeriv hlt hU).differentiableAt (hU.mem_nhds (hxU hy))
  have hx := ht.comp_add_val i (n + 2)
  rw [hx.dividedDifference_eq_integral_dividedDifference_truncatedPower
    (by simpa only [Fin.val_zero, add_zero, Fin.val_last, ← add_assoc] using hne.ne)
    hmem (fun k hk ↦ hd k hk.le)
    (fun y hy ↦ (hd n le_rfl y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd n le_rfl y (Ioo_subset_Icc_self hy))
    ((hc.mono hxU).intervalIntegrable_of_Icc hne.le)]
  simp_rw [bSpline_eq_dividedDifference ht, fun_ite_eq_truncatedPower,
    mul_comm (iteratedDeriv (n + 1) f _), mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  field_simp [sub_ne_zero.mpr hne.ne']

end TauCeti
