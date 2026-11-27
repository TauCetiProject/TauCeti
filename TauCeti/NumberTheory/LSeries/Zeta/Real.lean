/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries

/-!
# The real part of the Riemann zeta function on `(1, ∞)`

The Dirichlet series gives a strict lower bound of `1` and strict decrease on the real half-line.
These are the real-axis comparisons used in the ExplicitZetaBounds roadmap, §3.4.
-/

public section

namespace TauCeti

private theorem summable_zeta_real_terms {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s)) :=
  ((Real.summable_one_div_nat_add_rpow 1 s).mpr hs).congr fun n ↦ by
    rw [abs_of_nonneg (by positivity)]

/-- On the real half-line of absolute convergence, the real part of zeta is the sum of the
real Dirichlet series. -/
theorem riemannZeta_re_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta s).re = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s) := by
  have hcast :
      ((∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s) : ℝ) : ℂ) =
        ∑' n : ℕ, 1 / ((n + 1 : ℂ) ^ (s : ℂ)) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [Complex.ofReal_cpow (by positivity : 0 ≤ (n + 1 : ℝ))]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), ← hcast, Complex.ofReal_re]

/-- At a real argument strictly greater than `1`, the real part of zeta is strictly greater than
`1` because the Dirichlet series has a positive tail after its unit term. -/
theorem one_lt_riemannZeta_re {s : ℝ} (hs : 1 < s) : 1 < (riemannZeta s).re := by
  rw [riemannZeta_re_eq_tsum hs, (summable_zeta_real_terms hs).tsum_eq_zero_add]
  have hsum := (summable_nat_add_iff 1).mpr (summable_zeta_real_terms hs)
  have htail := hsum.tsum_pos (i := 0) (fun n ↦ by positivity) (by positivity)
  simpa using add_lt_add_left htail (1 : ℝ)

/-- The real part of zeta is strictly decreasing on the real half-line `(1, ∞)`.
The term with denominator `2 ^ s` supplies strictness in the series comparison. -/
theorem strictAntiOn_riemannZeta_re :
    StrictAntiOn (fun s : ℝ ↦ (riemannZeta s).re) (Set.Ioi 1) := by
  intro a ha b hb hab
  -- Reduce the applications of the function in the StrictAntiOn goal before rewriting.
  change (riemannZeta b).re < (riemannZeta a).re
  rw [riemannZeta_re_eq_tsum hb, riemannZeta_re_eq_tsum ha]
  refine (summable_zeta_real_terms ha).tsum_lt_tsum_of_nonneg
    (fun n ↦ by positivity) (fun n ↦ ?_) (i := 1) ?_
  · apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n)) hab.le
  · apply one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by positivity) _)
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hab

end TauCeti
