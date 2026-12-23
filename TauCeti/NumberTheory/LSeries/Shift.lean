/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.LSeries.Twist

/-!
# The difference of two translates of a Dirichlet series

The first coefficient cancels in the difference `L(s + x) - L(t + x)`. Multiplying by `2^x`
and letting the real variable `x` tend to infinity recovers the difference of the two terms at
index `2`, even if the series does not converge at `s` or `t`.
-/

public section

open Filter Topology

namespace TauCeti.LSeries

/-- The first-order difference of two translates at positive real infinity is determined by
the second coefficient. -/
theorem tendsto_two_cpow_mul_sub {f : ℕ → ℂ} (hf : LSeries.abscissaOfAbsConv f < ⊤)
    (s t : ℂ) :
    Tendsto (fun x : ℝ ↦ (2 : ℂ) ^ (x : ℂ) * (LSeries f (s + x) - LSeries f (t + x)))
      atTop (𝓝 (f 2 / (2 : ℂ) ^ s - f 2 / (2 : ℂ) ^ t)) := by
  obtain ⟨r, hr, -⟩ := EReal.exists_between_coe_real hf
  have hterm (z : ℂ) : ∀ {n}, n ≠ 0 →
      LSeries.term f z n = (fun m : ℕ ↦ f m * (m : ℂ) ^ (-z)) n := by
    intro n hn
    simp only [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
  have h (z : ℂ) : ∀ᶠ x : ℝ in atTop, LSeriesSummable (LSeries.term f z) x := by
    filter_upwards [eventually_ge_atTop (r - z.re)] with x hx
    rw [LSeriesSummable_congr _ (hterm z), LSeriesSummable_mul_natCast_cpow_neg_iff,
      add_comm (x : ℂ)]
    exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (hr.trans_le (by
      rw [EReal.coe_le_coe_iff, Complex.add_re, Complex.ofReal_re]
      exact sub_le_iff_le_add'.mp hx))
  obtain ⟨x, hs, ht⟩ := ((h s).and (h t)).exists
  have hlim := LSeries.tendsto_cpow_mul_atTop (n := 1)
    (f := LSeries.term f s - LSeries.term f t)
    (by intro m hm; interval_cases m <;> simp [LSeries.term_def])
    ((hs.sub ht).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  norm_num [LSeries.term_def] at hlim
  refine hlim.congr' ?_
  filter_upwards [h s, h t] with y hy hy'
  have shift (z : ℂ) : LSeries (LSeries.term f z) y = LSeries f (z + y) := by
    rw [LSeries_congr (hterm z), LSeries_mul_natCast_cpow_neg, add_comm (y : ℂ)]
  rw [LSeries_sub hy hy', shift s, shift t]

end TauCeti.LSeries
