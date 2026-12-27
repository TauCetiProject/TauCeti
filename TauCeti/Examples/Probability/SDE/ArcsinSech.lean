/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Probability.SDE.CoefficientEquations
import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The arcsin–sech chart

The equation `dY = f(Y) dX + f(Y) d[X]` for a continuous local martingale `X` is transformed by a
chart `g` with `g' = f ∘ g` into the equation `dZ = dX + b(Z) d[X]` for `Y = g(Z)`, with the drift
`b = 1 - ½ f' ∘ g`.

* **The sine.** For `f = sin` the function `arcsin (1 / cosh (z - C))` is a chart on the branch
  `z < C`. The chart `g z = 2 arctan (exp (z - C))` extends it to the real line
  (`TauCeti.Examples.ArcsinSech.chart_eq_arcsin`) with `g' = sin g` everywhere
  (`TauCeti.Examples.ArcsinSech.hasDerivAt_chart`). The drift is `1 - ½ tanh (C - z)`, which is
  constant on no nonempty open interval
  (`TauCeti.Examples.ArcsinSech.not_eventually_drift_eq`). So on no nonempty open region is there a
  function `h` that satisfies the coefficient equations for `Z = h(X, [X])`
  (`TauCeti.Examples.ArcsinSech.not_forall_satisfiesCoefficientEquationsAt`).
* **The identity.** For `f y = y` the chart is `exp` and the drift is the constant `½`, so
  `Z = Z₀ + (X - X₀) + ½ [X]`
  (`TauCeti.Examples.ArcsinSech.satisfiesCoefficientEquationsAt_affine_expChart`). The obstruction
  therefore depends on `f`.

## References

* A. H. Dooley, *Pure Mathematics IV — Outline notes on Stochastic Differential Equations*,
  MATH5695, University of New South Wales, 1995–1998, with modifications by B. R. F. Jefferies,
  2000–2001, for the equation, its transformation by a chart (pp. 264–265) and the branch
  `arcsin (1 / cosh (z - C))`, `z < C`.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace TauCeti.Examples.ArcsinSech

open TauCeti.Probability

/-- The chart `g z = 2 arctan (exp (z - C))` of the equation `g' = sin g`, which extends the branch
`arcsin (1 / cosh (z - C))`, `z < C`, to the real line. -/
def chart (C z : ℝ) : ℝ := 2 * arctan (exp (z - C))

/-- The formula for the chart. -/
theorem chart_def (C z : ℝ) : chart C z = 2 * arctan (exp (z - C)) := by
  rw [chart]

/-- The sine of the chart is the hyperbolic secant of `z - C`. -/
theorem sin_chart (C z : ℝ) : sin (chart C z) = (cosh (z - C))⁻¹ := by
  rw [chart_def, sin_two_mul_arctan, cosh_eq, exp_neg]
  field_simp
  ring

/-- The cosine of the chart is `tanh (C - z)`. -/
theorem cos_chart (C z : ℝ) : cos (chart C z) = tanh (C - z) := by
  rw [chart_def, cos_two_mul, cos_sq_arctan, tanh_eq, neg_sub, ← neg_sub z C, exp_neg]
  field_simp
  ring

/-- The chart solves `g' = sin g` on the real line. -/
theorem hasDerivAt_chart (C z : ℝ) : HasDerivAt (chart C) (sin (chart C z)) z := by
  have h := ((hasDerivAt_id z).sub_const C).exp.arctan.const_mul 2
  simp only [id, mul_one] at h
  convert h using 1
  · exact funext (chart_def C)
  · rw [chart_def, sin_two_mul_arctan]
    ring

/-- The values of the chart are positive. -/
theorem chart_pos (C z : ℝ) : 0 < chart C z := by
  rw [chart_def]
  positivity

/-- The values of the chart are less than `π`. -/
theorem chart_lt_pi (C z : ℝ) : chart C z < π := by
  rw [chart_def]
  linarith [arctan_lt_pi_div_two (exp (z - C))]

/-- The chart is at most `π / 2` exactly for `z ≤ C`. -/
theorem chart_le_pi_div_two_iff {C z : ℝ} : chart C z ≤ π / 2 ↔ z ≤ C := by
  have h := arctan_strictMono.le_iff_le (a := exp (z - C)) (b := 1)
  rw [arctan_one, exp_le_one_iff, sub_nonpos] at h
  rw [← h, chart_def]
  constructor <;> intro h <;> linarith

/-- **The arcsin–sech branch.** For `z ≤ C` the chart is `arcsin (1 / cosh (z - C))`. -/
theorem chart_eq_arcsin {C z : ℝ} (h : z ≤ C) : chart C z = arcsin (cosh (z - C))⁻¹ := by
  rw [← sin_chart, arcsin_sin (by linarith [chart_pos C z, pi_pos]) (chart_le_pi_div_two_iff.2 h)]

/-- The drift `1 - ½ f' ∘ g` of the equation in the chart, for `f = sin`. -/
theorem drift_chart (C z : ℝ) : 1 - deriv sin (chart C z) / 2 = 1 - tanh (C - z) / 2 := by
  rw [Real.deriv_sin, cos_chart]

/-- The drift in the arcsin–sech chart is not constant near any point, hence on no nonempty open
interval. -/
theorem not_eventually_drift_eq (C z : ℝ) :
    ¬∀ᶠ y in 𝓝 z, 1 - deriv sin (chart C y) / 2 = 1 - deriv sin (chart C z) / 2 := by
  intro h
  obtain ⟨y, hy, hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {z}ᶜ ∈ 𝓝[≠] z)).exists
  simp only [drift_chart] at hy
  exact hne (by simpa using tanh_injective (by linarith : tanh (C - y) = tanh (C - z)))

/-- **No solution of the coefficient equations for the sine.** On a nonempty open region of the
plane, no function `h (x, a)` satisfies the coefficient equations for a solution `Z = h(X, [X])` of
the equation in the arcsin–sech chart. No regularity of `h` is assumed. -/
theorem not_forall_satisfiesCoefficientEquationsAt (C : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ℝ × ℝ → ℝ) :
    ¬∀ q ∈ U, SatisfiesCoefficientEquationsAt (fun z ↦ 1 - deriv sin (chart C z) / 2) h q := by
  intro hh
  obtain ⟨p, hp⟩ := hne
  exact not_eventually_drift_eq C (h p)
    (SatisfiesCoefficientEquationsAt.eventually_drift_eq (eventually_of_mem (hU.mem_nhds hp) hh))

/-- **The explicit solution for the identity.** In the chart `exp` of `f y = y`, the function
`z₀ + x + a / 2` of the centred driver and its bracket satisfies the coefficient equations
everywhere. Its value at `(0, 0)` is the initial value `z₀`. -/
theorem satisfiesCoefficientEquationsAt_affine_expChart (z₀ : ℝ) (q : ℝ × ℝ) :
    SatisfiesCoefficientEquationsAt (fun z ↦ 1 - deriv id (exp z) / 2)
      (fun r ↦ z₀ + r.1 + r.2 / 2) q := by
  convert satisfiesCoefficientEquationsAt_affine (b := fun z ↦ 1 - deriv id (exp z) / 2) (p := 0)
    (q := q) (z := z₀) (β := 1 / 2) (by rw [deriv_id]; norm_num) using 2 with r
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  ring

end TauCeti.Examples.ArcsinSech
