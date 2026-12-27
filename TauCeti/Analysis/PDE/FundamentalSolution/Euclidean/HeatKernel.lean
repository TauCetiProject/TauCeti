/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.TimeIntegral

/-!
# The Newtonian kernel is the time integral of the heat kernel

In dimension `n ≥ 3` and away from the origin, the integral of the heat kernel `K_s` over all
times `s > 0` is the normalized Newtonian kernel `TauCeti.newtonianKernel n`. The constant
`Γ(n/2 - 1) / (4 π^(n/2))` of `TauCeti.integral_heatKernel_Ioi_zero` is therefore
`(n (n - 2) ωₙ)⁻¹`, where `ωₙ` is the volume of the unit ball.

## Main results

* `TauCeti.integral_heatKernel_Ioi_zero_eq_newtonianKernel`: `∫_0^∞ K_s(x) ds = Gₙ(x)`.

## References

* L. C. Evans, *Partial Differential Equations*, Sections 2.2 and 2.3.
-/

public section

open MeasureTheory Module Real Set

namespace TauCeti

/-- **The Newtonian kernel is the time integral of the heat kernel.** For `n ≥ 3` and `x` in `ℝⁿ`,
the integral of the heat kernel at `x` over all positive times is the normalized Newtonian kernel at
`x`. For `x = 0` the heat kernel is not integrable, and both sides are zero by convention. -/
theorem integral_heatKernel_Ioi_zero_eq_newtonianKernel {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ s in Ioi 0, heatKernel s x = newtonianKernel n x := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : Gamma ((n : ℝ) / 2 + 1) = n / 2 * ((n / 2 - 1) * Gamma (n / 2 - 1)) := by
    rw [Gamma_add_one (by positivity), ← Gamma_add_one (s := (n : ℝ) / 2 - 1) (by linarith),
      sub_add_cancel]
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [integral_heatKernel_Ioi_zero (by rwa [finrank_euclideanSpace_fin]), newtonianKernel_def,
    volume_real_unitBall, finrank_euclideanSpace_fin, hG]
  congr 1
  field_simp
  ring

end TauCeti
