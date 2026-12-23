/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Formal identities specialise on a disc of holomorphy

Let `g` and `h` be complex differentiable on the open disc `Metric.ball c r`, with `g` nowhere
zero there. If a formal power series `F` satisfies `F * T(g) = T(h)`, where `T` is
`TauCeti.taylorSeries` at `c`, then `∑ Fₙ (z - c)ⁿ` converges to `h z / g z` at every point `z` of
the disc (`DifferentiableOn.hasSum_coeff_mul_pow_of_mul_taylorSeries_eq`). No convergence of `F` is
assumed: it is part of the conclusion.

The proof identifies `F` with the Taylor series of `h / g` (Taylor series are multiplicative,
`TauCeti.taylorSeries_mul` and `TauCeti.taylorSeries_inv`, and `T(g)` is invertible since its
constant coefficient `g c` is nonzero), then applies Mathlib's
`Complex.hasSum_taylorSeries_on_ball` to the holomorphic quotient `h / g`.

For instance, `g z = 1 - z`, `h = 1` and `F = ∑ Xⁿ` give `∑ zⁿ = 1 / (1 - z)` on `‖z‖ < 1`.
The nonvanishing of `g` cannot be dropped: the same `F` satisfies `F * T(1 - z) = 1`, but
`∑ zⁿ` diverges on `‖z‖ = 1`.

This contribution was aided by Muse Spark and Codex.
-/

public section

open Metric
open scoped Nat

namespace TauCeti

/-- **Formal identities specialise on a disc of holomorphy.** Let `g` and `h` be complex
differentiable on `ball c r`, with `g` nonzero there. If a formal power series `F` satisfies
`F * T(g) = T(h)`, where `T` is the Taylor series at `c`, then for every `z ∈ ball c r` the series
`∑ Fₙ (z - c)ⁿ` converges to `h z / g z`. -/
theorem _root_.DifferentiableOn.hasSum_coeff_mul_pow_of_mul_taylorSeries_eq
    {g h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hh : DifferentiableOn ℂ h (ball c r))
    (hg0 : ∀ w ∈ ball c r, g w ≠ 0) {F : PowerSeries ℂ}
    (hF : F * taylorSeries g c = taylorSeries h c) {z : ℂ} (hz : z ∈ ball c r) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n F * (z - c) ^ n) (h z / g z) := by
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hz)
  have hga : AnalyticAt ℂ g c := hg.analyticAt (isOpen_ball.mem_nhds hc)
  have hha : AnalyticAt ℂ h c := hh.analyticAt (isOpen_ball.mem_nhds hc)
  have hq : DifferentiableOn ℂ (h / g) (ball c r) := hh.div hg hg0
  have hFq : F = taylorSeries (h / g) c := by
    rw [div_eq_mul_inv, taylorSeries_mul hha (hga.inv (hg0 c hc)),
      taylorSeries_inv hga (hg0 c hc), PowerSeries.eq_mul_inv_iff_mul_eq (by simpa using hg0 c hc)]
    exact hF
  convert Complex.hasSum_taylorSeries_on_ball hq hz using 2 with n
  rw [hFq, (hq.analyticAt (isOpen_ball.mem_nhds hc)).coeff_taylorSeries_eq_iteratedDeriv_div,
    smul_eq_mul, smul_eq_mul]
  ring

end TauCeti
