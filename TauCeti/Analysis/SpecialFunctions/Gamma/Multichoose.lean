/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Binomial

/-!
# Multiset coefficients of real numbers and the Gamma function

For a real number `x` the multiset coefficient `Ring.multichoose x n = x (x + 1) ⋯ (x + n - 1) / n!`
is the coefficient of `zⁿ` in `(1 - z) ^ (-x)`. This file expresses these coefficients by the Gamma
function and gives their growth.

## Main results

* `Real.multichoose_nonneg`: `0 ≤ Ring.multichoose x n` for `0 ≤ x`.
* `Real.multichoose_eq_Gamma_div`: `Ring.multichoose x n = Γ(x + n) / (Γ(x) n!)` off the poles
  of `Γ`.
* `Real.tendsto_multichoose_div_natCast_rpow`: `Ring.multichoose x n / n ^ (x - 1) → 1 / Γ(x)`
  for every real `x`.
-/

public section

open Filter Topology
open scoped Nat

namespace Real

/-- The multiset coefficients of a nonnegative real number are nonnegative. -/
theorem multichoose_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ Ring.multichoose x n :=
  (norm_nonneg _).trans (TauCeti.norm_multichoose_le_of_norm_le (norm_of_nonneg hx).le n)

/-- The multiset coefficients of a real number `x` off the poles of `Γ` are the Gamma quotients
`Γ(x + n) / (Γ(x) n!)`. -/
theorem multichoose_eq_Gamma_div {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) (n : ℕ) :
    Ring.multichoose x n = Gamma (x + n) / (Gamma x * n !) := by
  rw [TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    ← Gamma_add_nat_div_Gamma_eq x hx, inv_mul_eq_div, div_div]

/-- The multiset coefficients of a real number `x`, normalized by `n ^ (x - 1)`, tend to
`1 / Γ(x)`. At the poles of `Γ`, where Mathlib sets `Γ(x) = 0`, the limit is `0`. -/
theorem tendsto_multichoose_div_natCast_rpow (x : ℝ) :
    Tendsto (fun n : ℕ ↦ Ring.multichoose x n / (n : ℝ) ^ (x - 1)) atTop (𝓝 (Gamma x)⁻¹) := by
  have h := Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial x
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv] at h
  refine tendsto_ofReal_iff.1 (h.congr fun n ↦ ?_)
  have hcoeff : ((Ring.multichoose x n : ℝ) : ℂ) = Ring.multichoose (x : ℂ) n :=
    Ring.map_multichoose Complex.ofRealHom x n
  rw [Complex.ofReal_div, hcoeff, Complex.ofReal_cpow n.cast_nonneg,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer]
  push_cast
  rw [inv_mul_eq_div, div_div, mul_comm]

end Real
