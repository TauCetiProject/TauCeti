/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Binomial

/-!
# Multiset coefficients of real numbers and the Gamma function

For a real number `x` the multiset coefficient `Ring.multichoose x n = x (x + 1) ⋯ (x + n - 1) / n!`
is the coefficient of `zⁿ` in `(1 - z) ^ (-x)`. This file expresses these coefficients by the Gamma
function and gives their growth.

## Main results

* `Real.multichoose_eq_Gamma_div`: `Ring.multichoose x n = Γ(x + n) / (Γ(x) n!)` off the poles
  of `Γ`.
* `Real.tendsto_multichoose_div_natCast_rpow`: `Ring.multichoose x n / n ^ (x - 1) → 1 / Γ(x)`
  for every real `x`.
-/

public section

open Filter Topology
open scoped Nat

namespace Real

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
  have h := Complex.tendsto_ringChoose_add_sub_one_div_cpow x
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv] at h
  refine tendsto_ofReal_iff.1 (h.congr fun n ↦ ?_)
  have hcoeff : ((Ring.multichoose x n : ℝ) : ℂ) = Ring.multichoose (x : ℂ) n := by
    simpa only [Complex.ofRealHom_eq_coe] using Ring.map_multichoose Complex.ofRealHom x n
  rw [← Ring.multichoose_eq, Complex.ofReal_div, hcoeff, Complex.ofReal_cpow n.cast_nonneg,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]

end Real
