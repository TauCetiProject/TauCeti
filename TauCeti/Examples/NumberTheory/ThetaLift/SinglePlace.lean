/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.LegendreSymbol.NegOne
import TauCeti.NumberTheory.ThetaLift.Direction.PredictedDivisibility.SinglePlace

/-!
# The sign of the partner for a height-one column

This example models the signed multiplication in `New.Parameters.partner` from
`src/New/Derivatives/FormalGroup/ThetaProducts.lean` in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` on labels
in `ZMod q`. Under
`legendreSym d p = -1` and `p ≡ -1` modulo `q`, the signed partner fixes the occupied label
at each odd exponent, while omitting the minus sign sends it to `-t`.
-/

open TauCeti TauCeti.ComplexMultiplication

/-- For one column in block `none` at `t` alone, if `legendreSym d p = -1`, `p ≡ -1` modulo
`q` and `-t ≠ t`, the signed prediction is zero and the unsigned prediction is `γ_p > 0`. -/
example {d p q : ℕ} [Fact d.Prime] [NeZero q] (hp : legendreSym d p = -1)
    (hq : (p : ZMod q) = -1) (t : ZMod q) (ht : -t ≠ t) :
    let a : ZMod q → Option Empty → ℕ := Pi.single t (fun i ↦ i.elim 1 fun _ ↦ 0)
    predictedDivisibility d p Empty.elim a (fun e u ↦ -(p : ZMod q) ^ e * u) = 0 ∧
      predictedDivisibility d p Empty.elim a (fun e u ↦ (p : ZMod q) ^ e * u) =
        gammaPrime d p ∧ 0 < gammaPrime d p := by
  have hpd := ne_of_legendreSym_eq_neg_one hp
  refine ⟨predictedDivisibility_single_none_neg_pow_mul_eq_zero _ _ _ hpd hq, ?_, ?_⟩
  · simpa using predictedDivisibility_single_none_pow_mul_eq_mul_gammaPrime Empty.elim 1 t
      hpd hq ht
  · have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one hp
    rw [gammaPrime_of_legendreSym_eq_neg_one hp]
    exact div_pos (by linarith) (by nlinarith)
