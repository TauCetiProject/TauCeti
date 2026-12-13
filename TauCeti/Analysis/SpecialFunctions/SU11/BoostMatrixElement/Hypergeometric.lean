/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The `tanh²` hypergeometric form of `𝔓^τ_{mn}(cosh t)` with a Pochhammer prefactor

For `τ ∈ ℂ`, real `n`, `m = n + k` with `k ∈ ℕ`, and real `t`, the matrix element
`𝔓^τ_{mn}(cosh t)` of the boosts of `SU(1,1)` (`TauCeti.SU11.boostMatrixElement`) is
`(τ − m + 1)_k / k! · cosh^{2τ}(t/2) tanh^k(t/2) F(−τ − n, −τ + m; k + 1; tanh²(t/2))`
(Vilenkin–Klimyk, §6.5.3 (1)–(3)), where `(x)_k` is the Pochhammer polynomial
`(x)(x + 1) ⋯ (x + k − 1)` (`ascPochhammer`) and `F` is the Gauss series
`ordinaryHypergeometric`, evaluated inside its disc of convergence since `tanh²(t/2) < 1`. The
Pochhammer factor `(τ − m + 1)_k = (τ − m + 1) ⋯ (τ − n)` replaces the quotient
`Γ(τ − n + 1) / Γ(τ − m + 1)` of the source, so the identity holds for every `τ`, including the
poles of that quotient.

## Main results

* `TauCeti.SU11.boostMatrixElement_eq_hypergeometric`: the `tanh²` form with the Pochhammer
  prefactor.

## Implementation notes

The identity is a rearrangement of
`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`, whose prefactor is
`Ring.multichoose (−(τ − n)) k (−tanh(t/2))^k`: the rising factorial of `−(τ − n)` is `(−1)^k` times
the falling factorial of `τ − n`, which is the rising factorial of `τ − n − k + 1`, and the Gauss
series is symmetric in its upper parameters.

The statement follows `SFVK/SU11/MatrixElementSpecialFunctions.lean` of B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>).

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.3 (1)–(3), p. 313.
-/

public section

noncomputable section

open Complex

namespace TauCeti.SU11

/-- **The `tanh²` form** (Vilenkin–Klimyk, §6.5.3 (1)–(3)). For `τ ∈ ℂ`, real `n`, `m = n + k`
with `k ∈ ℕ`, and real `t`,
`𝔓^τ_{mn}(cosh t) = (τ − m + 1)_k / k! · cosh^{2τ}(t/2) tanh^k(t/2)
F(−τ − n, −τ + m; k + 1; tanh²(t/2))`, with the Pochhammer polynomial `(x)_k` and the Gauss
series `F`, which converges since `tanh²(t/2) < 1`. -/
theorem boostMatrixElement_eq_hypergeometric (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) / (k.factorial : ℂ) *
        (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * (Real.tanh (t / 2) : ℂ) ^ k *
        ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ)) ((k : ℂ) + 1)
          ((Real.tanh (t / 2) : ℂ) ^ 2) := by
  -- the rising factorial of `-(τ - n)` is `(-1)^k` times that of `τ - n - k + 1`
  have hpoch : (ascPochhammer ℂ k).eval (-(τ - n)) =
      (-1) ^ k * (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
    congr 2
    push_cast
    ring
  have hF : ordinaryHypergeometric (-(τ - n) + k) (-(τ + n)) ((k : ℂ) + 1)
      ((Real.tanh (t / 2) : ℂ) ^ 2) = ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ))
        ((k : ℂ) + 1) ((Real.tanh (t / 2) : ℂ) ^ 2) := by
    rw [ordinaryHypergeometric_symm]
    congr 1 <;> push_cast <;> ring
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, hpoch, hF, neg_pow]
  linear_combination (Real.cosh (t / 2) : ℂ) ^ (2 * τ) * (k.factorial : ℂ)⁻¹ *
    (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) * (Real.tanh (t / 2) : ℂ) ^ k *
    ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ)) ((k : ℂ) + 1)
      ((Real.tanh (t / 2) : ℂ) ^ 2) * hsign

end TauCeti.SU11
