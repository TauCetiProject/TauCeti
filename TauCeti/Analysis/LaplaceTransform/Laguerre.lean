/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# The Laplace transform of the Laguerre polynomials

For `Re s > 0`, the Laplace transform of the Laguerre polynomial `Lₙ = Lₙ^{(0)}` is
`(s - 1)ⁿ / s^{n+1}`. The proof expands `Lₙ(t) = ∑_{m ≤ n} C(n, m) (-t)^{n-m} / (n - m)!`
(`Polynomial.eval_laguerre_natCast_sub`), transforms the powers with `TauCeti.hasLaplace_pow`,
and sums with the binomial theorem.

The statement and the route are adapted from B. Braams, `lean-SFIT`, `SFIT/Laplace/Pairs.lean`
(<https://github.com/bjbraams/lean-SFIT>), there for the real Laguerre polynomials. References:
F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer, 1973, 11.40, p. 109;
G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer,
1974, table, p. 319, no. 25.

## Main results

* `TauCeti.hasLaplace_laguerre`: `𝓛 [Lₙ] (s) = (s - 1)ⁿ / s^{n+1}` for `Re s > 0`.
-/

public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

/-- **The Laguerre pair**: for `Re s > 0`, the Laplace transform of the Laguerre polynomial
`t ↦ Lₙ(t) = Lₙ^{(0)}(t)` is `(s - 1)ⁿ / s^{n+1}`. -/
theorem hasLaplace_laguerre (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (laguerre (0 : ℂ) n).eval (t : ℂ)) s
      ((s - 1) ^ n / s ^ (n + 1)) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have h := hasLaplace_sum (u := range (n + 1)) fun m _ ↦
    (hasLaplace_pow (n - m) hs).const_smul ((n.choose m : ℂ) * (-1) ^ (n - m) / (n - m)!)
  convert h using 1
  · funext t
    have hL := eval_laguerre_natCast_sub n n (t : ℂ)
    rw [sub_self, min_self] at hL
    rw [hL]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, neg_pow]
    ring
  · rw [sub_eq_add_neg, add_pow, sum_div]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmn : n + 1 = m + (n - m + 1) := by
      have := mem_range.1 hm
      omega
    have hf : ((n - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [smul_eq_mul, hmn, pow_add]
    field_simp

end TauCeti
