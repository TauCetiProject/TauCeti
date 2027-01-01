/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial cases of the regularized Kummer function

If an upper parameter of the regularized hypergeometric function `Complex.regularizedHGFun a b`
is a nonpositive integer `-n`, the series terminates and the function is a polynomial of degree
at most `n` (`Complex.regularizedHGFun_eq_sum_range_of_neg_natCast_mem` and
`Complex.exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem`, the latter applying to
`𝐌(-n, b, ·)` with `Multiset.mem_singleton_self`). For Olver's regularized
Kummer function `𝐌(a, b, z)` this gives, for every natural `n` and every
complex `b`, including the nonpositive integers,
`𝐌(-n, b, z) = ∑_{k ≤ n} (-n)_k z^k / (k! Γ(b + k))`
([DLMF 13.2.3](https://dlmf.nist.gov/13.2#E3) and the paragraph following 13.2.5). In particular
`𝐌(-1, b, z) = Γ(b)⁻¹ - z Γ(b + 1)⁻¹`, which `simp` reduces to `-z` at `b = 0`.

With Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)` these polynomials are the generalized
Laguerre polynomials: `Lₙ^{(α)}(z) = (α + 1)ₙ / n! · M(-n, α + 1, z)` for `α + 1` outside the
nonpositive integers ([DLMF 13.6.19](https://dlmf.nist.gov/13.6#E19)). At `α + 1 = -m` the
factor `Γ(α + 1)` vanishes in Mathlib, while `Lₙ^{(α)}` has exact degree `n`, so the hypothesis
cannot be dropped.

## Main results

* `Complex.regularizedHGFun_singleton_neg_natCast` — the Kummer case DLMF 13.2.3 with `a = -n`.
* `Complex.regularizedHGFun_singleton_neg_one` — `𝐌(-1, b, z) = Γ(b)⁻¹ - z Γ(b + 1)⁻¹`.
* `Complex.regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum` — the pole-free
  binomial expansion, with the common factor `Γ(b + m)⁻¹`.
* `Complex.ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast` —
  `(b)ₘ Γ(b) 𝐌(-m, b, z) = ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-z)^s` for `b` outside the
  nonpositive integers, the Kummer side of DLMF 13.2.7.
* `Complex.regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_eval_laguerre` —
  the terminating regularized Kummer function in terms of Laguerre polynomials for every parameter.
* `Complex.eval_laguerre_eq_regularizedHGFun` — the Laguerre polynomials as Kummer functions
  (DLMF 13.6.19).

The binomial expansion follows `neg_nat_sum_eq` in
`DLMF/Confluent/BasicProperties/Continuity.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), adapted to the regularized Kummer function.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Complex

/-- **DLMF 13.2.3** for `a = -n`: for every natural `n` and every complex `b`,
`𝐌(-n, b, z) = ∑_{k ≤ n} (-n)_k z^k / (k! Γ(b + k))`. -/
theorem regularizedHGFun_singleton_neg_natCast (b z : ℂ) (n : ℕ) :
    regularizedHGFun {-(n : ℂ)} {b} z =
      ∑ k ∈ range (n + 1), (ascPochhammer ℂ k).eval (-(n : ℂ)) * z ^ k /
        (k ! * Gamma (b + k)) := by
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem (Multiset.mem_singleton_self _) z]
  exact sum_congr rfl fun k _ => by rw [regularizedHGFunCoeff_singleton, div_mul_eq_mul_div₀]

/-- `𝐌(-1, b, z) = Γ(b)⁻¹ - z Γ(b + 1)⁻¹` for every complex `b`. -/
@[simp]
theorem regularizedHGFun_singleton_neg_one (b z : ℂ) :
    regularizedHGFun {-1} {b} z = (Gamma b)⁻¹ - z * (Gamma (b + 1))⁻¹ := by
  simpa [sum_range_succ, sub_eq_add_neg, div_eq_mul_inv] using
    regularizedHGFun_singleton_neg_natCast b z 1

/-- A pole-free binomial expansion of the terminating regularized Kummer function:
`𝐌(-m, b, z) = Γ(b + m)⁻¹ ∑_{s ≤ m} C(m, s) (b + s)_{m-s} (-z)^s` for every complex `b`. -/
theorem regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum (b z : ℂ) (m : ℕ) :
    regularizedHGFun {-(m : ℂ)} {b} z = (Gamma (b + m))⁻¹ *
      ∑ s ∈ range (m + 1), (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) *
        (-z) ^ s := by
  rw [regularizedHGFun_singleton_neg_natCast, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hs)
  have hG := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (b + s) (m - s)
  -- Combine the two shifts to match the common Gamma factor `Γ(b + m)⁻¹`.
  rw [show b + s + ((m - s : ℕ) : ℂ) = b + m by
    push_cast [Nat.cast_sub hsm]
    ring] at hG
  rw [div_eq_mul_inv, mul_inv_rev, hG, TauCeti.ascPochhammer_eval_neg_natCast, neg_pow z]
  have hs0 : (s ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  field_simp

/-- The Kummer side of **DLMF 13.2.7**: for `b` outside the nonpositive integers,
`(b)ₘ Γ(b) 𝐌(-m, b, z) = ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-z)^s`, that is `(b)ₘ M(-m, b, z)` with
Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. At `b = -j` the left side is `0` through
`Γ(b) = 0`, while the right side is not `0` in general (it is `-z` at `m = 1`, `b = 0`). -/
theorem ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ -k) (m : ℕ) (z : ℂ) :
    (ascPochhammer ℂ m).eval b * (Gamma b * regularizedHGFun {-(m : ℂ)} {b} z) =
      ∑ s ∈ range (m + 1), (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) *
        (-z) ^ s := by
  have hG := Gamma_add_natCast_eq_ascPochhammer_eval_mul hb m
  have hGm : Gamma (b + m) ≠ 0 := Gamma_ne_zero fun k hk => hb (k + m) (by
    push_cast
    linear_combination hk)
  rw [regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum]
  rw [← mul_assoc, ← hG, ← mul_assoc, mul_inv_cancel₀ hGm, one_mul]

/-- The terminating regularized Kummer function satisfies
`𝐌(-n, α + 1, z) = Γ(α + 1 + n)⁻¹ n! Lₙ^{(α)}(z)` even when `α + 1` is a nonpositive integer. -/
theorem regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_eval_laguerre (α z : ℂ) (n : ℕ) :
    regularizedHGFun {-(n : ℂ)} {α + 1} z =
      (Gamma (α + 1 + n))⁻¹ * (n ! * (laguerre α n).eval z) := by
  rw [regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum, factorial_mul_eval_laguerre]

/-- **The Laguerre polynomials as Kummer functions** (DLMF 13.6.19): for `α + 1` outside the
nonpositive integers, `Lₙ^{(α)}(z) = (α + 1)ₙ / n! · Γ(α + 1) 𝐌(-n, α + 1, z)`, that is
`(α + 1)ₙ / n! · M(-n, α + 1, z)` with Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. -/
theorem eval_laguerre_eq_regularizedHGFun {α : ℂ} (hα : ∀ m : ℕ, α + 1 ≠ -m) (n : ℕ) (z : ℂ) :
    (laguerre α n).eval z = (ascPochhammer ℂ n).eval (α + 1) / n ! *
      (Gamma (α + 1) * regularizedHGFun {-(n : ℂ)} {α + 1} z) := by
  have hΓ := Gamma_ne_zero (TauCeti.add_natCast_ne_neg_natCast hα n)
  rw [regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_eval_laguerre,
    div_mul_eq_mul_div, ← mul_assoc, ← Gamma_add_natCast_eq_ascPochhammer_eval_mul hα,
    mul_inv_cancel_left₀ hΓ, mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]

end Complex
