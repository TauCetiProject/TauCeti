/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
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
* `Complex.ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_neg_natCast` —
  `(b)ₘ Γ(b) 𝐌(-m, b, z) = ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-z)^s` for `b` outside the
  nonpositive integers, the Kummer side of DLMF 13.2.7.
* `Complex.eval_laguerre_eq_regularizedHGFun` — the Laguerre polynomials as Kummer functions
  (DLMF 13.6.19).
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

/-- The Kummer side of **DLMF 13.2.7**: for `b` outside the nonpositive integers,
`(b)ₘ Γ(b) 𝐌(-m, b, z) = ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-z)^s`, that is `(b)ₘ M(-m, b, z)` with
Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. At `b = -j` the left side is `0` through
`Γ(b) = 0`, while the right side is not `0` in general (it is `-z` at `m = 1`, `b = 0`). -/
theorem ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_neg_natCast {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ -k) (m : ℕ) (z : ℂ) :
    (ascPochhammer ℂ m).eval b * (Gamma b * regularizedHGFun {-(m : ℂ)} {b} z) =
      ∑ s ∈ range (m + 1), (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) *
        (-z) ^ s := by
  rw [regularizedHGFun_singleton_neg_natCast, mul_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hs)
  -- `Γ(b + s) = (b)ₛ Γ(b)`, `(b)ₘ = (b)ₛ (b + s)ₘ₋ₛ` and `(-m)ₛ = (-1)ˢ s! C(m, s)`
  have hG := Gamma_add_natCast_eq_ascPochhammer_eval_mul hb s
  have hP := TauCeti.ascPochhammer_add_eval b s (m - s)
  rw [Nat.add_sub_cancel' hsm] at hP
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero hb
  have hGs : Gamma (b + s) ≠ 0 := Gamma_ne_zero fun k hk => hb (k + s) (by
    push_cast
    linear_combination hk)
  have hs0 : (ascPochhammer ℂ s).eval b ≠ 0 := left_ne_zero_of_mul (hG ▸ hGs)
  have := Nat.factorial_ne_zero s
  rw [hG, hP, TauCeti.ascPochhammer_eval_neg_natCast, neg_pow z]
  field_simp

/-- **The Laguerre polynomials as Kummer functions** (DLMF 13.6.19): for `α + 1` outside the
nonpositive integers, `Lₙ^{(α)}(z) = (α + 1)ₙ / n! · Γ(α + 1) 𝐌(-n, α + 1, z)`, that is
`(α + 1)ₙ / n! · M(-n, α + 1, z)` with Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. -/
theorem eval_laguerre_eq_regularizedHGFun {α : ℂ} (hα : ∀ m : ℕ, α + 1 ≠ -m) (n : ℕ) (z : ℂ) :
    (laguerre α n).eval z = (ascPochhammer ℂ n).eval (α + 1) / n ! *
      (Gamma (α + 1) * regularizedHGFun {-(n : ℂ)} {α + 1} z) := by
  have hΓ : Gamma (α + 1) ≠ 0 := Gamma_ne_zero hα
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_laguerre_le α n)),
    regularizedHGFun_singleton_neg_natCast, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  -- `Γ(α + 1 + k) = Γ(α + 1) (α + 1)ₖ` and `(α + 1)ₙ = (α + 1)ₖ (α + k + 1)ₙ₋ₖ`
  have hG : Gamma (α + 1 + k) = Gamma (α + 1) * (ascPochhammer ℂ k).eval (α + 1) := by
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hα, mul_comm]
  have hP : (ascPochhammer ℂ n).eval (α + 1) =
      (ascPochhammer ℂ k).eval (α + 1) * (ascPochhammer ℂ (n - k)).eval (α + k + 1) := by
    rw [← Nat.add_sub_cancel' hkn, ← ascPochhammer_mul, eval_mul, eval_comp,
      Nat.add_sub_cancel' hkn]
    simp [add_right_comm]
  have hGk : Gamma (α + 1 + k) ≠ 0 := Gamma_ne_zero fun m hm => hα (m + k) (by
    push_cast
    linear_combination hm)
  have hk0 : (ascPochhammer ℂ k).eval (α + 1) ≠ 0 := right_ne_zero_of_mul (hG ▸ hGk)
  -- `(-n)ₖ (n - k)! = (-1)ᵏ n!`
  have hN : (ascPochhammer ℂ k).eval (-(n : ℂ)) * (n - k)! = (-1) ^ k * n ! := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial, mul_assoc,
      ← Nat.cast_mul, mul_comm (n.descFactorial k), Nat.factorial_mul_descFactorial hkn]
  rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ hkn, hG, hP]
  have := Nat.factorial_ne_zero n
  have := Nat.factorial_ne_zero (n - k)
  have := Nat.factorial_ne_zero k
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
  field_simp
  linear_combination -(z ^ k * (ascPochhammer ℂ (n - k)).eval (α + k + 1)) * hN

end Complex
