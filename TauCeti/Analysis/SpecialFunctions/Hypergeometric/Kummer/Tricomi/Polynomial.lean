/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Polynomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial cases of Tricomi's function

If `a = -m` is a nonpositive integer, Tricomi's function is a polynomial of degree `m`
(DLMF 13.2.7): for every complex `b`,

`U(-m, b, z) = (-1)ᵐ ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-z)^s`,

and for `b` outside the nonpositive integers this is `(-1)ᵐ (b)ₘ M(-m, b, z)`, with Kummer's
function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. In particular `U(-1, b, z) = z - b`. If instead
`a - b + 1 = -n`, then `U` is `z^{-a}` times a polynomial in `z⁻¹` (DLMF 13.2.8): for every complex
`a`,

`U(a, a + n + 1, z) = z^{-a} ∑_{s ≤ n} C(n, s) (a)ₛ z^{-s}`,

and for `1 - a - n` outside the nonpositive integers this is
`(-1)ⁿ (1 - a - n)ₙ z^{-a-n} M(-n, 1 - a - n, z)`.

Off the integers, 13.2.7 follows from the bracket formula of `Complex.kummerULog`, where one of
the two terms of the bracket drops out through `1 / Γ(-m) = 0`, and Kummer's second
transformation `U(a, b, z) = z^{1 - b} U(a - b + 1, 2 - b, z)` follows from the symmetry of the
bracket. Both sides are continuous in the parameter, and so is `Complex.kummerULog`; since the
noninteger parameters are dense, the identities extend to every parameter, which covers the
derivative prescription at integer `b`. 13.2.8 is the second transformation applied to 13.2.7.
All statements are proved on the logarithmic plane, for every `w`, and then on the principal
branch for `z ≠ 0`.

## Main results

* `Complex.kummerULog_neg_natCast_left`, `Complex.kummerU_neg_nat` — DLMF 13.2.7.
* `Complex.kummerULog_neg_natCast_left_congr` — `kummerULog (-m) b w` depends only on `e^w`.
* `Complex.kummerULog_neg_one_left`, `Complex.kummerU_neg_one_left` — `U(-1, b, z) = z - b`.
* `Complex.kummerULog_add_natCast_add_one`, `Complex.kummerU_add_natCast_add_one` — DLMF 13.2.8.
* `Complex.kummerULog_eq_exp_mul_sum`, `Complex.kummerU_eq_cpow_mul_sum` — DLMF 13.6.21: when `a` or
  `a - b + 1` is a nonpositive integer, `U(a, b, z) = z^{-a} ₂F₀(a, a - b + 1; ; -1/z)` with a
  terminating series.
* `Complex.kummerULog_neg_natCast_add_one_eq_laguerre`,
  `Complex.kummerU_neg_natCast_add_one_eq_laguerre` — DLMF 13.6.19: the Laguerre polynomials,
  `U(-n, α + 1, z) = (-1)ⁿ n! Lₙ^{(α)}(z)`.

## References

* NIST Digital Library of Mathematical Functions, 13.2.7, 13.2.8, 13.6.19 and
  13.6.21, <https://dlmf.nist.gov/13.2>, <https://dlmf.nist.gov/13.6>.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (9.10.7), p. 264.

The proofs of 13.2.7 and 13.2.8 follow `neg_nat_sum_eq`, `kummerU_neg_nat_sum`,
`kummerU_neg_nat` and `kummerU_shift_nat_sum` in
`DLMF/Confluent/BasicProperties/Continuity.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), adapted to the logarithmic-plane definition of
`Complex.kummerULog`.
-/

public section

noncomputable section

open Finset Set
open scoped Nat Real

namespace Complex

/-- **DLMF 13.2.7** on the logarithmic plane: for every natural `m` and all complex `b` and `w`,
`U(-m, b, e^w) = (-1)ᵐ ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-e^w)^s`. -/
theorem kummerULog_neg_natCast_left (m : ℕ) (b w : ℂ) :
    kummerULog (-m) b w = (-1) ^ m * ∑ s ∈ range (m + 1),
      (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) * (-exp w) ^ s := by
  have hU : Continuous fun c => kummerULog (-m) c w := by fun_prop
  have hP : Continuous fun c : ℂ => (-1) ^ m * ∑ s ∈ range (m + 1),
      (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (c + s) * (-exp w) ^ s := by
    fun_prop
  -- both sides are continuous in `b`, and they agree on the dense set of noninteger `b`
  refine congrFun (hU.ext_on dense_integerComplement hP ?_) b
  intro c hc
  beta_reduce
  have hc' : ∀ n : ℤ, c ≠ n := fun n hn => mem_integerComplement_iff.mp hc ⟨n, hn.symm⟩
  -- off the integers, `U(-m, c, e^w) = (-1)ᵐ (c)ₘ Γ(c) 𝐌(-m, c, e^w)`, since `1 / Γ(-m) = 0`
  have hΓ : Gamma (1 - c) ≠ 0 := Gamma_ne_zero fun k hk => hc' (k + 1) (by
    push_cast
    linear_combination -hk)
  -- `Γ(1 - c - m)⁻¹ = (1 - c - m)ₘ Γ(1 - c)⁻¹` and `(1 - c - m)ₘ = (-1)ᵐ (c)ₘ`
  have hinv := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (-c - m + 1) m
  -- simplify the shifted argument `-c - m + 1 + m` of `Γ` to `1 - c`
  rw [TauCeti.ascPochhammer_eval_neg_sub_add_one, show -c - m + 1 + m = 1 - c by ring] at hinv
  have hM : kummerULog (-m) c w = (-1) ^ m * ((ascPochhammer ℂ m).eval c *
      (Gamma c * regularizedHGFun {-(m : ℂ)} {c} (exp w))) := by
    -- reorder the argument `-m - c + 1` of `Γ` to the form `-c - m + 1` of `hinv`
    rw [kummerULog_eq_div_sin _ hc', kummerUBracket_def, Gamma_neg_nat_eq_zero, div_zero,
      sub_zero, ← Gamma_mul_Gamma_one_sub, show -(m : ℂ) - c + 1 = -c - m + 1 by ring,
      div_eq_mul_inv, hinv]
    field_simp
  rw [hM, ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast
    fun k hk => hc' (-k) (by simpa using hk)]

/-- At a nonpositive integer `a = -m`, `kummerULog (-m) b w` depends only on `e^w`, since
`U(-m, b, ·)` is a polynomial (DLMF 13.2.7). -/
theorem kummerULog_neg_natCast_left_congr (m : ℕ) (b : ℂ) {w w' : ℂ} (h : exp w = exp w') :
    kummerULog (-m) b w = kummerULog (-m) b w' := by
  rw [kummerULog_neg_natCast_left, kummerULog_neg_natCast_left, h]

/-- **DLMF 13.2.7**: for every natural `m`, every complex `b` and `z ≠ 0`,
`U(-m, b, z) = (-1)ᵐ ∑_{s ≤ m} C(m, s) (b + s)_{m - s} (-z)^s`, and for `b` outside the
nonpositive integers this is `(-1)ᵐ (b)ₘ M(-m, b, z)` with `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. At
`z = 0` the principal branch takes the junk value `U(-m, b, 1)`. -/
theorem kummerU_neg_nat (m : ℕ) (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU (-m) b z =
        (-1 : ℂ) ^ m * ∑ s ∈ range (m + 1),
          (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) * (-z) ^ s ∧
      ((∀ n : ℕ, b ≠ -n) →
        kummerU (-m) b z = (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b *
          (Gamma b * regularizedHGFun {-(m : ℂ)} {b} z)) := by
  have h : kummerU (-m) b z = (-1 : ℂ) ^ m * ∑ s ∈ range (m + 1),
      (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) * (-z) ^ s := by
    rw [kummerU_def, kummerULog_neg_natCast_left, exp_log hz]
  refine ⟨h, fun hb => ?_⟩
  rw [h, mul_assoc, ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast hb]

/-- `U(-1, b, e^w) = e^w - b` for all complex `b` and `w` (DLMF 13.2.7 at `m = 1`). -/
@[simp]
theorem kummerULog_neg_one_left (b w : ℂ) : kummerULog (-1) b w = exp w - b := by
  suffices h : kummerULog (-1) b w = -(b + -exp w) by
    rw [h]
    ring
  simpa [sum_range_succ] using kummerULog_neg_natCast_left 1 b w

/-- `U(-1, b, z) = z - b` for every complex `b` and `z ≠ 0` (DLMF 13.2.7 at `m = 1`). -/
@[simp]
theorem kummerU_neg_one_left (b : ℂ) {z : ℂ} (hz : z ≠ 0) : kummerU (-1) b z = z - b := by
  rw [kummerU_def, kummerULog_neg_one_left, exp_log hz]

/-- The case `a - b + 1 = -n` of Kummer's second transformation (DLMF 13.2.40) on the
logarithmic plane: `U(a, a + n + 1, e^w) = e^{-(a + n) w} U(-n, 1 - a - n, e^w)` for every
natural `n` and all complex `a` and `w`. -/
private theorem kummerULog_add_natCast_add_one_eq_exp_mul_kummerULog (n : ℕ) (a w : ℂ) :
    kummerULog a (a + n + 1) w = exp (-(a + n) * w) * kummerULog (-n) (1 - a - n) w := by
  rw [kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub]
  congr 2 <;> ring

/-- **DLMF 13.2.8** on the logarithmic plane: for every natural `n` and all complex `a` and `w`,
`U(a, a + n + 1, e^w) = e^{-a w} ∑_{s ≤ n} C(n, s) (a)ₛ e^{-s w}`. -/
theorem kummerULog_add_natCast_add_one (n : ℕ) (a w : ℂ) :
    kummerULog a (a + n + 1) w = exp (-a * w) * ∑ s ∈ range (n + 1),
      (n.choose s : ℂ) * (ascPochhammer ℂ s).eval a / exp w ^ s := by
  rw [kummerULog_add_natCast_add_one_eq_exp_mul_kummerULog, kummerULog_neg_natCast_left,
    ← sum_range_reflect, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
  -- the term of index `n - s` is the term of index `s` of the reversed sum; the `show` steps
  -- put the reflected index and the shifted Pochhammer argument in the form of the lemmas
  rw [show n + 1 - 1 - s = n - s by omega, Nat.choose_symm hsn, Nat.sub_sub_self hsn,
    show 1 - a - n + ((n - s : ℕ) : ℂ) = -a - s + 1 by push_cast [Nat.cast_sub hsn]; ring,
    TauCeti.ascPochhammer_eval_neg_sub_add_one]
  have he : exp (-(a + n) * w) * exp w ^ (n - s) = exp (-a * w) / exp w ^ s := by
    rw [eq_div_iff (pow_ne_zero _ (exp_ne_zero w)), mul_assoc, ← pow_add, Nat.sub_add_cancel hsn,
      -- the exponents add up to `-a w`
      ← exp_natCast_mul, ← exp_add, show -(a + n) * w + n * w = -a * w by ring]
  have hsign : (-1 : ℂ) ^ n * (-1) ^ s * (-1) ^ (n - s) = 1 := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hsn, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [neg_pow (exp w)]
  linear_combination ((-1) ^ n * (-1) ^ s * (-1) ^ (n - s) * (n.choose s : ℂ) *
      (ascPochhammer ℂ s).eval a) * he +
    ((n.choose s : ℂ) * (ascPochhammer ℂ s).eval a * (exp (-a * w) / exp w ^ s)) * hsign

/-- **DLMF 13.2.8**: for every natural `n`, every complex `a` and `z ≠ 0`,
`U(a, a + n + 1, z) = z^{-a} ∑_{s ≤ n} C(n, s) (a)ₛ z^{-s}`, and for `1 - a - n` outside the
nonpositive integers this is `(-1)ⁿ (1 - a - n)ₙ z^{-a-n} M(-n, 1 - a - n, z)` with
`M(a, b, z) = Γ(b) 𝐌(a, b, z)`. -/
theorem kummerU_add_natCast_add_one (n : ℕ) (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU a (a + n + 1) z = z ^ (-a) * ∑ s ∈ range (n + 1),
        (n.choose s : ℂ) * (ascPochhammer ℂ s).eval a / z ^ s ∧
      ((∀ k : ℕ, 1 - a - n ≠ -k) →
        kummerU a (a + n + 1) z = (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a - n) *
          z ^ (-a - n) * (Gamma (1 - a - n) * regularizedHGFun {-(n : ℂ)} {1 - a - n} z)) := by
  refine ⟨?_, fun hb => ?_⟩
  · rw [kummerU_def, kummerULog_add_natCast_add_one, exp_log hz, cpow_def_of_ne_zero hz,
      mul_comm (log z)]
  · rw [kummerU_def, kummerULog_add_natCast_add_one_eq_exp_mul_kummerULog, ← kummerU_def,
      ((kummerU_neg_nat n _ hz).2 hb), cpow_def_of_ne_zero hz,
      -- match the exponent `log z * (-a - n)` of `cpow_def_of_ne_zero` with `-(a + n) * log z`
      show log z * (-a - n) = -(a + n) * log z by ring]
    ring

/-- **Terminating forms of `U`** (DLMF 13.6.21) on the logarithmic plane: if `a` or `a - b + 1` is
`-n` for a natural number `n`, then
`U(a, b, e^w) = e^{-a w} ∑_{k ≤ n} (a)ₖ (a - b + 1)ₖ / k! (-e^w)^{-k}`, which is
`e^{-a w} ₂F₀(a, a - b + 1; ; -e^{-w})` with a terminating series. -/
theorem kummerULog_eq_exp_mul_sum {a b : ℂ} {n : ℕ} (h : a = -n ∨ a - b + 1 = -n) (w : ℂ) :
    kummerULog a b w = exp (-a * w) * ∑ k ∈ range (n + 1),
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) / k ! *
        ((-exp w) ^ k)⁻¹ := by
  -- the case `a - b + 1 = -n` is DLMF 13.2.8
  have key (a : ℂ) : kummerULog a (a + n + 1) w = exp (-a * w) * ∑ k ∈ range (n + 1),
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (-(n : ℂ)) / k ! *
        ((-exp w) ^ k)⁻¹ := by
    rw [kummerULog_add_natCast_add_one]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have hs : ((-1 : ℂ) ^ k) * ((-1) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (by simp)
    have hk : (k ! : ℂ) ≠ 0 := mod_cast k.factorial_ne_zero
    rw [TauCeti.ascPochhammer_eval_neg_natCast, neg_pow (exp w), mul_inv,
      div_eq_mul_inv _ (k ! : ℂ)]
    linear_combination (-(ascPochhammer ℂ k).eval a * n.choose k * (exp w ^ k)⁻¹) * hs -
      (ascPochhammer ℂ k).eval a * ((-1) ^ k * ((-1) ^ k)⁻¹) * n.choose k * (exp w ^ k)⁻¹ *
        mul_inv_cancel₀ hk
  rcases h with rfl | h
  · -- Kummer's second transformation exchanges the two upper parameters
    have hb : 2 - b = -(n : ℂ) - b + 1 + n + 1 := by ring
    rw [kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub, hb, key, ← mul_assoc, ← exp_add]
    congr 1
    · ring_nf
    · exact sum_congr rfl fun k _ => by ring
  · rw [h, ← key, show a + n + 1 = b by linear_combination h]

/-- **Terminating forms of `U`** (DLMF 13.6.21): if `a` or `a - b + 1` is `-n` for a natural
number `n`, then for `z ≠ 0`, `U(a, b, z) = z^{-a} ∑_{k ≤ n} (a)ₖ (a - b + 1)ₖ / k! (-z)^{-k}`,
which is `z^{-a} ₂F₀(a, a - b + 1; ; -1/z)` with a terminating series. -/
theorem kummerU_eq_cpow_mul_sum {a b : ℂ} {n : ℕ} (h : a = -n ∨ a - b + 1 = -n) {z : ℂ}
    (hz : z ≠ 0) :
    kummerU a b z = z ^ (-a) * ∑ k ∈ range (n + 1),
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) / k ! *
        ((-z) ^ k)⁻¹ := by
  rw [kummerU_def, kummerULog_eq_exp_mul_sum h, exp_log hz, cpow_def_of_ne_zero hz,
    mul_comm (log z)]

/-- **The Laguerre polynomials as Tricomi functions** (DLMF 13.6.19) on the logarithmic plane:
`U(-n, α + 1, e^w) = (-1)ⁿ n! Lₙ^{(α)}(e^w)` for all complex `α` and `w`. -/
theorem kummerULog_neg_natCast_add_one_eq_laguerre (n : ℕ) (α w : ℂ) :
    kummerULog (-n) (α + 1) w = (-1) ^ n * n ! * (Polynomial.laguerre α n).eval (exp w) := by
  rw [kummerULog_neg_natCast_left, mul_assoc, Polynomial.factorial_mul_eval_laguerre]

/-- **The Laguerre polynomials as Tricomi functions** (DLMF 13.6.19):
`U(-n, α + 1, z) = (-1)ⁿ n! Lₙ^{(α)}(z)` for every complex `α` and `z ≠ 0`. -/
theorem kummerU_neg_natCast_add_one_eq_laguerre (n : ℕ) (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU (-n) (α + 1) z = (-1) ^ n * n ! * (Polynomial.laguerre α n).eval z := by
  rw [kummerU_def, kummerULog_neg_natCast_add_one_eq_laguerre, exp_log hz]

end Complex
