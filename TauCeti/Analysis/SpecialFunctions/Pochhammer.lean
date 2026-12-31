/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Asymptotics.Expansion.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Norm bounds for Pochhammer polynomials

This file complements `Mathlib.Analysis.SpecialFunctions.Pochhammer` with norm bounds for the
evaluated ascending Pochhammer polynomial `(ascPochhammer R n).eval x = x (x + 1) ⋯ (x + n - 1)`
in a seminormed ring satisfying `‖(1 : R)‖ = 1`. It also bounds the two endpoint factors on a
complex vertical line by the evaluated ascending Pochhammer polynomial, and shows that the rising
factorial `(x + n)ₖ` is asymptotic to `nᵏ` as `n → ∞` and that the functions `zᵏ / (a)ₖ₊₁` form an
asymptotic scale as `a → ∞`, and records that evaluating the complex ascending or descending
polynomial at a real point gives the cast of the real one.
For paired real or complex arguments `a ± μ`, it gives a factorial lower bound when the factors
with indices `1 ≤ j ≤ k` stay uniformly away from zero.

## Main results

* `TauCeti.norm_ascPochhammer_eval_le_of_norm_le`: if `‖x‖ ≤ r`, then
  `‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval r`.
* `TauCeti.norm_ascPochhammer_eval_le`:
  `‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval ‖x‖`.
* `TauCeti.norm_ascPochhammer_eval_le_ascFactorial`: if `‖x‖ ≤ M` for `M : ℕ`, then
  `‖(ascPochhammer R n).eval x‖ ≤ M.ascFactorial n`.
* `TauCeti.norm_ascPochhammer_eval_succ_sub_le`: if `‖a‖ ≤ r` and `‖b‖ ≤ r`, then
  `‖(a)ₙ₊₁ - (b)ₙ₊₁‖ ≤ (n + 1) (r + 1)ₙ ‖a - b‖`.
* `TauCeti.norm_ascPochhammer_eval_le_factorial_mul_pow`: if `‖x‖ ≤ M` for `M : ℕ`, then
  `‖(ascPochhammer R n).eval x‖ ≤ n! (M + n) ^ M`.
* `TauCeti.norm_ascPochhammer_eval_le_pow`: if `‖x + j‖ ≤ M` for all `j < k`, then
  `‖(ascPochhammer R k).eval x‖ ≤ Mᵏ`.
* `TauCeti.norm_ascPochhammer_eval_add_natCast_div_pow_le`: over `ℝ` or `ℂ`, if `m + k ≤ n + 1`,
  then `‖(x + m)ₖ / nᵏ‖ ≤ (‖x‖ + 1)ᵏ`.
* `TauCeti.norm_endpoints_le_norm_ascPochhammer_eval`: the first and last factor norms are
  bounded by the polynomial norm when every intermediate real factor has absolute value at
  least one.
* `TauCeti.pow_le_norm_ascPochhammer_eval`: in a ring with multiplicative norm, if every factor
  `x + k` of `(x)ₙ` has norm at least `d ≥ 0`, then `dⁿ ≤ ‖(ascPochhammer R n).eval x‖`.
* `TauCeti.mul_factorial_le_ascPochhammer_eval`: for real `a ≥ 1`,
  `a (n + 1)! ≤ (ascPochhammer ℝ (n + 1)).eval a`.
* `TauCeti.mul_factorial_le_norm_ascPochhammer_eval`: the same lower bound for the norm after
  mapping to a normed real algebra with `‖1‖ = 1`.
* `TauCeti.tendsto_ascPochhammer_eval_div_pow_cobounded`: in a normed division ring,
  `(x)ₙ / xⁿ → 1` as `‖x‖ → ∞` for fixed `n`.
* `TauCeti.tendsto_ascPochhammer_eval_add_natCast_div_pow`: over `ℝ`, `ℂ` or any topological
  field of characteristic zero with continuous `ℚ≥0`-action, `(x + n)ₖ / nᵏ → 1` as `n → ∞`.
* `TauCeti.tendsto_ascPochhammer_eval_add_natCast_sub_div_pow`: the same limit for the shifted
  argument `x + (n - j)`, for every fixed `j : ℕ`.
* `Asymptotics.isAsymptoticScale_pow_div_ascPochhammer`: in a normed field, for fixed `z`, the
  functions `a ↦ zᵏ / (a)ₖ₊₁` form an asymptotic scale as `a → ∞`.
* `Complex.ascPochhammer_eval_ofReal`: for real `x`,
  `((ascPochhammer ℝ n).eval x : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ)`.
* `Complex.descPochhammer_eval_ofReal`, `Complex.norm_descPochhammer_eval_ofReal`: the same for the
  descending Pochhammer polynomial, and the resulting value of its norm at a real point.

* `TauCeti.mul_pow_mul_factorial_le_norm_ascPochhammer_pair`: a factorial lower bound for
  `‖(a + μ)ₖ₊₁ (a - μ)ₖ₊₁‖` when `‖a‖ ≤ ‖μ‖` and `‖a + j ± μ‖ ≥ δ ≥ 0` for `1 ≤ j ≤ k`.

`TauCeti.pow_le_norm_ascPochhammer_eval`, `TauCeti.mul_factorial_le_ascPochhammer_eval` and
`TauCeti.mul_factorial_le_norm_ascPochhammer_eval` are adapted from B. Braams, lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Struve/RelativeBounds.lean`. The paired bound
adapts `AngerAsymptotics.integerProduct_tail_ge` in
`DLMF/Struve/Asymptotics/BinomialAndAnger.lean`.
-/

public section

open scoped Nat

namespace TauCeti

/-- If `‖x‖ ≤ r` in a seminormed ring with `‖1‖ = 1`, then the evaluated ascending Pochhammer
polynomial `(x)ₙ = x (x + 1) ⋯ (x + n - 1)` has norm at most `(r)ₙ`. -/
theorem norm_ascPochhammer_eval_le_of_norm_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) {x : R} {r : ℝ} (hx : ‖x‖ ≤ r) :
    ‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact (norm_mul_le _ _).trans <|
      mul_le_mul ih
        ((norm_add_le x (n : R)).trans
          (add_le_add hx (by simpa using Nat.norm_cast_le (α := R) n)))
        (norm_nonneg _) ((norm_nonneg _).trans ih)

/-- In a seminormed ring with `‖1‖ = 1`, the norm of the evaluated ascending Pochhammer
polynomial `(x)ₙ = x (x + 1) ⋯ (x + n - 1)` is bounded by `(‖x‖)ₙ`. -/
theorem norm_ascPochhammer_eval_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) (x : R) :
    ‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval ‖x‖ :=
  norm_ascPochhammer_eval_le_of_norm_le n le_rfl

/-- If `‖x‖ ≤ M` for a natural number `M` in a seminormed ring with `‖1‖ = 1`, then the evaluated
ascending Pochhammer polynomial `(x)ₙ` has norm at most the rising factorial `M.ascFactorial n`. -/
theorem norm_ascPochhammer_eval_le_ascFactorial {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) {x : R} {M : ℕ} (hx : ‖x‖ ≤ M) :
    ‖(ascPochhammer R n).eval x‖ ≤ M.ascFactorial n :=
  (norm_ascPochhammer_eval_le_of_norm_le n hx).trans_eq
    (ascPochhammer_nat_eq_natCast_ascFactorial ℝ M n)

/-- If `‖a‖ ≤ r` and `‖b‖ ≤ r` in a seminormed ring with `‖1‖ = 1`, then the evaluated ascending
Pochhammer polynomials satisfy `‖(a)ₙ₊₁ - (b)ₙ₊₁‖ ≤ (n + 1) (r + 1)ₙ ‖a - b‖`: on the closed ball
of radius `r`, `x ↦ (x)ₙ₊₁` is Lipschitz with constant `(n + 1) (r + 1)ₙ`. -/
theorem norm_ascPochhammer_eval_succ_sub_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) {a b : R} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖(ascPochhammer R (n + 1)).eval a - (ascPochhammer R (n + 1)).eval b‖ ≤
      (n + 1) * (ascPochhammer ℝ n).eval (r + 1) * ‖a - b‖ := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    -- `(a)ₙ₊₂ - (b)ₙ₊₂ = ((a)ₙ₊₁ - (b)ₙ₊₁) (a + n + 1) + (b)ₙ₊₁ (a - b)`, and
    -- `(b)ₙ₊₁` is bounded by `(r)ₙ₊₁ ≤ (r + 1)ₙ₊₁`.
    have hb' : ‖(ascPochhammer R (n + 1)).eval b‖ ≤ (ascPochhammer ℝ (n + 1)).eval (r + 1) := by
      refine (norm_ascPochhammer_eval_le_of_norm_le (n + 1) hb).trans ?_
      have h := norm_ascPochhammer_eval_le_of_norm_le (R := ℝ) (n + 1) (x := r) (r := r + 1)
        (by rw [Real.norm_of_nonneg hr]; linarith)
      exact (Real.le_norm_self _).trans h
    have hadd : ‖a + ((n + 1 : ℕ) : R)‖ ≤ r + (n + 1) :=
      (norm_add_le _ _).trans (add_le_add ha (by simpa using Nat.norm_cast_le (α := R) (n + 1)))
    have hpos : 0 ≤ (ascPochhammer ℝ n).eval (r + 1) := (ascPochhammer_pos n _ (by linarith)).le
    rw [ascPochhammer_succ_eval (n + 1) a, ascPochhammer_succ_eval (n + 1) b]
    calc _ = ‖((ascPochhammer R (n + 1)).eval a - (ascPochhammer R (n + 1)).eval b) *
            (a + ((n + 1 : ℕ) : R)) + (ascPochhammer R (n + 1)).eval b * (a - b)‖ := by
          congr 1
          noncomm_ring
      _ ≤ (n + 1) * (ascPochhammer ℝ n).eval (r + 1) * ‖a - b‖ * (r + (n + 1)) +
            (ascPochhammer ℝ (n + 1)).eval (r + 1) * ‖a - b‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul ih hadd (norm_nonneg _) (by positivity)))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))))
      _ = _ := by
          rw [ascPochhammer_succ_eval n (r + 1)]
          push_cast
          ring

/-- If `‖x‖ ≤ M` for a natural number `M` in a seminormed ring with `‖1‖ = 1`, then the evaluated
ascending Pochhammer polynomial `(x)ₙ` has norm at most `n! (M + n) ^ M`: it grows like `n!` up to
a polynomial factor. -/
theorem norm_ascPochhammer_eval_le_factorial_mul_pow {R : Type*} [SeminormedRing R]
    [NormOneClass R] (n : ℕ) {x : R} {M : ℕ} (hx : ‖x‖ ≤ M) :
    ‖(ascPochhammer R n).eval x‖ ≤ n ! * ((M : ℝ) + n) ^ M := by
  have h := norm_ascPochhammer_eval_le_ascFactorial n (M := M + 1)
    (hx.trans (by push_cast; linarith))
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  have hc : (M + n).choose n ≤ (M + n) ^ M := by
    rw [← Nat.choose_symm_add]
    exact Nat.choose_le_pow _ _
  calc ‖(ascPochhammer R n).eval x‖ ≤ ((n ! * (M + n).choose n : ℕ) : ℝ) := h
    _ ≤ ((n ! * (M + n) ^ M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left _ hc
    _ = n ! * ((M : ℝ) + n) ^ M := by push_cast; ring

/-- A rising factorial is bounded by the `k`th power of a bound for its factors: if
`‖x + j‖ ≤ M` for all `j < k`, then `‖(x)ₖ‖ ≤ Mᵏ`. -/
theorem norm_ascPochhammer_eval_le_pow {R : Type*} [SeminormedRing R] [NormOneClass R]
    {x : R} {M : ℝ} {k : ℕ} (h : ∀ j < k, ‖x + j‖ ≤ M) :
    ‖(ascPochhammer R k).eval x‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k k.lt_succ_self
    rw [ascPochhammer_succ_eval, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih fun j hj => h j (hj.trans k.lt_succ_self)) hk
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hk) _))

/-- Over `ℝ` or `ℂ`, if `m + k ≤ n + 1`, then every factor of the rising factorial `(x + m)ₖ` has
norm at most `‖x‖ + n`, so `‖(x + m)ₖ / nᵏ‖ ≤ (‖x‖ + 1)ᵏ`. -/
theorem norm_ascPochhammer_eval_add_natCast_div_pow_le {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜)
    {m n k : ℕ} (h : m + k ≤ n + 1) :
    ‖(ascPochhammer 𝕜 k).eval (x + m) / (n : 𝕜) ^ k‖ ≤ (‖x‖ + 1) ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- for `n = 0` the left side is `0` unless `k = 0`, when both sides are `1`
    rcases k with _ | k
    · simp
    · rw [Nat.cast_zero, zero_pow k.succ_ne_zero, div_zero, norm_zero]
      positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hle := norm_ascPochhammer_eval_le_pow (x := x + m) (M := (‖x‖ + 1) * n) (k := k)
    fun j hj => by
      have hmj : ((m + j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + j ≤ n)
      calc ‖x + m + j‖ = ‖x + ((m + j : ℕ) : 𝕜)‖ := by rw [Nat.cast_add, add_assoc]
        _ ≤ ‖x‖ + (m + j : ℕ) := (norm_add_le _ _).trans_eq (by rw [RCLike.norm_natCast])
        _ ≤ (‖x‖ + 1) * n := by nlinarith [norm_nonneg x]
  rw [norm_div, norm_pow, RCLike.norm_natCast, div_le_iff₀ (by positivity), ← mul_pow]
  exact hle

/-- If the intermediate real factors have absolute value at least one, the norm of the
ascending Pochhammer polynomial bounds the product of its first and last factor norms on a
vertical line. For `j = 1` the intermediate condition is empty; the endpoint factors may vanish. -/
theorem norm_endpoints_le_norm_ascPochhammer_eval (j : ℕ) (hj : 1 ≤ j) (c t : ℝ)
    (hmid : ∀ k : ℕ, 0 < k → k < j → 1 ≤ |c + k|) :
    ‖(c : ℂ) + t * Complex.I‖ * ‖((c + j : ℝ) : ℂ) + t * Complex.I‖ ≤
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * Complex.I)‖ := by
  have hprefix : ∀ n : ℕ, 1 ≤ n → n ≤ j →
      ‖(c : ℂ) + t * Complex.I‖ ≤ ‖(ascPochhammer ℂ n).eval ((c : ℂ) + t * Complex.I)‖ := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hnj
      rcases n.eq_zero_or_pos with rfl | hn0
      · simp
      have hfactor : 1 ≤ ‖(c : ℂ) + t * Complex.I + n‖ := by
        calc
          1 ≤ |c + n| := hmid n hn0 (by omega)
          _ ≤ ‖(c : ℂ) + t * Complex.I + n‖ := by
            simpa using Complex.abs_re_le_norm ((c : ℂ) + t * Complex.I + n)
      rw [ascPochhammer_succ_eval, norm_mul]
      exact (ih hn0 (by omega)).trans
        (le_mul_of_one_le_right (norm_nonneg _) hfactor)
  rw [ascPochhammer_succ_eval, norm_mul]
  have heq : (c : ℂ) + t * Complex.I + j = ((c + j : ℝ) : ℂ) + t * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hprefix j hj le_rfl) (norm_nonneg _)

/-- In a seminormed ring with multiplicative norm and `‖1‖ = 1`, if every factor `x + k`, `k < n`,
of the evaluated ascending Pochhammer polynomial `(x)ₙ = x (x + 1) ⋯ (x + n - 1)` has norm at
least `d ≥ 0`, then `dⁿ ≤ ‖(x)ₙ‖`. -/
theorem pow_le_norm_ascPochhammer_eval {R : Type*} [SeminormedRing R] [NormOneClass R]
    [NormMulClass R] {x : R} {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hx : ∀ k < n, d ≤ ‖x + k‖) :
    d ^ n ≤ ‖(ascPochhammer R n).eval x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, pow_succ]
    exact mul_le_mul (ih fun k hk => hx k (Nat.lt_succ_of_lt hk)) (hx n n.lt_succ_self) hd
      (norm_nonneg _)

/-- For real `a ≥ 1`, the evaluated ascending Pochhammer polynomial
`(a)ₙ₊₁ = a (a + 1) ⋯ (a + n)` satisfies `a (n + 1)! ≤ (a)ₙ₊₁`. -/
theorem mul_factorial_le_ascPochhammer_eval {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    a * ((n + 1)! : ℝ) ≤ (ascPochhammer ℝ (n + 1)).eval a := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval (n + 1), Nat.factorial_succ, Nat.cast_mul]
    have hf : (0 : ℝ) ≤ ((n + 1)! : ℝ) := Nat.cast_nonneg _
    calc a * (((n + 1 + 1 : ℕ) : ℝ) * ((n + 1)! : ℝ))
        ≤ a * ((n + 1)! : ℝ) * (a + (n + 1 : ℝ)) := by
          push_cast
          nlinarith [mul_nonneg ha₀ hf]
      _ ≤ _ := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_right ih (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- For real `a ≥ 1`, the norm of the ascending Pochhammer polynomial evaluated at the image of
`a` in a normed real algebra with `‖1‖ = 1` is at least `a (n + 1)!`. -/
theorem mul_factorial_le_norm_ascPochhammer_eval {R : Type*} [SeminormedRing R]
    [NormedAlgebra ℝ R] [NormOneClass R] {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    a * ((n + 1)! : ℝ) ≤ ‖(ascPochhammer R (n + 1)).eval (algebraMap ℝ R a)‖ := by
  rw [ascPochhammer_eval₂ (algebraMap ℝ R), Polynomial.eval₂_at_apply, norm_algebraMap',
    Real.norm_eq_abs, abs_of_nonneg (ascPochhammer_pos _ _ (zero_lt_one.trans_le ha)).le]
  exact mul_factorial_le_ascPochhammer_eval ha n

open Bornology Filter Topology in
/-- For fixed `n`, the normalized rising factorial `(x)ₙ / xⁿ` tends to one as `‖x‖ → ∞`. -/
theorem tendsto_ascPochhammer_eval_div_pow_cobounded {𝕜 : Type*} [NormedDivisionRing 𝕜] (n : ℕ) :
    Tendsto (fun x : 𝕜 => (ascPochhammer 𝕜 n).eval x / x ^ n) (cobounded 𝕜) (𝓝 1) := by
  simpa [(monic_ascPochhammer 𝕜 n).leadingCoeff] using
    (ascPochhammer 𝕜 n).tendsto_eval_div_pow_natDegree_cobounded

open Filter Topology in
/-- In a topological field of characteristic zero in which `1 / n → 0` (such as `ℝ` or `ℂ`), the
rising factorial `(x + n)ₖ = (x + n) (x + n + 1) ⋯ (x + n + k - 1)` is asymptotic to `nᵏ`:
`(x + n)ₖ / nᵏ → 1` as `n → ∞`, for every fixed `x` and `k`. -/
theorem tendsto_ascPochhammer_eval_add_natCast_div_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousSMul ℚ≥0 𝕜] (x : 𝕜) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (ascPochhammer 𝕜 k).eval (x + n) / (n : 𝕜) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    -- `(x + n)ₖ₊₁ / nᵏ⁺¹ = ((x + n)ₖ / nᵏ) (1 + (x + k) / n)`
    have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕜)).const_mul (x + k)).const_add 1
    rw [mul_zero, add_zero] at h
    refine (mul_one (1 : 𝕜) ▸ ih.mul h).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [ascPochhammer_succ_eval, pow_succ]
    field_simp
    ring

open Filter Topology in
/-- For fixed `x`, `j` and `k`, `(x + (n - j))ₖ / nᵏ → 1` as `n → ∞`, where `n - j` is truncated
subtraction in `ℕ`. -/
theorem tendsto_ascPochhammer_eval_add_natCast_sub_div_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousSMul ℚ≥0 𝕜] (x : 𝕜) (j k : ℕ) :
    Tendsto (fun n : ℕ ↦ (ascPochhammer 𝕜 k).eval (x + (n - j : ℕ)) / (n : 𝕜) ^ k) atTop
      (𝓝 1) := by
  refine (tendsto_ascPochhammer_eval_add_natCast_div_pow (x - j) k).congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hj
  have hx : x - j + n = x + ((n : 𝕜) - j) := by ring
  rw [Nat.cast_sub hj, hx]

/-- If `‖a‖ ≤ ‖μ‖` and `‖a + j ± μ‖ ≥ δ ≥ 0` for `1 ≤ j ≤ k`, then
`‖(a + μ)(a - μ)‖ (δ/2)^k k! ≤ ‖(a + μ)ₖ₊₁ (a - μ)ₖ₊₁‖`. -/
theorem mul_pow_mul_factorial_le_norm_ascPochhammer_pair {𝕜 : Type*} [RCLike 𝕜]
    {a μ : 𝕜} {δ : ℝ} (hδ : 0 ≤ δ) (ha : ‖a‖ ≤ ‖μ‖) (k : ℕ)
    (hμ : ∀ j : ℕ, 1 ≤ j → j ≤ k → δ ≤ ‖(a + j : 𝕜) + μ‖ ∧ δ ≤ ‖(a + j : 𝕜) - μ‖) :
    ‖(a + μ : 𝕜) * (a - μ)‖ * ((δ / 2) ^ k * k !) ≤
      ‖(ascPochhammer 𝕜 (k + 1)).eval (a + μ : 𝕜) *
        (ascPochhammer 𝕜 (k + 1)).eval (a - μ : 𝕜)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := hμ (k + 1) (Nat.succ_pos _) le_rfl
    specialize ih fun j hj hjk => hμ j hj (Nat.le_succ_of_le hjk)
    set m : 𝕜 := a + ((k + 1 : ℕ) : 𝕜) with hm_def
    have hm : (k + 1 : ℝ) ≤ ‖m‖ + ‖μ‖ := by
      have h := norm_sub_le m a
      rw [show m - a = ((k + 1 : ℕ) : 𝕜) by rw [hm_def, add_sub_cancel_left],
        RCLike.norm_natCast] at h
      push_cast at h
      exact h.trans (add_le_add_right ha _)
    have hdiff := norm_sub_le (m + μ) (m - μ)
    rw [show m + μ - (m - μ) = 2 * μ by ring, norm_mul, RCLike.norm_two] at hdiff
    -- `‖m + μ‖ + ‖m - μ‖ ≥ ‖2m‖`, so the larger of the two norms is at least `‖m‖`
    have hsum : 2 * ‖m‖ ≤ ‖m + μ‖ + ‖m - μ‖ := by
      have := norm_add_le (m + μ) (m - μ)
      rwa [show m + μ + (m - μ) = 2 * m by ring, norm_mul, RCLike.norm_two] at this
    have hfac : δ * ((k + 1) / 2) ≤ ‖(m + μ) * (m - μ)‖ := by
      rw [norm_mul]
      rcases le_total ‖m + μ‖ ‖m - μ‖ with h | h
      · exact mul_le_mul h₁ (by linarith) (by positivity) (norm_nonneg _)
      · rw [mul_comm ‖m + μ‖]
        exact mul_le_mul h₂ (by linarith) (by positivity) (norm_nonneg _)
    have heq : (ascPochhammer 𝕜 (k + 1 + 1)).eval (a + μ : 𝕜) *
        (ascPochhammer 𝕜 (k + 1 + 1)).eval (a - μ : 𝕜) =
        (ascPochhammer 𝕜 (k + 1)).eval (a + μ : 𝕜) *
          (ascPochhammer 𝕜 (k + 1)).eval (a - μ : 𝕜) * ((m + μ) * (m - μ)) := by
      rw [ascPochhammer_succ_eval (k + 1), ascPochhammer_succ_eval (k + 1), hm_def]
      ring
    rw [heq, norm_mul _ ((m + μ) * (m - μ))]
    calc _ = ‖(a + μ : 𝕜) * (a - μ)‖ * ((δ / 2) ^ k * k !) * (δ * ((k + 1) / 2)) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ ≤ _ := by gcongr

private lemma real_shift (q k j : ℕ) :
    (ascPochhammer ℝ j).eval ((q : ℝ) + 1 + k) * (k ! : ℝ) ≤
      ((k + j)! : ℝ) * ((k + j + (q + 1) : ℕ) : ℝ) ^ q := by
  have hnonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ (ascPochhammer ℝ j).eval u :=
    (norm_nonneg _).trans (norm_ascPochhammer_eval_le_of_norm_le (R := ℝ) j
            (x := 0) (by simpa using hu))
  induction q with
  | zero =>
    have hf : ((k + j)! : ℝ) = (k ! : ℝ) * (ascPochhammer ℝ j).eval ((k : ℝ) + 1) :=
      (_root_.factorial_mul_ascPochhammer ℝ k j).symm
    rw [hf]
    simp [add_comm, mul_comm]
  | succ q ih =>
    set u : ℝ := (q : ℝ) + 1 + k
    have hid : (ascPochhammer ℝ j).eval (u + 1) * u =
        (ascPochhammer ℝ j).eval u * (u + j) := by
      have h1 := ascPochhammer_add_eval u 1 j
      have h2 := ascPochhammer_add_eval u j 1
      rw [Nat.add_comm 1 j] at h1
      simp at h1 h2
      linarith
    have hu : 1 ≤ u := by
      dsimp [u]
      linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have e : (((q + 1 : ℕ) : ℝ) + 1 + k) = u + 1 := by dsimp [u]; push_cast; ring
    rw [e]
    calc (ascPochhammer ℝ j).eval (u + 1) * (k ! : ℝ)
        ≤ ((ascPochhammer ℝ j).eval (u + 1) * u) * (k ! : ℝ) := by
          gcongr
          exact le_mul_of_one_le_right (hnonneg _ (by linarith)) hu
      _ = ((ascPochhammer ℝ j).eval u * (k ! : ℝ)) * (u + j) := by rw [hid]; ring
      _ ≤ (((k + j)! : ℝ) * ((k + j + (q + 1) : ℕ) : ℝ) ^ q) *
          ((k + j + (q + 1 + 1) : ℕ) : ℝ) := by
        gcongr
        dsimp [u]
        push_cast
        linarith
      _ ≤ (((k + j)! : ℝ) * ((k + j + (q + 1 + 1) : ℕ) : ℝ) ^ q) *
          ((k + j + (q + 1 + 1) : ℕ) : ℝ) := by gcongr; omega
      _ = _ := by rw [pow_succ]; ring

private lemma exists_poly_le (D q : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ((n + D : ℕ) : ℝ) ^ q ≤ C * σ ^ n := by
  have hσ0 : 0 < σ := by linarith
  have hr : ‖(1 / σ : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_lt_one hσ0).2 hσ
  have hs := summable_pow_mul_geometric_of_norm_lt_one q hr
  let S := ∑' n : ℕ, (n : ℝ) ^ q * (1 / σ) ^ n
  refine ⟨S * σ ^ D, by positivity, fun n => ?_⟩
  have hle : ((n + D : ℕ) : ℝ) ^ q * (1 / σ) ^ (n + D) ≤ S :=
    hs.le_tsum (n + D) (fun _ _ => by positivity)
  have he : (1 / σ) ^ (n + D) * σ ^ (n + D) = 1 := by
    rw [← mul_pow]; field_simp; simp
  calc ((n + D : ℕ) : ℝ) ^ q
      = (((n + D : ℕ) : ℝ) ^ q * (1 / σ) ^ (n + D)) * σ ^ (n + D) := by
        rw [mul_assoc, he, mul_one]
    _ ≤ S * σ ^ (n + D) := by gcongr
    _ = S * σ ^ D * σ ^ n := by rw [pow_add]; ring

/-- Shifting the argument of a rising factorial by a natural number: for every σ > 1, the
ratio between ‖(a + k)ⱼ‖ and (k + j)! / k! grows at most like C σᵏ⁺ʲ, uniformly in k and j. -/
theorem exists_norm_ascPochhammer_eval_add_natCast_le (a : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ k j : ℕ,
      ‖(ascPochhammer ℂ j).eval (a + k)‖ ≤
        C * σ ^ (k + j) * ((k + j)! : ℝ) / (k ! : ℝ) := by
  let Q := ⌈‖a‖⌉₊
  obtain ⟨C, hC, hC'⟩ := exists_poly_le (Q + 1) Q hσ
  refine ⟨C, hC, fun k j => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have ha : ‖a + (k : ℂ)‖ ≤ (Q : ℝ) + 1 + k := by
    calc ‖a + (k : ℂ)‖ ≤ ‖a‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ ≤ (Q : ℝ) + 1 + k := by
        rw [Complex.norm_natCast]
        linarith [Nat.le_ceil ‖a‖]
  calc
    ‖(ascPochhammer ℂ j).eval (a + k)‖ * (k ! : ℝ)
        ≤ (ascPochhammer ℝ j).eval ((Q : ℝ) + 1 + k) * (k ! : ℝ) := by
          gcongr
          exact norm_ascPochhammer_eval_le_of_norm_le j ha
    _ ≤ ((k + j)! : ℝ) * ((k + j + (Q + 1) : ℕ) : ℝ) ^ Q := real_shift Q k j
    _ ≤ ((k + j)! : ℝ) * (C * σ ^ (k + j)) := by
          gcongr
          exact hC' _
    _ = _ := by ring

end TauCeti

namespace Asymptotics

open Bornology Filter Topology in
/-- For fixed `z` in a normed field, the functions `zᵏ / (a)ₖ₊₁` of `a` form an asymptotic scale
as `a → ∞`: the quotient of consecutive functions is `z / (a + k + 1)`. -/
theorem isAsymptoticScale_pow_div_ascPochhammer {𝕜 : Type*} [NormedField 𝕜] (z : 𝕜) :
    IsAsymptoticScale (cobounded 𝕜)
      fun (k : ℕ) a => z ^ k / (ascPochhammer 𝕜 (k + 1)).eval a := by
  refine .of_isLittleO fun k => ?_
  have h : Tendsto (fun a : 𝕜 => z / (a + (k + 1 : ℕ))) (cobounded 𝕜) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded ((k + 1 : ℕ) : 𝕜))).const_mul z
  refine (((isLittleO_one_iff 𝕜).2 h).mul_isBigO (isBigO_refl
    (fun a => z ^ k / (ascPochhammer 𝕜 (k + 1)).eval a) _)).congr (fun a => ?_) fun a => one_mul _
  rw [ascPochhammer_succ_eval (k + 1), div_mul_div_comm, pow_succ', mul_comm (a + _)]

end Asymptotics

namespace Complex

/-- The cast to `ℂ` of the real ascending Pochhammer polynomial evaluated at `x` is the complex
one evaluated at `(x : ℂ)`: `((x)ₙ : ℝ)` is `(x)ₙ` computed in `ℂ`. -/
@[norm_cast]
theorem ascPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) :=
  ((ascPochhammer_eval₂ ofRealHom n (x : ℂ)).trans (Polynomial.eval₂_at_apply ofRealHom x)).symm

/-- The cast to `ℂ` of the real descending Pochhammer polynomial evaluated at `x` is the complex
one evaluated at `(x : ℂ)`. -/
@[norm_cast]
theorem descPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (((descPochhammer ℝ n).eval x : ℝ) : ℂ) = (descPochhammer ℂ n).eval (x : ℂ) := by
  rw [← descPochhammer_map ofRealHom, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply ofRealHom x).symm

/-- At a real point the norm of the complex descending Pochhammer polynomial is the absolute value
of the real one. -/
@[simp]
theorem norm_descPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    ‖(descPochhammer ℂ n).eval (x : ℂ)‖ = |(descPochhammer ℝ n).eval x| := by
  rw [← descPochhammer_eval_ofReal, norm_real, Real.norm_eq_abs]

end Complex
