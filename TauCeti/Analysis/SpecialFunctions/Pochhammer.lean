/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Norm bounds for Pochhammer polynomials

This file complements `Mathlib.Analysis.SpecialFunctions.Pochhammer` with norm bounds for the
evaluated ascending Pochhammer polynomial `(ascPochhammer R n).eval x = x (x + 1) ⋯ (x + n - 1)`
in a seminormed ring satisfying `‖(1 : R)‖ = 1`. It also bounds the two endpoint factors on a
complex vertical line by the evaluated ascending Pochhammer polynomial, and shows that the rising
factorial `(x + n)ₖ` is asymptotic to `nᵏ` as `n → ∞`, and records that evaluating the complex
polynomial at a real point gives the cast of the real one.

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
* `TauCeti.norm_ascPochhammer_eval_div_sub_half_pow_mul_le`: a bound on the error in
  approximating `(a)ₛ / (b)ₛ` by `2⁻ˢ` in terms of `‖2a - b‖` and `‖b‖`.
* `TauCeti.mul_factorial_le_ascPochhammer_eval`: for real `a ≥ 1`,
  `a (n + 1)! ≤ (ascPochhammer ℝ (n + 1)).eval a`.
* `TauCeti.mul_factorial_le_norm_ascPochhammer_eval`: the same lower bound for the norm after
  mapping to a normed real algebra with `‖1‖ = 1`.
* `TauCeti.tendsto_ascPochhammer_eval_add_natCast_div_pow`: over `ℝ`, `ℂ` or any topological
  field of characteristic zero with continuous `ℚ≥0`-action, `(x + n)ₖ / nᵏ → 1` as `n → ∞`.
* `TauCeti.tendsto_ascPochhammer_eval_add_natCast_sub_div_pow`: the same limit for the shifted
  argument `x + (n - j)`, for every fixed `j : ℕ`.
* `Complex.ascPochhammer_eval_ofReal`: for real `x`,
  `((ascPochhammer ℝ n).eval x : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ)`.

The two norm lower bounds and their real-valued prerequisite are adapted from the Pochhammer
bounds in the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Struve/RelativeBounds.lean`.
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

/-- If every factor `c + k`, `k < m`, of the rising factorial `(c)ₘ = c (c + 1) ⋯ (c + m - 1)`
has norm at least `δ ≥ 0`, then `(δ / L) ^ (2L) Lᵐ ≤ ‖(c)ₘ‖` for every natural `L ≥ δ`: at most
`2L` of the factors have norm below `L`. -/
theorem div_pow_mul_pow_le_norm_ascPochhammer_eval {c : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    {m : ℕ} (hc : ∀ k < m, δ ≤ ‖c + k‖) {L : ℕ} (hL : δ ≤ L) :
    (δ / L) ^ (2 * L) * (L : ℝ) ^ m ≤ ‖(ascPochhammer ℂ m).eval c‖ := by
  classical
  obtain rfl | hδ := hδ.eq_or_lt
  · rcases L.eq_zero_or_pos with rfl | hL'
    · rcases m.eq_zero_or_pos with rfl | hm
      · simp
      · simp [zero_pow hm.ne']
    · simp [zero_pow (by omega : 2 * L ≠ 0)]
  have hL0 : (0 : ℝ) < L := hδ.trans_le hL
  set B := (Finset.range m).filter fun k : ℕ => ‖c + k‖ < L
  -- Factors of norm below `L` have `|re c + k| < L`, so `k` lies in an interval of `2L` integers.
  have hB : B.card ≤ 2 * L := by
    have hmaps : Set.MapsTo (fun k : ℕ => (k : ℤ)) B
        (Finset.Icc (⌊-c.re⌋ - L + 1) (⌊-c.re⌋ + L)) := by
      intro k hk
      have h0 : |c.re + k| ≤ ‖c + k‖ := by simpa using Complex.abs_re_le_norm (c + k)
      have hk' : |c.re + k| < L := h0.trans_lt (Finset.mem_filter.1 hk).2
      rw [abs_lt] at hk'
      have h1 := Int.floor_le (-c.re)
      have h2 := Int.lt_floor_add_one (-c.re)
      have h3 : ((⌊-c.re⌋ - L : ℤ) : ℝ) < k := by push_cast; linarith
      have h4 : (k : ℝ) < ((⌊-c.re⌋ + L + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h3' : ⌊-c.re⌋ - L < (k : ℤ) := by exact_mod_cast h3
      have h4' : (k : ℤ) < ⌊-c.re⌋ + L + 1 := by exact_mod_cast h4
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    calc B.card ≤ (Finset.Icc (⌊-c.re⌋ - L + 1) (⌊-c.re⌋ + L)).card :=
          Finset.card_le_card_of_injOn _ hmaps fun _ _ _ _ h => by exact_mod_cast h
      _ = 2 * L := by rw [Int.card_Icc]; omega
  have hprod : δ ^ B.card * (L : ℝ) ^ ((Finset.range m).filter fun k : ℕ => ¬‖c + k‖ < L).card ≤
      ‖(ascPochhammer ℂ m).eval c‖ := by
    rw [TauCeti.ascPochhammer_eval_eq_prod_range, norm_prod, ← Finset.prod_const,
      ← Finset.prod_const, ← Finset.prod_ite]
    refine Finset.prod_le_prod₀ (fun k _ => by split_ifs <;> positivity) fun k hk => ?_
    split_ifs with h
    · exact hc k (Finset.mem_range.1 hk)
    · exact not_lt.1 h
  refine le_trans ?_ hprod
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range m)
    (fun k : ℕ => ‖c + k‖ < L)
  rw [Finset.card_range] at hcard
  have hpow : (L : ℝ) ^ m = (L : ℝ) ^ B.card *
      (L : ℝ) ^ ((Finset.range m).filter fun k : ℕ => ¬‖c + k‖ < L).card := by
    rw [← pow_add, hcard]
  calc (δ / L) ^ (2 * L) * (L : ℝ) ^ m ≤ (δ / L) ^ B.card * (L : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
          ((div_le_one hL0).2 hL) hB) (by positivity)
    _ = _ := by
      rw [hpow, div_pow]
      field_simp

/-- If every factor `b + k` satisfies `‖b‖ ≤ ‖b + k‖` and `k + 1 ≤ ‖b + k‖`, the ratio
`(a)ₛ / (b)ₛ` differs from `2⁻ˢ` by at most `s (s + K) (1 + K)ˢ / ‖b‖`, where `K = ‖2a - b‖`. -/
theorem norm_ascPochhammer_eval_div_sub_half_pow_mul_le {a b : ℂ}
    (hb : ∀ k : ℕ, ‖b‖ ≤ ‖b + k‖ ∧ (k : ℝ) + 1 ≤ ‖b + k‖) (s : ℕ) :
    ‖(ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b - (1 / 2) ^ s‖ * ‖b‖ ≤
      s * (s + ‖2 * a - b‖) * (1 + ‖2 * a - b‖) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    set K := ‖2 * a - b‖
    obtain ⟨hbs, hbs1⟩ := hb s
    have hne : b + s ≠ 0 := norm_pos_iff.1 (by linarith)
    set x := (a + s) / (b + s)
    set r := (ascPochhammer ℂ s).eval a / (ascPochhammer ℂ s).eval b
    have hK0 : 0 ≤ K := norm_nonneg _
    have hnum : ‖2 * a - b + s‖ ≤ K + s := (norm_add_le _ _).trans_eq (by simp [K])
    have hx : x - 1 / 2 = (2 * a - b + s) / (2 * (b + s)) := by
      simp only [x]
      field_simp
      ring
    have hx1 : ‖x - 1 / 2‖ * ‖b‖ ≤ (s + K) / 2 := by
      rw [hx, norm_div, norm_mul, Complex.norm_two, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg b, norm_nonneg (2 * a - b + s)]
    have hx2 : ‖x‖ ≤ 1 + K := by
      have h : ‖x - 1 / 2‖ ≤ (s + K) / (2 * (s + 1)) := by
        rw [hx, norm_div, norm_mul, Complex.norm_two]
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      have h' : (s + K) / (2 * (s + 1)) ≤ (1 + K) / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg (2 * a - b)]
      calc ‖x‖ = ‖(x - 1 / 2) + 1 / 2‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - 1 / 2‖ + 1 / 2 := (norm_add_le _ _).trans (by norm_num)
        _ ≤ 1 + K := by linarith [norm_nonneg (2 * a - b)]
    have hsplit : (ascPochhammer ℂ (s + 1)).eval a / (ascPochhammer ℂ (s + 1)).eval b -
        (1 / 2) ^ (s + 1) = (r - (1 / 2) ^ s) * x + (1 / 2) ^ s * (x - 1 / 2) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
      ring
    have hX : 1 ≤ (1 + K) ^ (s + 1) := one_le_pow₀ (by linarith [norm_nonneg (2 * a - b)])
    have hhalf : ‖((1 : ℂ) / 2) ^ s‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by norm_num)
    rw [hsplit]
    calc ‖(r - (1 / 2) ^ s) * x + (1 / 2) ^ s * (x - 1 / 2)‖ * ‖b‖
        ≤ (‖(r - (1 / 2) ^ s) * x‖ + ‖(1 / 2) ^ s * (x - 1 / 2)‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = (‖r - (1 / 2) ^ s‖ * ‖b‖) * ‖x‖ + ‖((1 : ℂ) / 2) ^ s‖ * (‖x - 1 / 2‖ * ‖b‖) := by
          rw [norm_mul, norm_mul]
          ring
      _ ≤ (s * (s + K) * (1 + K) ^ s) * (1 + K) + 1 * ((s + K) / 2) := by
          gcongr
      _ ≤ ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) + K) * (1 + K) ^ (s + 1) := by
          push_cast
          rw [pow_succ] at hX ⊢
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * s + 1 + K) (sub_nonneg.2 hX)]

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

end TauCeti

namespace Complex

/-- The cast to `ℂ` of the real ascending Pochhammer polynomial evaluated at `x` is the complex
one evaluated at `(x : ℂ)`: `((x)ₙ : ℝ)` is `(x)ₙ` computed in `ℂ`. -/
@[norm_cast]
theorem ascPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) :=
  ((ascPochhammer_eval₂ ofRealHom n (x : ℂ)).trans (Polynomial.eval₂_at_apply ofRealHom x)).symm

end Complex
