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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norm bounds for Pochhammer polynomials

This file complements `Mathlib.Analysis.SpecialFunctions.Pochhammer` with norm bounds for the
evaluated ascending Pochhammer polynomial `(ascPochhammer R n).eval x = x (x + 1) ⋯ (x + n - 1)`
in a seminormed ring satisfying `‖(1 : R)‖ = 1`. It also bounds the two endpoint factors on a
complex vertical line by the evaluated ascending Pochhammer polynomial, and shows that the rising
factorial `(x + n)ₖ` is asymptotic to `nᵏ` as `n → ∞`.

## Main results

* `TauCeti.norm_ascPochhammer_eval_le_of_norm_le`: if `‖x‖ ≤ r`, then
  `‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval r`.
* `TauCeti.norm_ascPochhammer_eval_le`:
  `‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval ‖x‖`.
* `TauCeti.norm_ascPochhammer_eval_le_ascFactorial`: if `‖x‖ ≤ M` for `M : ℕ`, then
  `‖(ascPochhammer R n).eval x‖ ≤ M.ascFactorial n`.
* `TauCeti.norm_ascPochhammer_eval_le_factorial_mul_pow`: if `‖x‖ ≤ M` for `M : ℕ`, then
  `‖(ascPochhammer R n).eval x‖ ≤ n! (M + n) ^ M`.
* `TauCeti.norm_ascPochhammer_eval_le_pow`: `‖(ascPochhammer R n).eval x‖ ≤ (‖x‖ + n) ^ n`.
* `TauCeti.prod_abs_mul_norm_endpoints_le_norm_ascPochhammer_eval`: the product of the first and
  last factor norms weighted by `∏_{0 < k < j} |c + k|` is bounded by the polynomial norm on a
  vertical line.
* `TauCeti.ascPochhammer_eval_ne_zero_of_re_ne_neg_natCast`: `(ascPochhammer ℂ n).eval z ≠ 0`
  whenever `z.re ∉ {0, -1, …, -(n - 1)}`.
* `TauCeti.ascPochhammer_eval_ne_zero_of_re_pos`: `(ascPochhammer ℂ n).eval z ≠ 0` for `0 < z.re`.
* `TauCeti.pow_le_norm_ascPochhammer_eval`: in a ring with multiplicative norm, if every factor
  `x + k` of `(x)ₙ` has norm at least `d ≥ 0`, then `dⁿ ≤ ‖(ascPochhammer R n).eval x‖`.
* `TauCeti.mul_factorial_le_ascPochhammer_eval`: for real `a ≥ 1`,
  `a (n + 1)! ≤ (ascPochhammer ℝ (n + 1)).eval a`.
* `TauCeti.mul_factorial_le_norm_ascPochhammer_eval`: the same lower bound for the norm after
  mapping to a normed real algebra with `‖1‖ = 1`.
* `TauCeti.tendsto_ascPochhammer_eval_add_natCast_div_pow`: over `ℝ`, `ℂ` or any topological
  field of characteristic zero with continuous `ℚ≥0`-action, `(x + n)ₖ / nᵏ → 1` as `n → ∞`.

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

/-- In a seminormed ring with `‖1‖ = 1`, the evaluated ascending Pochhammer polynomial
`(x)ₙ = x (x + 1) ⋯ (x + n - 1)` satisfies `‖(x)ₙ‖ ≤ (‖x‖ + n) ^ n`. -/
theorem norm_ascPochhammer_eval_le_pow {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) (x : R) :
    ‖(ascPochhammer R n).eval x‖ ≤ (‖x‖ + n) ^ n := by
  refine (norm_ascPochhammer_eval_le n x).trans ?_
  have hle : ∀ m ≤ n, (ascPochhammer ℝ m).eval ‖x‖ ≤ (‖x‖ + n) ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, pow_succ]
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hm
      exact mul_le_mul (ih (Nat.le_of_succ_le hm)) (by linarith)
        (by positivity) (by positivity)
  exact hle n le_rfl

/-- On a vertical line `Re s = c`, the norm of the ascending Pochhammer polynomial `(s)ⱼ₊₁`
bounds the product of its first and last factor norms weighted by the intermediate real-part
factors `∏_{0 < k < j} |c + k|`. For `j = 1` the intermediate product is empty (`1`); the
endpoint factors may vanish. -/
theorem prod_abs_mul_norm_endpoints_le_norm_ascPochhammer_eval (j : ℕ) (hj : 1 ≤ j) (c t : ℝ) :
    (∏ k ∈ Finset.Ioo 0 j, |c + k|) *
        (‖(c : ℂ) + t * Complex.I‖ * ‖((c + j : ℝ) : ℂ) + t * Complex.I‖) ≤
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * Complex.I)‖ := by
  have hprefix : ∀ n : ℕ, 1 ≤ n →
      (∏ k ∈ Finset.Ioo 0 n, |c + k|) * ‖(c : ℂ) + t * Complex.I‖ ≤
        ‖(ascPochhammer ℂ n).eval ((c : ℂ) + t * Complex.I)‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hempty : Finset.Ioo 0 1 = ∅ := by decide
      simp [hempty]
    | succ n hn ih =>
      have hIoo : Finset.Ioo 0 (n + 1) = insert n (Finset.Ioo 0 n) := by
        ext k
        simp only [Finset.mem_Ioo, Finset.mem_insert]
        omega
      have hfac : |c + n| ≤ ‖(c : ℂ) + t * Complex.I + n‖ := by
        simpa using Complex.abs_re_le_norm ((c : ℂ) + t * Complex.I + n)
      rw [hIoo, Finset.prod_insert (by simp), ascPochhammer_succ_eval, norm_mul]
      calc |c + n| * (∏ k ∈ Finset.Ioo 0 n, |c + k|) * ‖(c : ℂ) + t * Complex.I‖
          = (∏ k ∈ Finset.Ioo 0 n, |c + k|) * ‖(c : ℂ) + t * Complex.I‖ * |c + n| := by ring
        _ ≤ ‖(ascPochhammer ℂ n).eval ((c : ℂ) + t * Complex.I)‖ *
              ‖(c : ℂ) + t * Complex.I + n‖ :=
            mul_le_mul ih hfac (abs_nonneg _) (norm_nonneg _)
  have heq : (c : ℂ) + t * Complex.I + j = ((c + j : ℝ) : ℂ) + t * Complex.I := by
    push_cast
    ring
  rw [ascPochhammer_succ_eval, norm_mul, heq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hprefix j hj) (norm_nonneg _)

/-- The ascending Pochhammer polynomial `(z)ₙ = z (z + 1) ⋯ (z + n - 1)` does not vanish at
`z : ℂ` whenever `z.re ∉ {0, -1, …, -(n - 1)}`. -/
theorem ascPochhammer_eval_ne_zero_of_re_ne_neg_natCast {n : ℕ} {z : ℂ}
    (hz : ∀ k < n, z.re ≠ -(k : ℝ)) : (ascPochhammer ℂ n).eval z ≠ 0 := by
  intro h
  obtain ⟨k, hk, heq⟩ := (ascPochhammer_eval_eq_zero_iff n z).mp h
  have hre := congrArg Complex.re heq
  simp at hre
  exact hz k hk (by linarith)

/-- The ascending Pochhammer polynomial `(z)ₙ` does not vanish in the open right half-plane
`0 < z.re`. -/
theorem ascPochhammer_eval_ne_zero_of_re_pos {n : ℕ} {z : ℂ} (hz : 0 < z.re) :
    (ascPochhammer ℂ n).eval z ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_re_ne_neg_natCast fun k _ ↦
    ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])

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

end TauCeti
