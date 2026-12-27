/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ExpNeg
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Complex
import TauCeti.Analysis.SpecialFunctions.QPochhammer.RadialAsymptotic
import TauCeti.Analysis.SpecialFunctions.QPochhammer.RootOfUnity
import TauCeti.Combinatorics.Enumerative.Partition.ModularTransformation

/-!
# The modulus of finite Euler products near a root of unity

Let `ζ` be a primitive `m`-th root of unity and let `q = ζ exp (-ε / m)` tend radially to `ζ` as
`ε → 0⁺`. This file determines the size of the finite Euler products
`(q; q)_n = ∏_{j = 1}^n (1 - q ^ j)`, uniformly in the length `n`:

`log ‖(q; q)_n‖ = (Li₂(exp (-ε n)) - π² / 6) / (m ε) + O(1 + |log ε|)`.

The products have complex values for `m ≥ 3`, and the statement is only about their norms. In the
direction of the lower bound the error is `O(1)`. This is the direction which bounds the terms of a
Nahm sum from above.

For the proof, `‖(q; q)_n‖` agrees up to constants with the real product `(y; y)_k`, where
`y = exp (-m ε)` and `k = ⌊n / m⌋`. The logarithm of `(y; y)_k` is the sum of the values of the
derivative of `F(t) = Li₂(exp (-t))` at the points `m ε j`, `1 ≤ j ≤ k`. Since `F` is convex, this
sum lies between two differences of values of `F`.

For `m = 1` and lengths `n ≥ δ / ε`, with `δ > 0` fixed, the error can be made explicit up to
`O(ε)`:

`log (q; q)_n = (Li₂(exp (-ε n)) - π² / 6) / ε + ½ log (2π / ε) + ½ log (1 - exp (-ε n)) + O(ε)`.

This follows from `(q; q)_n = (q; q)_∞ / (q ^ (n + 1); q)_∞`, the modular transformation of
`(q; q)_∞` and the asymptotics of `(q w; q)_∞`, which are uniform for `w` in `[0, exp (-δ)]`.

## Main results

* `TauCeti.dilogExpNeg_sub_le_mul_log_qPochhammer`, `TauCeti.mul_log_qPochhammer_le`: the bounds for
  the real product `(exp (-δ); exp (-δ))_k`, for every `δ ≥ 0`.
* `TauCeti.exists_abs_log_qPochhammer_exp_neg_sub_le`: the expansion of
  `log (exp (-ε); exp (-ε))_n` up to `O(ε)`, uniformly for `ε n ≥ δ`.
* `IsPrimitiveRoot.le_log_norm_qPochhammer`, `IsPrimitiveRoot.log_norm_qPochhammer_le`: explicit
  bounds for `log ‖(q; q)_n‖`, for every `ε > 0`.
* `TauCeti.exists_abs_log_norm_qPochhammer_sub_le`: the asymptotic formula, uniformly in `n` and in
  the primitive `m`-th root of unity.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), §4.1 and §4.3; arXiv:1812.07690.
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Lemma 2.2.
-/

public section

open Real

namespace TauCeti

open Polylog

/-! ### The real product -/

/-- The logarithm of the last factor of `(exp (-δ); exp (-δ))_{k + 1}`. -/
private theorem log_qPochhammer_exp_neg_succ {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    log (qPochhammer (exp (-δ)) (exp (-δ)) (k + 1)) =
      log (qPochhammer (exp (-δ)) (exp (-δ)) k) + log (1 - exp (-(δ * (k + 1 : ℕ)))) := by
  have hexp : exp (-δ) * exp (-δ) ^ k = exp (-(δ * (k + 1 : ℕ))) := by
    rw [← pow_succ', ← exp_natCast_mul]
    ring_nf
  rw [qPochhammer_succ, hexp, log_mul (qPochhammer_exp_neg_pos hδ k).ne'
    (one_sub_exp_neg_pos (by positivity)).ne']

/-- **Lower bound for a real finite Euler product**:
`Li₂(exp (-δ k)) - π² / 6 ≤ δ log (exp (-δ); exp (-δ))_k` for `δ ≥ 0`. -/
theorem dilogExpNeg_sub_le_mul_log_qPochhammer {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dilogExpNeg (δ * k) - π ^ 2 / 6 ≤ δ * log (qPochhammer (exp (-δ)) (exp (-δ)) k) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  induction k with
  | zero => simp
  | succ k ih =>
    have h := dilogExpNeg_add_log_mul_sub_le (s := δ * (k + 1 : ℕ)) (t := δ * k)
      (by positivity) (by positivity)
    rw [log_qPochhammer_exp_neg_succ hδ, mul_add]
    push_cast at h ⊢
    linarith

/-- **Upper bound for a real finite Euler product**:
`δ log (exp (-δ); exp (-δ))_k ≤ Li₂(exp (-δ (k + 1))) - Li₂(exp (-δ))` for `δ ≥ 0`. -/
theorem mul_log_qPochhammer_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    δ * log (qPochhammer (exp (-δ)) (exp (-δ)) k) ≤
      dilogExpNeg (δ * (k + 1)) - dilogExpNeg δ := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  induction k with
  | zero => simp
  | succ k ih =>
    have h := dilogExpNeg_add_log_mul_sub_le (s := δ * (k + 1 : ℕ)) (t := δ * (k + 1 + 1))
      (by positivity) (by positivity)
    rw [log_qPochhammer_exp_neg_succ hδ, mul_add]
    push_cast at h ⊢
    linarith

/-! ### The real product in the bulk -/

/-- `log (q; q)_∞ = ½ log (2π / ε) - π² / (6 ε) + O(ε)` at `q = exp (-ε)`, for `0 < ε ≤ 1`. -/
private theorem exists_abs_log_norm_tprod_exp_neg_sub_le :
    ∃ C, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |log ‖∏' k : ℕ, (1 - (exp (-ε) : ℂ) * (exp (-ε) : ℂ) ^ k)‖ -
        (log (2 * π / ε) / 2 - π ^ 2 / (6 * ε))| ≤ C * ε := by
  refine ⟨1 / 24 + 1, fun ε hε ↦ ?_⟩
  have hε₀ := hε.1
  have hq : ‖(exp (-ε) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.2 (neg_neg_of_pos hε₀)
  have hprod : log ‖∏' k : ℕ, (1 - (exp (-ε) : ℂ) * (exp (-ε) : ℂ) ^ k)‖ =
      -log ‖partitionGenFun (exp (-ε))‖ := by
    simp_rw [← pow_succ']
    rw [← eulerFunction_eq_tprod hq, eq_neg_iff_add_eq_zero, ← log_mul
      (norm_ne_zero_iff.2 (right_ne_zero_of_mul_eq_one (partitionGenFun_mul_eulerFunction hq)))
      (norm_ne_zero_iff.2 (partitionGenFun_ne_zero hq)), ← norm_mul, mul_comm,
      partitionGenFun_mul_eulerFunction hq, norm_one, log_one]
  obtain ⟨h₁, h₂⟩ := log_partitionGenFun_exp_neg_bounds hε₀.le
  have hlog : log (2 * π / ε) = -log (ε / (2 * π)) := by rw [← log_inv, inv_div]
  -- With `s = 4π² / ε ≥ 1` the dual term is at most `4 / s = ε / π²`.
  have hs : 1 ≤ 4 * π ^ 2 / ε := by
    rw [one_le_div hε₀]
    nlinarith [hε.2, two_le_pi]
  have hdual : exp (-(4 * π ^ 2 / ε)) / (1 - exp (-(4 * π ^ 2 / ε))) ^ 2 ≤ ε := by
    set s := 4 * π ^ 2 / ε
    have h : exp (-s) ≤ (1 + s)⁻¹ := by
      rw [exp_neg]
      gcongr
      linarith [add_one_le_exp s]
    have h' : 1 / 2 ≤ 1 - exp (-s) := by
      have : (1 + s)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        linarith
      linarith
    calc exp (-s) / (1 - exp (-s)) ^ 2 ≤ s⁻¹ / (1 / 2) ^ 2 := by
          gcongr
          exact h.trans (by gcongr; linarith)
      _ = ε / π ^ 2 := by simp only [s]; field_simp; norm_num
      _ ≤ ε := div_le_self hε₀.le (by nlinarith [two_le_pi])
  rw [hprod, hlog, abs_le]
  constructor <;> linarith

/-- The estimate of `exists_abs_log_qPochhammer_exp_neg_sub_le` for `ε ≥ 1`, where every term is
`O(ε)`. -/
private theorem abs_log_qPochhammer_exp_neg_sub_le_of_one_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 1 ≤ ε)
    {n : ℕ} (hn : δ ≤ ε * n) :
    |log (qPochhammer (exp (-ε)) (exp (-ε)) n) -
      ((dilogExpNeg (ε * n) - π ^ 2 / 6) / ε + log (2 * π / ε) / 2 +
        log (1 - exp (-(ε * n))) / 2)| ≤ (π ^ 2 + 2 * π - log (1 - exp (-δ))) * ε := by
  have hε₀ : 0 < ε := one_pos.trans_le hε
  have hq := (exp_lt_one_iff.2 (neg_neg_of_pos hε₀)).le
  set L := log (qPochhammer (exp (-ε)) (exp (-ε)) n)
  have hF : 0 ≤ dilogExpNeg (ε * n) := dilogExpNeg_nonneg (by positivity)
  have hF' : dilogExpNeg (ε * n) ≤ π ^ 2 / 6 := by
    simpa using antitoneOn_dilogExpNeg Set.self_mem_Ici (Set.mem_Ici.2 (by positivity))
      (by positivity : 0 ≤ ε * n)
  have hL : L ≤ 0 := log_nonpos (qPochhammer_exp_neg_pos hε₀ n).le
    (qPochhammer_le_one (exp_pos _).le hq (exp_pos _).le hq n)
  have hL' : (dilogExpNeg (ε * n) - π ^ 2 / 6) / ε ≤ L := by
    rw [div_le_iff₀' hε₀]
    exact dilogExpNeg_sub_le_mul_log_qPochhammer hε₀.le n
  have h₁ : -(π ^ 2 / 6) ≤ (dilogExpNeg (ε * n) - π ^ 2 / 6) / ε := by
    rw [le_div_iff₀ hε₀]
    nlinarith [sq_nonneg π]
  have h₃ : log (2 * π / ε) = log (2 * π) - log ε := log_div (by positivity) hε₀.ne'
  have h₄ : 0 ≤ log (2 * π) := log_nonneg (by linarith [two_le_pi])
  have h₅ : log (1 - exp (-δ)) ≤ log (1 - exp (-(ε * n))) :=
    log_le_log (one_sub_exp_neg_pos hδ) (by gcongr)
  have h₆ : log (1 - exp (-(ε * n))) ≤ 0 :=
    log_nonpos (one_sub_exp_neg_pos (hδ.trans_le hn)).le (sub_le_self _ (exp_pos _).le)
  have h₇ : (π ^ 2 + 2 * π - log (1 - exp (-δ))) ≤ (π ^ 2 + 2 * π - log (1 - exp (-δ))) * ε :=
    le_mul_of_one_le_right (by nlinarith [two_le_pi]) hε
  have h₈ : ε * 1 ≤ ε * (π ^ 2 + 2 * π - log (1 - exp (-δ))) := by
    gcongr
    nlinarith [two_le_pi]
  rw [h₃, abs_le]
  constructor <;> linarith [log_nonneg hε, log_le_sub_one_of_pos hε₀,
    log_le_sub_one_of_pos (by positivity : 0 < 2 * π), sq_nonneg π]

/-- `log (q ^ (n + 1); q)_∞ = -Li₂(exp (-ε n)) / ε - ½ log (1 - exp (-ε n)) + O(ε)` at
`q = exp (-ε)`, uniformly for `ε n ≥ δ`. -/
private theorem exists_abs_log_norm_tprod_tail_sub_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ ε > 0, ∀ n : ℕ, δ ≤ ε * n →
      ∏' k : ℕ, (1 - (exp (-ε) : ℂ) * (exp (-ε) : ℂ) ^ n * (exp (-ε) : ℂ) ^ k) ≠ 0 ∧
      |log ‖∏' k : ℕ, (1 - (exp (-ε) : ℂ) * (exp (-ε) : ℂ) ^ n * (exp (-ε) : ℂ) ^ k)‖ -
        (-(dilogExpNeg (ε * n) / ε) - log (1 - exp (-(ε * n))) / 2)| ≤ C * ε := by
  obtain ⟨C, hC⟩ := exists_tprod_one_sub_exp_neg_mul_eq
    (K := (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc 0 (exp (-δ)))
    (isCompact_Icc.image Complex.continuous_ofReal) (by
      rintro _ ⟨x, hx, rfl⟩
      have : 0 < 1 - x := by linarith [hx.2, one_sub_exp_neg_pos hδ]
      rw [Set.mem_ofPred_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.2 this)
  refine ⟨C, fun ε hε n hn ↦ ?_⟩
  obtain ⟨R, hR, htail⟩ := hC (exp (-(ε * n)) : ℝ)
    ⟨_, ⟨(exp_pos _).le, exp_le_exp.2 (neg_le_neg hn)⟩, rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ ε hε
  have hpow : (exp (-ε) : ℂ) ^ n = (exp (-(ε * n)) : ℝ) := by
    rw [← Complex.ofReal_pow, ← exp_natCast_mul]
    ring_nf
  have hlog : Complex.log (1 - (exp (-(ε * n)) : ℝ)) = (log (1 - exp (-(ε * n))) : ℝ) := by
    rw [Complex.ofReal_log (one_sub_exp_neg_pos (hδ.trans_le hn)).le, Complex.ofReal_sub,
      Complex.ofReal_one]
  have hhalf : ((1 : ℂ) / 2 - (1 : ℝ)) = ((-1 / 2 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [mul_one] at htail
  rw [hpow, htail]
  refine ⟨Complex.exp_ne_zero _, le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm R).trans hR)⟩
  rw [Complex.norm_exp, log_exp, dilogExpNeg_def, hlog, hhalf, Complex.add_re, Complex.add_re,
    Complex.neg_re, Complex.div_ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  ring

/-- **Finite Euler products as `q → 1`, in the bulk.** Fix `δ > 0`. For `ε > 0` and every `n`
with `δ ≤ ε n`,

`log (q; q)_n = (Li₂(exp (-ε n)) - π² / 6) / ε + ½ log (2π / ε) + ½ log (1 - exp (-ε n)) + O(ε)`

at `q = exp (-ε)`, where the constant in `O(ε)` only depends on `δ`. -/
theorem exists_abs_log_qPochhammer_exp_neg_sub_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ ε > 0, ∀ n : ℕ, δ ≤ ε * n →
      |log (qPochhammer (exp (-ε)) (exp (-ε)) n) -
        ((dilogExpNeg (ε * n) - π ^ 2 / 6) / ε + log (2 * π / ε) / 2 +
          log (1 - exp (-(ε * n))) / 2)| ≤ C * ε := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_log_norm_tprod_exp_neg_sub_le
  obtain ⟨C₂, hC₂⟩ := exists_abs_log_norm_tprod_tail_sub_le hδ
  refine ⟨max (C₁ + C₂) (π ^ 2 + 2 * π - log (1 - exp (-δ))), fun ε hε₀ n hn ↦ ?_⟩
  rcases le_total 1 ε with hε₁ | hε₁
  · exact (abs_log_qPochhammer_exp_neg_sub_le_of_one_le hδ hε₁ hn).trans
      (by gcongr; exact le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀.le)
  have hq : ‖(exp (-ε) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.2 (neg_neg_of_pos hε₀)
  have hP := qPochhammer_exp_neg_pos hε₀ n
  obtain ⟨htail, h₂⟩ := hC₂ ε hε₀ n hn
  have hsplit : log (qPochhammer (exp (-ε)) (exp (-ε)) n) =
      log ‖∏' k : ℕ, (1 - (exp (-ε) : ℂ) * (exp (-ε) : ℂ) ^ k)‖ -
        log ‖∏' k : ℕ, (1 - (exp (-ε) : ℂ) * (exp (-ε) : ℂ) ^ n * (exp (-ε) : ℂ) ^ k)‖ := by
    rw [tprod_one_sub_mul_pow_eq_qPochhammer_mul hq _ n, norm_mul, ← Complex.ofReal_qPochhammer,
      Complex.norm_real, norm_of_nonneg hP.le, log_mul hP.ne' (norm_ne_zero_iff.2 htail),
      add_sub_cancel_right]
  have h₁ := abs_le.1 (hC₁ ε ⟨hε₀, hε₁⟩)
  replace h₂ := abs_le.1 h₂
  have e : π ^ 2 / (6 * ε) = π ^ 2 / 6 / ε := by field_simp
  rw [hsplit, sub_div, abs_le, ← e]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-! ### Roots of unity -/

variable {m : ℕ} {ζ : ℂ} {ε : ℝ}

/-- `exp (-ε / m) ^ m² = exp (-m ε)`. -/
private theorem exp_neg_div_pow_sq (hm : m ≠ 0) (ε : ℝ) :
    exp (-(ε / m)) ^ m ^ 2 = exp (-(m * ε)) := by
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  field_simp

private theorem norm_qPochhammer_radial_pos (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (hε : 0 < ε)
    (n : ℕ) :
    0 < ‖qPochhammer (ζ * (exp (-(ε / m)) : ℝ)) (ζ * (exp (-(ε / m)) : ℝ)) n‖ := by
  have hq : ‖ζ * (exp (-(ε / m)) : ℝ)‖ < 1 := by
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm, one_mul, Complex.norm_real,
      norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  exact norm_pos_iff.2 (qPochhammer_ne_zero_of_norm_lt_one hq hq.le n)

/-- **Lower bound for the modulus of a finite Euler product near a root of unity.** Let `ζ` be a
primitive `m`-th root of unity and `q = ζ exp (-ε / m)` with `ε > 0`. Then

`(Li₂(exp (-ε n)) - π² / 6) / (m ε) - (m² + m log m) ≤ log ‖(q; q)_n‖`.

The error term does not depend on `ε` or `n`. -/
theorem _root_.IsPrimitiveRoot.le_log_norm_qPochhammer (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0)
    (hε : 0 < ε) (n : ℕ) :
    (dilogExpNeg (ε * n) - π ^ 2 / 6) / (m * ε) - (m ^ 2 + m * log m) ≤
      log ‖qPochhammer (ζ * (exp (-(ε / m)) : ℝ)) (ζ * (exp (-(ε / m)) : ℝ)) n‖ := by
  have hδ : 0 < m * ε := by positivity
  have hP := qPochhammer_exp_neg_pos hδ (n / m)
  have hblock := hζ.exp_neg_div_mul_qPochhammer_le_norm hm (exp_pos (-(ε / m))).le
    (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) n
  rw [exp_neg_div_pow_sq hm] at hblock
  have hlog := log_le_log (by positivity) hblock
  rw [log_mul (by positivity) hP.ne', log_div (exp_ne_zero _) (by positivity), log_exp,
    log_pow] at hlog
  -- `F(ε n) ≤ F(m ε ⌊n / m⌋)`, as `F` is decreasing.
  have hF : dilogExpNeg (ε * n) ≤ dilogExpNeg (m * ε * (n / m : ℕ)) := by
    refine antitoneOn_dilogExpNeg (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) ?_
    rw [mul_comm (m : ℝ), mul_assoc]
    gcongr
    exact_mod_cast Nat.mul_div_le n m
  have hreal : (dilogExpNeg (ε * n) - π ^ 2 / 6) / (m * ε) ≤
      log (qPochhammer (exp (-(m * ε))) (exp (-(m * ε))) (n / m)) := by
    rw [div_le_iff₀' hδ]
    linarith [dilogExpNeg_sub_le_mul_log_qPochhammer hδ.le (n / m)]
  linarith

/-- **Upper bound for the modulus of a finite Euler product near a root of unity.** Let `ζ` be a
primitive `m`-th root of unity and `q = ζ exp (-ε / m)` with `ε > 0`. Then

`log ‖(q; q)_n‖ ≤ (Li₂(exp (-ε n)) - π² / 6) / (m ε) + (m² + m log 2 + π² / 6 + log (1 + 1 / ε))`.

The error term does not depend on `n`. -/
theorem _root_.IsPrimitiveRoot.log_norm_qPochhammer_le (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0)
    (hε : 0 < ε) (n : ℕ) :
    log ‖qPochhammer (ζ * (exp (-(ε / m)) : ℝ)) (ζ * (exp (-(ε / m)) : ℝ)) n‖ ≤
      (dilogExpNeg (ε * n) - π ^ 2 / 6) / (m * ε) +
        (m ^ 2 + m * log 2 + π ^ 2 / 6 + log (1 + 1 / ε)) := by
  have hm₁ : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hm)
  have hδ : 0 < m * ε := by positivity
  have hP := qPochhammer_exp_neg_pos hδ (n / m)
  have hblock := hζ.norm_qPochhammer_le_mul_qPochhammer hm (exp_pos (-(ε / m))).le
    (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) n
  rw [exp_neg_div_pow_sq hm] at hblock
  have hlog := log_le_log (norm_qPochhammer_radial_pos hζ hm hε n) hblock
  rw [log_mul (by positivity) hP.ne', log_mul (by positivity) (exp_ne_zero _), log_exp,
    log_pow] at hlog
  -- `F(m ε (⌊n / m⌋ + 1)) ≤ F(ε n)`, as `F` is decreasing.
  have hF : dilogExpNeg (m * ε * ((n / m : ℕ) + 1)) ≤ dilogExpNeg (ε * n) := by
    refine antitoneOn_dilogExpNeg (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) ?_
    rw [mul_comm (m : ℝ), mul_assoc]
    gcongr
    exact_mod_cast (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hm)).le
  -- The singularity of `F` at `0` contributes the term `log (1 + 1 / ε)`.
  have hgap : π ^ 2 / 6 - dilogExpNeg (m * ε) ≤ m * ε * (π ^ 2 / 6 + log (1 + 1 / ε)) := by
    refine (pi_sq_div_six_sub_dilogExpNeg_le hδ.le).trans ?_
    gcongr
    exact le_mul_of_one_le_left hε.le hm₁
  have hreal : log (qPochhammer (exp (-(m * ε))) (exp (-(m * ε))) (n / m)) ≤
      (dilogExpNeg (ε * n) - π ^ 2 / 6) / (m * ε) + (π ^ 2 / 6 + log (1 + 1 / ε)) := by
    rw [← sub_le_iff_le_add, le_div_iff₀' hδ, mul_sub]
    linarith [mul_log_qPochhammer_le hδ.le (n / m)]
  linarith

/-- **The modulus of finite Euler products near a root of unity.** For `m ≠ 0` there is a constant
`C` such that for every primitive `m`-th root of unity `ζ`, every `0 < ε ≤ 1` and every `n`, the
finite Euler product at `q = ζ exp (-ε / m)` satisfies

`|log ‖(q; q)_n‖ - (Li₂(exp (-ε n)) - π² / 6) / (m ε)| ≤ C (1 + |log ε|)`. -/
theorem exists_abs_log_norm_qPochhammer_sub_le (hm : m ≠ 0) :
    ∃ C, ∀ ζ : ℂ, IsPrimitiveRoot ζ m → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ,
      |log ‖qPochhammer (ζ * (exp (-(ε / m)) : ℝ)) (ζ * (exp (-(ε / m)) : ℝ)) n‖ -
        (dilogExpNeg (ε * n) - π ^ 2 / 6) / (m * ε)| ≤ C * (1 + |log ε|) := by
  have hm₁ : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hm)
  have hlogm : 0 ≤ m * log m := mul_nonneg m.cast_nonneg (log_nonneg hm₁)
  have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
  refine ⟨m ^ 2 + m * log m + m * log 2 + π ^ 2 / 6 + log 2 + 1, fun ζ hζ ε hε n ↦ ?_⟩
  have hlogε : log (1 + 1 / ε) ≤ log 2 + |log ε| := by
    have h : 1 + 1 / ε ≤ 2 * ε⁻¹ := by
      rw [one_div, two_mul]
      gcongr
      exact (one_le_inv₀ hε.1).2 hε.2
    refine (log_le_log (by have := hε.1; positivity) h).trans ?_
    rw [log_mul two_ne_zero (inv_ne_zero hε.1.ne'), log_inv]
    gcongr
    exact neg_le_abs _
  have hlo := hζ.le_log_norm_qPochhammer hm hε.1 n
  have hup := hζ.log_norm_qPochhammer_le hm hε.1 n
  have hmul : 0 ≤ (m ^ 2 + m * log m + m * log 2 + π ^ 2 / 6 + log 2) * |log ε| := by positivity
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg (log ε), mul_nonneg m.cast_nonneg hlog2, sq_nonneg π,
    sq_nonneg (m : ℝ)]

end TauCeti
