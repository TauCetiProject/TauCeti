/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The choice of parameters for the Schneider–Lang criterion

The direct proof of the criterion of Schneider and Lang on `ℂ^d₀ × (ℂˣ)^d₁` reduces, through
`TauCeti.SchneiderLang.exists_forall_false_auxiliaryExponent`, to a purely numerical statement:
for the fixed data `n`, `d₀`, `d₁`, a Liouville constant `c₁` and the sizes
`X = ∑ᵢ ∑_v ‖x_{i,v}‖`, `Y = ∑ⱼ ‖yⱼ‖` and `B` (with `‖z‖ ≤ B ‖∑ⱼ zⱼ yⱼ‖`), there are integer
parameters `T₀, T₁, S₀, S₁` and real constants satisfying Waldschmidt's conditions (4.15), (4.17)
and (4.18) and the comparison condition that replaces his (4.19). This file proves that such
parameters exist as soon as `n < d₀ + d₁` (`TauCeti.SchneiderLang.exists_parameters`); this is
where the hypothesis `n < d₀ + d₁` of the criterion is used.

The choice differs from Waldschmidt's step 6. We take `E = e`, so that `log E = 1`, and a large
`m` with
* `T₀ = T₁ = 2 ^ (m n) - 1`, so that `L = (T₀ + 1) ^ d₀ (T₁ + 1) ^ d₁ = 2 ^ (m n (d₀ + d₁))` and
  `L ^ (1 / n) = 2 ^ (m (d₀ + d₁)) ≥ 2 ^ m (T₁ + 1)`;
* `S₁ = K m` for a constant `K` depending only on the fixed data, and
  `S₀ = ⌈c₈ L ^ (1 / n) / S₁⌉`.
Every condition then compares a polynomial of degree at most `2` in `m` with `2 ^ m`. For the
comparison condition, given the first nonvanishing order `M ≥ S₀`, the radius parameter is
`E' = exp (4 + 4 n log M / S₁)`: the factor `exp 4` pays for the coefficient budget `N` and the
factor `M ^ (4 n / S₁)` for the term `M log M` coming from `σ! ≤ M ^ M`.

## Main results

* `TauCeti.SchneiderLang.exists_parameters`: for `0 < n < d₀ + d₁` and `c₁ > 0` there are
  parameters satisfying every numerical hypothesis of
  `TauCeti.SchneiderLang.exists_forall_false_auxiliaryExponent`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.6, step 6, pp. 140–141.
-/

public section

open Filter

namespace TauCeti.SchneiderLang

/-- The integer part `⌊M / n⌋ S₁` is at least `M S₁ / (2 n)` when `M ≥ n > 0`. -/
private theorem mul_div_le_natCast_div_mul {n M S₁ : ℕ} (hn : 0 < n) (hM : n ≤ M) :
    (M * S₁ / (2 * n) : ℝ) ≤ ((M / n * S₁ : ℕ) : ℝ) := by
  have h1 : 1 ≤ M / n := (Nat.one_le_div_iff hn).2 hM
  have h2 := Nat.div_add_mod M n
  have h3 := Nat.mod_lt M hn
  have h : (M : ℝ) ≤ 2 * n * (M / n : ℕ) := by exact_mod_cast (by nlinarith : M ≤ 2 * n * (M / n))
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [(Nat.cast_nonneg S₁ : (0 : ℝ) ≤ S₁)]

/-- `log (1 + C eˡ) ≤ C + ℓ` for `C, ℓ ≥ 0`. -/
private theorem log_one_add_mul_exp_le {C ℓ : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) :
    Real.log (1 + C * Real.exp ℓ) ≤ C + ℓ := by
  have hE1 := Real.one_le_exp hℓ
  calc Real.log (1 + C * Real.exp ℓ) ≤ Real.log ((1 + C) * Real.exp ℓ) :=
        Real.log_le_log (by positivity) (by nlinarith)
    _ = Real.log (1 + C) + ℓ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    _ ≤ C + ℓ := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + C)]

/-- If `0 ≤ θ ≤ 1`, `θ log S₀ ≤ 1` and `e (A + 1) ≤ S₀ ≤ M` with `A ≥ 0`, then
`A M ^ θ = A exp (θ log M) ≤ M`. -/
private theorem mul_exp_mul_log_le {A θ S₀ M : ℝ} (hA : 0 ≤ A) (hθ1 : θ ≤ 1)
    (hθS₀ : θ * Real.log S₀ ≤ 1) (h : Real.exp 1 * (A + 1) ≤ S₀) (hM : S₀ ≤ M) :
    A * Real.exp (θ * Real.log M) ≤ M := by
  have hS₀ : 0 < S₀ := (by positivity : 0 < Real.exp 1 * (A + 1)).trans_le h
  have hlogA : 1 + Real.log (A + 1) ≤ Real.log S₀ := by
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
  have : (1 - θ) * Real.log S₀ ≤ (1 - θ) * Real.log M :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hS₀ hM) (by linarith)
  have key : Real.log (A + 1) + θ * Real.log M ≤ Real.log M := by linarith
  calc A * Real.exp (θ * Real.log M) ≤ (A + 1) * Real.exp (θ * Real.log M) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (Real.log (A + 1) + θ * Real.log M) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ Real.exp (Real.log M) := Real.exp_le_exp.2 key
    _ = M := Real.exp_log (hS₀.trans_le hM)

/-- **The comparison condition**, from explicit inequalities between the parameters. With
`E' = exp (4 + θ log M)` and `θ = 4 n / S₁`, the right-hand side `⌊M / n⌋ S₁ log E'` is at least
`2 M S₁ / n + 2 M log M`, and each hypothesis bounds a group of terms of the left-hand side. -/
private theorem exists_comparison {n d₀ T S₀ S₁ M : ℕ} {c₁ N X Y B Lg : ℝ}
    (hn : 0 < n) (hc₁ : 0 < c₁) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hN : (c₁ + 1) * N ≤ S₀ * S₁ / (2 * n))
    (hT : 2 * n * c₁ * Real.log T ≤ S₁)
    (hS₁ : 4 * n ≤ S₁) (hS₁S₀ : S₁ ≤ S₀) (hnS₀ : n ≤ S₀)
    (hθ : 4 * n * Real.log S₀ ≤ S₁)
    (h₁ : 2 * T * (c₁ + d₀) ≤ S₀)
    (h₂ : T * (c₁ + c₁ * S₁ + d₀ * (18 ^ n * (S₁ + B) * Y) + 4 * d₀) + Lg ≤ S₀ * S₁ / (4 * n))
    (h₃ : Real.exp 1 * (4 * n * T * X * (18 ^ n * (S₁ + B) * Y) * Real.exp 4 + 1) ≤ S₀)
    (hM : S₀ ≤ M) :
    ∃ E' : ℝ, 1 ≤ E' ∧
      c₁ * (N + M * Real.log T + T * Real.log (S₁ + M) + T * S₁) + M * Real.log M + Lg + N +
          d₀ * T * Real.log (1 + 18 ^ n * E' * (S₁ + B) * Y) +
          T * X * (18 ^ n * E' * (S₁ + B) * Y) <
        ((M / n * S₁ : ℕ) : ℝ) * Real.log E' := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hS₁' : (4 * n : ℝ) ≤ S₁ := by exact_mod_cast hS₁
  have hS₁0 : (0 : ℝ) < S₁ := by linarith
  have hS₀M : (S₀ : ℝ) ≤ M := by exact_mod_cast hM
  have hS₀1 : (1 : ℝ) ≤ S₀ := by exact_mod_cast hn.trans_le hnS₀
  have hS₁S₀' : (S₁ : ℝ) ≤ S₀ := by exact_mod_cast hS₁S₀
  have hM1 : (1 : ℝ) ≤ M := hS₀1.trans hS₀M
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  set C₀ : ℝ := 18 ^ n * (S₁ + B) * Y with hC₀
  have : 0 ≤ C₀ := by positivity
  -- The radius parameter `E' = exp (4 + θ log M)` with `θ = 4 n / S₁ ≤ 1`.
  set θ : ℝ := 4 * n / S₁ with hθdef
  have : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hS₁0).2 hS₁'
  set ℓ : ℝ := 4 + θ * Real.log M with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  refine ⟨Real.exp ℓ, Real.one_le_exp hℓ0, ?_⟩
  rw [Real.log_exp]
  -- The right-hand side is at least `(M S₁ / (2 n)) ℓ = 2 M S₁ / n + 2 M log M`.
  have hRHS : (M * S₁ / (2 * n) : ℝ) * ℓ ≤ ((M / n * S₁ : ℕ) : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (mul_div_le_natCast_div_mul hn (hnS₀.trans hM)) hℓ0
  have hRHS' : (M * S₁ / (2 * n) : ℝ) * ℓ = 2 * (M * S₁ / n) + 2 * (M * Real.log M) := by
    rw [hℓ, hθdef]
    field_simp
    ring
  -- `log (1 + C₀ E') ≤ C₀ + ℓ`.
  have hlog1 : Real.log (1 + 18 ^ n * Real.exp ℓ * (S₁ + B) * Y) ≤ C₀ + ℓ := by
    have := log_one_add_mul_exp_le (by positivity : 0 ≤ C₀) hℓ0
    rwa [hC₀, show (18 : ℝ) ^ n * (S₁ + B) * Y * Real.exp ℓ =
      18 ^ n * Real.exp ℓ * (S₁ + B) * Y by ring] at this
  -- `log (S₁ + M) ≤ 1 + log M`.
  have hlog2 : Real.log (S₁ + M) ≤ 1 + Real.log M := by
    have : (S₁ + M : ℝ) ≤ Real.exp 1 * M := by
      nlinarith [Real.exp_one_gt_d9]
    calc Real.log (S₁ + M) ≤ Real.log (Real.exp 1 * M) := Real.log_le_log (by positivity) this
      _ = 1 + Real.log M := by rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  -- `T X C₀ E' ≤ M / (4 n)`, from `e (A + 1) ≤ S₀ ≤ M` with `A = 4 n T X C₀ e⁴`.
  have hlog3 : 4 * n * T * X * C₀ * Real.exp ℓ ≤ M := by
    have hθS₀ : θ * Real.log S₀ ≤ 1 := by
      rw [hθdef, div_mul_eq_mul_div, div_le_one hS₁0]
      exact hθ
    have := mul_exp_mul_log_le (by positivity) hθ1 hθS₀ h₃ hS₀M
    rwa [hℓ, Real.exp_add, ← mul_assoc]
  -- Collect the bounds for the terms of the left-hand side.
  have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg d₀
  have hQ : (S₀ * S₁ / (2 * n) : ℝ) ≤ M * S₁ / (2 * n) := by gcongr
  have hQ4 : (S₀ * S₁ / (4 * n) : ℝ) ≤ M * S₁ / (4 * n) := by gcongr
  have hb₁ : c₁ * (M * Real.log T) ≤ M * S₁ / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ M)
    linarith
  have hb₂ : c₁ * T * Real.log (S₁ + M) ≤ c₁ * T * (1 + Real.log M) :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hb₃ : d₀ * T * Real.log (1 + 18 ^ n * Real.exp ℓ * (S₁ + B) * Y) ≤
      d₀ * T * (C₀ + 4 + Real.log M) := by
    refine (mul_le_mul_of_nonneg_left hlog1 (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : θ * Real.log M ≤ Real.log M := mul_le_of_le_one_left hlogM hθ1
    linarith
  have hb₄ : T * (c₁ + d₀) * Real.log M ≤ M / 2 * Real.log M :=
    mul_le_mul_of_nonneg_right (by linarith) hlogM
  have hb₅ : T * X * (18 ^ n * Real.exp ℓ * (S₁ + B) * Y) ≤ M * S₁ / (4 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have : T * X * (18 ^ n * Real.exp ℓ * (S₁ + B) * Y) * (4 * n) =
        4 * n * T * X * C₀ * Real.exp ℓ := by
      rw [hC₀]
      ring
    rw [this]
    exact hlog3.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hpos : (0 : ℝ) < M * S₁ / n := by positivity
  have hsplit : (M * S₁ / (2 * n) : ℝ) = 2 * (M * S₁ / (4 * n)) := by
    field_simp
    ring
  have hsplit' : (M * S₁ / n : ℝ) = 2 * (M * S₁ / (2 * n)) := by
    field_simp
  have hMlog : 0 ≤ (M : ℝ) * Real.log M := mul_nonneg (by positivity) hlogM
  linarith

/-- Every quadratic `a m²` is eventually at most `2 ^ m`. -/
private theorem eventually_mul_sq_le_two_pow (a : ℝ) : ∀ᶠ m : ℕ in atTop, a * m ^ 2 ≤ 2 ^ m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < (|a| + 1)⁻¹))
  filter_upwards [h] with m hm
  rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hm
  nlinarith [le_abs_self a, sq_nonneg (m : ℝ)]

/-- Condition (4.15) for `E = e`, `T ≤ P`, `S₁ = K m` and `P 2 ^ m ≤ Λ`, from
`4 K c₂ X' m² ≤ c₃ 2 ^ m`. -/
private theorem le_of_mul_sq_le_two_pow_of_eq_mul {T S₁ : ℕ} {P W Λ c₂ c₃ X' K m : ℝ}
    (hTP : (T : ℝ) ≤ P) (hS₁ : (S₁ : ℝ) = K * m) (hS₁1 : 1 ≤ (S₁ : ℝ)) (hPW : P * W ≤ Λ)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hX' : 0 < X') (hm : 1 ≤ m) (hK : 0 ≤ K)
    (hA : 4 * K * c₂ * X' / c₃ * m ^ 2 ≤ W) :
    T * Real.log (S₁ * Real.exp 1) + T * S₁ * Real.exp 1 ≤
      c₃ / (c₂ * X') * Λ * Real.log (Real.exp 1) := by
  rw [Real.log_exp, mul_one, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hP0 : 0 ≤ P := hT0.trans hTP
  have h1 : Real.log S₁ + 1 ≤ S₁ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S₁)]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hL : T * (Real.log S₁ + 1) + T * S₁ * Real.exp 1 ≤ 4 * P * (K * m) := by
    have h₁ : T * (Real.log S₁ + 1) ≤ T * S₁ := mul_le_mul_of_nonneg_left h1 hT0
    have h₂ : T * S₁ * Real.exp 1 ≤ T * S₁ * 3 := mul_le_mul_of_nonneg_left he (by positivity)
    have h₃ : (T : ℝ) * S₁ ≤ P * S₁ := mul_le_mul_of_nonneg_right hTP (by positivity)
    rw [← hS₁]
    linarith
  have hW : 4 * K * m * (c₂ * X') ≤ c₃ * W := by
    have hmm : m ≤ m ^ 2 := by nlinarith
    have : 4 * K * c₂ * X' / c₃ * m ≤ W :=
      (mul_le_mul_of_nonneg_left hmm (by positivity)).trans hA
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₃] at this
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (T * (Real.log S₁ + 1) + T * S₁ * Real.exp 1) * (c₂ * X')
      ≤ 4 * P * (K * m) * (c₂ * X') := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = P * (4 * K * m * (c₂ * X')) := by ring
    _ ≤ P * (c₃ * W) := mul_le_mul_of_nonneg_left hW hP0
    _ = c₃ * (P * W) := by ring
    _ ≤ c₃ * Λ := mul_le_mul_of_nonneg_left hPW hc₃.le

/-- Condition (4.17) for `E = e`, `1 ≤ T ≤ P`, `S₁ = K m`, `S₀ < c₈ Λ / S₁ + 1` and
`P 2 ^ m ≤ Λ`, from logarithmic bounds and `2 c₇ (κ + κ₂ + 3 K) m² ≤ 2 ^ m`. -/
private theorem lt_of_mul_sq_le_two_pow_of_eq_mul {T S₀ S₁ : ℕ} {P W Λ c₇ c₈ κ κ₂ K m : ℝ}
    (hT1 : 1 ≤ (T : ℝ)) (hTP : (T : ℝ) ≤ P) (hS₁ : (S₁ : ℝ) = K * m) (hS₁1 : 1 ≤ (S₁ : ℝ))
    (hS₀1 : 1 ≤ (S₀ : ℝ)) (hS₀ : (S₀ : ℝ) < c₈ * Λ / S₁ + 1) (hPW : P * W ≤ Λ) (hW : 0 < W)
    (hc₇ : 0 < c₇) (hc₈ : 0 < c₈) (hκ : 0 ≤ κ) (hm : 1 ≤ m) (hK : 4 * c₇ * c₈ * κ ≤ K)
    (hlog₁ : Real.log (S₀ * T) ≤ m * κ) (hlog₂ : Real.log (S₀ * S₁ * Real.exp 1) ≤ m * κ₂)
    (hC : 2 * c₇ * (κ + κ₂ + 3 * K) * m ^ 2 ≤ W) :
    c₇ * (S₀ * Real.log (S₀ * T) + T * Real.log (S₀ * S₁ * Real.exp 1) + T * S₁ * Real.exp 1) <
      Λ * Real.log (Real.exp 1) := by
  rw [Real.log_exp, mul_one]
  have hP1 : 1 ≤ P := hT1.trans hTP
  have hΛ : 0 < Λ := (by positivity : 0 < P * W).trans_le hPW
  have hK0 : 0 < K := by
    rcases (mul_pos_iff.1 (by linarith : 0 < K * m)) with h | h
    · exact h.1
    · linarith
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlog₁0 : 0 ≤ Real.log (S₀ * T) := Real.log_nonneg (by nlinarith)
  have hlog₂0 : 0 ≤ Real.log (S₀ * S₁ * Real.exp 1) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS₀1 hS₁1)
      (Real.one_le_exp zero_le_one))
  -- The term `S₀ log (S₀ T)`.
  have h₁ : S₀ * Real.log (S₀ * T) ≤ c₈ * Λ * κ / K + m * κ := by
    calc S₀ * Real.log (S₀ * T) ≤ (c₈ * Λ / S₁ + 1) * (m * κ) :=
          mul_le_mul hS₀.le hlog₁ hlog₁0 (by positivity)
      _ = c₈ * Λ * κ / K + m * κ := by
          rw [hS₁]
          field_simp
  have h₁' : c₇ * (c₈ * Λ * κ / K) ≤ Λ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hK0 (by norm_num)]
    have := mul_le_mul_of_nonneg_right hK hΛ.le
    linarith
  -- The terms `T log (S₀ S₁ e)` and `T S₁ e`.
  have h₂ : T * Real.log (S₀ * S₁ * Real.exp 1) ≤ P * (m * κ₂) :=
    mul_le_mul hTP hlog₂ hlog₂0 (by linarith)
  have h₃ : T * S₁ * Real.exp 1 ≤ P * (3 * K * m) := by
    rw [hS₁]
    have : (T : ℝ) * (K * m) ≤ P * (K * m) := mul_le_mul_of_nonneg_right hTP (by positivity)
    have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ T * (K * m))
    linarith
  have h₄ : m * κ ≤ P * (m * κ) := le_mul_of_one_le_left (by positivity) hP1
  have h₅ : c₇ * (P * (m * κ) + P * (m * κ₂) + P * (3 * K * m)) ≤ Λ / 2 := by
    have hmm : m ≤ m ^ 2 := by nlinarith
    have : 2 * c₇ * (κ + κ₂ + 3 * K) * m ≤ W :=
      (mul_le_mul_of_nonneg_left hmm (by nlinarith)).trans hC
    have : c₇ * (P * (m * κ) + P * (m * κ₂) + P * (3 * K * m)) =
        P * (2 * c₇ * (κ + κ₂ + 3 * K) * m) / 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left ‹2 * c₇ * (κ + κ₂ + 3 * K) * m ≤ W› (by linarith : 0 ≤ P)
    linarith
  nlinarith

/-- The constant terms of the comparison condition are at most `S₀ S₁ / (4 n)`, for `T ≤ P`,
`S₁ = K m`, `c₈ Λ ≤ S₀ S₁`, `P W ≤ Λ`, `Lg ≤ n m d` and `4 n C₁ m² ≤ c₈ W`. -/
private theorem add_le_div_of_mul_sq_le {n d₀ T S₀ S₁ : ℕ} {c₁ c₈ Y B Λ Lg P W K m d C₁ : ℝ}
    (hn : 0 < n) (hc₁ : 0 < c₁) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hc₈ : 0 < c₈) (hP1 : 1 ≤ P)
    (hTP : (T : ℝ) ≤ P) (hS₁ : (S₁ : ℝ) = K * m) (hm : 1 ≤ m) (hK0 : 0 ≤ K) (hPW : P * W ≤ Λ)
    (hS₀S₁ : c₈ * Λ ≤ S₀ * S₁) (hLg : Lg ≤ n * (m * d)) (hd : 0 ≤ d)
    (hC₁ : C₁ = c₁ + c₁ * K + d₀ * (18 ^ n * (K + B) * Y) + 4 * d₀ + n * d)
    (hG : 4 * n * C₁ / c₈ * m ^ 2 ≤ W) :
    T * (c₁ + c₁ * S₁ + d₀ * (18 ^ n * (S₁ + B) * Y) + 4 * d₀) + Lg ≤ S₀ * S₁ / (4 * n) := by
  have hP0 : 0 ≤ P := by linarith
  have hd₀ : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg d₀
  have hmm : m ≤ m ^ 2 := by nlinarith
  have hcW : c₈ * (P * W) ≤ c₈ * Λ := mul_le_mul_of_nonneg_left hPW hc₈.le
  have hG' : 4 * n * (C₁ * m ^ 2) ≤ c₈ * W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₈] at hG
    linarith
  have hin : c₁ + c₁ * S₁ + d₀ * (18 ^ n * (S₁ + B) * Y) + 4 * d₀ ≤
      m * (c₁ + c₁ * K + d₀ * (18 ^ n * (K + B) * Y) + 4 * d₀) := by
    have hKB : (S₁ : ℝ) + B ≤ m * (K + B) := by
      rw [hS₁]
      nlinarith
    have e1 := mul_le_mul_of_nonneg_left hKB (by positivity : (0 : ℝ) ≤ d₀ * 18 ^ n * Y)
    have e2 := mul_le_mul_of_nonneg_left hm hc₁.le
    have e3 := mul_le_mul_of_nonneg_left hm hd₀
    rw [hS₁] at e1 ⊢
    linarith
  have h1 := mul_le_mul hTP hin (by positivity) hP0
  have h2 : Lg ≤ P * (m * (n * d)) := by
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ m * (n * d)) hP1
    linarith
  have h3 : P * (m * C₁) ≤ P * (m ^ 2 * C₁) := by
    have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmm hC₁0) hP0
  have h4 : P * (m ^ 2 * C₁) ≤ c₈ * Λ / (4 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hG' hP0
    linarith
  have h5 := div_le_div_of_nonneg_right hS₀S₁ (by positivity : (0 : ℝ) ≤ 4 * n)
  have h6 : P * (m * C₁) = P * (m * (c₁ + c₁ * K + d₀ * (18 ^ n * (K + B) * Y) + 4 * d₀)) +
      P * (m * (n * d)) := by
    rw [hC₁]
    ring
  linarith


/-- The condition `e (4 n T X C₀ e⁴ + 1) ≤ S₀` with `C₀ = 18ⁿ (S₁ + B) Y`, for `T ≤ P`,
`S₁ = K m`, `c₈ Λ / S₁ ≤ S₀`, `P W ≤ Λ` and `K e C₂ m² ≤ c₈ W`. -/
private theorem exp_one_mul_le_of_mul_sq_le {n T S₀ S₁ : ℕ} {c₈ X Y B Λ P W K m C₂ : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hc₈ : 0 < c₈) (hP1 : 1 ≤ P) (hTP : (T : ℝ) ≤ P)
    (hS₁ : (S₁ : ℝ) = K * m) (hm : 1 ≤ m) (hS₁0 : 0 < (S₁ : ℝ))
    (hPW : P * W ≤ Λ) (hS₀lo : c₈ * Λ / S₁ ≤ S₀)
    (hC₂ : C₂ = 4 * n * X * (18 ^ n * (K + B) * Y) * Real.exp 4 + 1)
    (hH : K * Real.exp 1 * C₂ / c₈ * m ^ 2 ≤ W) :
    Real.exp 1 * (4 * n * T * X * (18 ^ n * (S₁ + B) * Y) * Real.exp 4 + 1) ≤ S₀ := by
  have hP0 : 0 ≤ P := by linarith
  have hcW : c₈ * (P * W) ≤ c₈ * Λ := mul_le_mul_of_nonneg_left hPW hc₈.le
  refine le_trans ?_ hS₀lo
  rw [le_div_iff₀ hS₁0]
  have hH' : K * Real.exp 1 * C₂ * m ^ 2 ≤ c₈ * W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₈] at hH
    linarith
  have hin : 4 * n * T * X * (18 ^ n * (S₁ + B) * Y) * Real.exp 4 + 1 ≤ P * m * C₂ := by
    have hKB : (T : ℝ) * (S₁ + B) ≤ P * (m * (K + B)) := by
      refine mul_le_mul hTP ?_ (by positivity) hP0
      rw [hS₁]
      nlinarith
    have e1 := mul_le_mul_of_nonneg_left hKB
      (by positivity : (0 : ℝ) ≤ 4 * n * X * 18 ^ n * Y * Real.exp 4)
    have e2 : 1 ≤ P * m := one_le_mul_of_one_le_of_one_le hP1 hm
    rw [hC₂]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hin (Real.exp_pos 1).le
  have h2 := mul_le_mul_of_nonneg_right h1 hS₁0.le
  have h3 := mul_le_mul_of_nonneg_left hH' hP0
  have e : Real.exp 1 * (P * m * C₂) * S₁ = P * (K * Real.exp 1 * C₂ * m ^ 2) := by
    rw [hS₁]
    ring
  linarith


/-- The comparison condition for `T ≤ P`, `S₁ = K m`, `c₈ Λ ≤ S₀ S₁` and `P W ≤ Λ`, from
logarithmic bounds, lower bounds for `K` and quadratic bounds `b m² ≤ W`. -/
private theorem exists_comparison_of_mul_sq_le {n d₀ T S₀ S₁ M : ℕ}
    {c₁ c₈ N X Y B Λ Lg P W K m κ d C₁ C₂ : ℝ} (hn : 0 < n) (hc₁ : 0 < c₁) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hB : 0 ≤ B) (hc₈ : 0 < c₈) (hN : (c₁ + 1) * N ≤ c₈ * Λ / (2 * n))
    (hT1 : 1 ≤ (T : ℝ)) (hTP : (T : ℝ) ≤ P) (hS₁ : (S₁ : ℝ) = K * m) (hm : 1 ≤ m)
    (hPW : P * W ≤ Λ) (hS₀lo : c₈ * Λ / S₁ ≤ S₀) (hS₀S₁ : c₈ * Λ ≤ S₀ * S₁)
    (hS₁S₀ : (S₁ : ℝ) ≤ S₀) (hlogT : Real.log T ≤ m * n) (hlogS₀ : Real.log S₀ ≤ m * κ)
    (hLg : Lg ≤ n * (m * d)) (hK₂ : 2 * n ^ 2 * c₁ ≤ K) (hK₃ : 4 * n * κ ≤ K)
    (hK₄ : 4 * n ≤ K) (hd : 0 ≤ d)
    (hC₁ : C₁ = c₁ + c₁ * K + d₀ * (18 ^ n * (K + B) * Y) + 4 * d₀ + n * d)
    (hC₂ : C₂ = 4 * n * X * (18 ^ n * (K + B) * Y) * Real.exp 4 + 1)
    (hF : 2 * (c₁ + d₀) * K / c₈ * m ^ 2 ≤ W) (hG : 4 * n * C₁ / c₈ * m ^ 2 ≤ W)
    (hH : K * Real.exp 1 * C₂ / c₈ * m ^ 2 ≤ W) (hM : S₀ ≤ M) :
    ∃ E' : ℝ, 1 ≤ E' ∧
      c₁ * (N + M * Real.log T + T * Real.log (S₁ + M) + T * S₁) + M * Real.log M + Lg + N +
          d₀ * T * Real.log (1 + 18 ^ n * E' * (S₁ + B) * Y) +
          T * X * (18 ^ n * E' * (S₁ + B) * Y) <
        ((M / n * S₁ : ℕ) : ℝ) * Real.log E' := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hP1 : 1 ≤ P := hT1.trans hTP
  have hP0 : 0 ≤ P := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hd₀ : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg d₀
  have hW0 : 0 ≤ W := le_trans (by positivity) hF
  have hmm : m ≤ m ^ 2 := by nlinarith
  have hKm : K ≤ K * m := le_mul_of_one_le_right hK0 hm
  have hS₁0 : (0 : ℝ) < S₁ := by rw [hS₁]; linarith
  have hcW : c₈ * (P * W) ≤ c₈ * Λ := mul_le_mul_of_nonneg_left hPW hc₈.le
  -- The hypotheses of `exists_comparison`.
  have hN' : (c₁ + 1) * N ≤ S₀ * S₁ / (2 * n) :=
    hN.trans (div_le_div_of_nonneg_right hS₀S₁ (by positivity))
  have hT' : 2 * n * c₁ * Real.log T ≤ S₁ := by
    have h1 := mul_le_mul_of_nonneg_left hlogT (by positivity : (0 : ℝ) ≤ 2 * n * c₁)
    have h2 := mul_le_mul_of_nonneg_right hK₂ (by linarith : (0 : ℝ) ≤ m)
    rw [hS₁]
    linarith
  have hS₁n : 4 * n ≤ S₁ := by
    have : (4 * n : ℝ) ≤ S₁ := by rw [hS₁]; linarith
    exact_mod_cast this
  have hS₁S₀' : S₁ ≤ S₀ := by exact_mod_cast hS₁S₀
  have hnS₀ : n ≤ S₀ := by omega
  have hθ : 4 * n * Real.log S₀ ≤ S₁ := by
    have h1 := mul_le_mul_of_nonneg_left hlogS₀ (by positivity : (0 : ℝ) ≤ 4 * n)
    have h2 := mul_le_mul_of_nonneg_right hK₃ (by linarith : (0 : ℝ) ≤ m)
    rw [hS₁]
    linarith
  have h₁ : 2 * T * (c₁ + d₀) ≤ S₀ := by
    refine le_trans ?_ hS₀lo
    rw [le_div_iff₀ hS₁0, hS₁]
    have hF' : 2 * (c₁ + d₀) * K * m ^ 2 ≤ c₈ * W := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₈] at hF
      linarith
    have h1 := mul_le_mul_of_nonneg_right hTP (by positivity : 0 ≤ 2 * (c₁ + d₀) * K * m)
    have h2 := mul_le_mul_of_nonneg_left hmm (by positivity : 0 ≤ P * (2 * (c₁ + d₀) * K))
    have h3 := mul_le_mul_of_nonneg_left hF' hP0
    linarith
  have h₂ := add_le_div_of_mul_sq_le (T := T) (S₀ := S₀) hn hc₁ hY hB hc₈ hP1 hTP hS₁ hm hK0
    hPW hS₀S₁ hLg hd hC₁ hG
  have h₃ := exp_one_mul_le_of_mul_sq_le (T := T) hX hY hB hc₈ hP1 hTP hS₁ hm hS₁0 hPW
    hS₀lo hC₂ hH
  exact exists_comparison hn hc₁ hX hY hB hN' hT' hS₁n hS₁S₀' hnS₀ hθ h₁ h₂ h₃ hM

/-- Size of `S₀ < c₈ Λ / S₁ + 1`: if `1 ≤ S₁`, `1 ≤ Λ`, `log Λ ≤ m d` and `1 ≤ m`, then
`log S₀ ≤ m (c₈ + d)`. -/
private theorem log_le_of_lt_div_add_one {S₀ S₁ : ℕ} {c₈ Λ m d : ℝ} (hc₈ : 0 < c₈)
    (hS₁ : 1 ≤ (S₁ : ℝ)) (hΛ : 1 ≤ Λ) (hlogΛ : Real.log Λ ≤ m * d) (hm : 1 ≤ m)
    (hS₀1 : 1 ≤ (S₀ : ℝ)) (hS₀ : (S₀ : ℝ) < c₈ * Λ / S₁ + 1) :
    Real.log S₀ ≤ m * (c₈ + d) := by
  have h1 : (S₀ : ℝ) ≤ (c₈ + 1) * Λ := by
    have : c₈ * Λ / S₁ ≤ c₈ * Λ := div_le_self (by positivity) hS₁
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity)] at h2
  have h3 : Real.log (c₈ + 1) ≤ c₈ := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < c₈ + 1)]
  have : c₈ ≤ m * c₈ := le_mul_of_one_le_left hc₈.le hm
  linarith

/-- Size of `S₀ S₁ e` for `S₀ < c₈ Λ / S₁ + 1` and `S₁ ≤ K Λ`: if `1 ≤ Λ`, `log Λ ≤ m d` and
`1 ≤ m`, then `log (S₀ S₁ e) ≤ m (c₈ + K + d + 1)`. -/
private theorem log_mul_mul_exp_one_le {S₀ S₁ : ℕ} {c₈ Λ K m d : ℝ} (hc₈ : 0 < c₈)
    (hK : 0 ≤ K) (hS₁ : 0 < (S₁ : ℝ)) (hS₁K : (S₁ : ℝ) ≤ K * Λ) (hΛ : 1 ≤ Λ)
    (hlogΛ : Real.log Λ ≤ m * d) (hm : 1 ≤ m) (hS₀1 : 1 ≤ (S₀ : ℝ))
    (hS₀ : (S₀ : ℝ) < c₈ * Λ / S₁ + 1) :
    Real.log (S₀ * S₁ * Real.exp 1) ≤ m * (c₈ + K + d + 1) := by
  have h1 : (S₀ : ℝ) * S₁ ≤ (c₈ + K) * Λ := by
    have := mul_lt_mul_of_pos_right hS₀ hS₁
    rw [add_mul, div_mul_cancel₀ _ hS₁.ne', one_mul] at this
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h2
  have h3 : Real.log (c₈ + K) ≤ c₈ + K := Real.log_le_self (by positivity)
  have h4 : c₈ + K ≤ m * (c₈ + K) := le_mul_of_one_le_left (by positivity) hm
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity)]
  linarith

/-- With `c₄ = 1 / (2 c₁)` and `c₈ = 2 n c₃ (1 + c₁⁻¹)`, the coefficient budget
`N = c₄ c₃ Λ` satisfies `(c₁ + 1) N ≤ c₈ Λ / (2 n)`. -/
private theorem add_one_mul_le_div {n : ℕ} (hn : 0 < n) {c₁ c₃ c₄ c₈ Λ : ℝ} (hc₁ : 0 < c₁)
    (hc₃ : 0 < c₃) (hΛ : 0 ≤ Λ) (hc₄ : c₄ = 1 / (2 * c₁)) (hc₈ : c₈ = 2 * n * c₃ * (1 + c₁⁻¹)) :
    (c₁ + 1) * (c₄ * (c₃ * Λ)) ≤ c₈ * Λ / (2 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e1 : (c₁ + 1) * (c₄ * (c₃ * Λ)) = c₃ * Λ * (1 + c₁⁻¹) / 2 := by
    rw [hc₄]
    field_simp
  have e2 : c₈ * Λ / (2 * n) = c₃ * Λ * (1 + c₁⁻¹) := by
    rw [hc₈]
    field_simp
  rw [e1, e2]
  have : 0 ≤ c₃ * Λ * (1 + c₁⁻¹) := by positivity
  linarith

/-- For `n < d`, the powers `P = 2 ^ (m n)` and `Λ = 2 ^ (m d)` satisfy `P 2 ^ m ≤ Λ`,
`log P ≤ m n` and `log Λ ≤ m d`. -/
private theorem two_pow_mul_le_and_log_le {m n d : ℕ} (hd : n < d) :
    (((2 ^ (m * n) : ℕ) : ℝ) * 2 ^ m ≤ 2 ^ (m * d)) ∧
      Real.log ((2 ^ (m * n) : ℕ) : ℝ) ≤ m * n ∧ Real.log ((2 : ℝ) ^ (m * d)) ≤ m * d := by
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    refine pow_le_pow_right₀ one_le_two ?_
    have := Nat.mul_le_mul_left m hd
    rw [Nat.mul_succ] at this
    exact this
  · rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ m * n)
    linarith
  · rw [Real.log_pow]
    push_cast
    have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ m * d)
    linarith

/-- The parameters `T₀ = T₁ = 2 ^ (m n) - 1`, `S₁ = K m`, `S₀ = ⌈c₈ 2 ^ (m (d₀ + d₁)) / S₁⌉`,
`E = e` and the given constants satisfy every condition, once `K` and `m` satisfy the explicit
lower bounds `hK₁`–`hK₄` and the quadratic bounds `hA`–`hH`. -/
private theorem exists_parameters_of_mul_sq_le {n d₀ d₁ K m : ℕ} (hn : 0 < n)
    (hd : n < d₀ + d₁) (hm2 : 2 ≤ m) {c₁ c₃ c₄ c₇ c₈ κ κ₂ C₁ C₂ X Y B : ℝ} (hc₁ : 0 < c₁)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hc₄ : c₄ = 1 / (2 * c₁))
    (hc₃ : c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ))) (hc₃0 : 0 < c₃)
    (hc₇ : c₇ = 2 * c₁ / c₃ * (n + 1 + Real.log (n + 1))) (hc₇0 : 0 < c₇)
    (hc₈ : c₈ = 2 * n * c₃ * (1 + c₁⁻¹)) (hc₈0 : 0 < c₈) (hc₈' : 2 * n * c₃ ≤ c₈)
    (hκ : κ = c₈ + d₀ + d₁ + n) (hκ0 : 0 < κ) (hκ₂ : κ₂ = c₈ + K + d₀ + d₁ + 1)
    (hC₁ : C₁ = c₁ + c₁ * K + d₀ * (18 ^ n * (K + B) * Y) + 4 * d₀ + n * (d₀ + d₁))
    (hC₂ : C₂ = 4 * n * X * (18 ^ n * (K + B) * Y) * Real.exp 4 + 1) (hK1 : (1 : ℝ) ≤ K)
    (hK₁ : 4 * c₇ * c₈ * κ ≤ K) (hK₂ : 2 * (n : ℝ) ^ 2 * c₁ ≤ K) (hK₃ : 4 * n * κ ≤ K)
    (hK₄ : (4 * n : ℝ) ≤ K) (hA : 4 * K * (Y + 2) * (d₀ + d₁ + X) / c₃ * m ^ 2 ≤ 2 ^ m)
    (hC : 2 * c₇ * (κ + κ₂ + 3 * K) * m ^ 2 ≤ 2 ^ m)
    (hD : 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ * m ^ 2 ≤ 2 ^ m) (hE : K ^ 2 / c₈ * m ^ 2 ≤ 2 ^ m)
    (hF : 2 * (c₁ + d₀) * K / c₈ * m ^ 2 ≤ 2 ^ m) (hG : 4 * n * C₁ / c₈ * m ^ 2 ≤ 2 ^ m)
    (hH : K * Real.exp 1 * C₂ / c₈ * m ^ 2 ≤ 2 ^ m) :
    ∃ (T₀ T₁ S₀ S₁ : ℕ) (c₂ c₃ c₄ c₇ c₈ E U N : ℝ), 2 ≤ T₁ ∧ 2 ≤ S₁ ∧
      Y + 2 ≤ c₂ ∧ c₄ = 1 / (2 * c₁) ∧ c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)) ∧
      2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇ ∧ 2 * n * c₃ ≤ c₈ ∧ Real.exp 1 ≤ E ∧
      6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ∧
      T₀ * Real.log (S₁ * E) + T₁ * S₁ * E ≤ c₃ / (c₂ * (d₀ + d₁ + X)) *
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      c₈ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁ ∧
      U = c₃ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      N = c₄ * U ∧
      ∀ M : ℕ, S₀ ≤ M → ∃ E' : ℝ, 1 ≤ E' ∧
        c₁ * (N + M * Real.log T₁ + T₀ * Real.log (S₁ + M) + T₁ * S₁) + M * Real.log M +
            Real.log (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) + N +
            d₀ * T₀ * Real.log (1 + 18 ^ n * E' * (S₁ + B) * Y) +
            T₁ * X * (18 ^ n * E' * (S₁ + B) * Y) <
          ((M / n * S₁ : ℕ) : ℝ) * Real.log E' := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdn : (n : ℝ) + 1 ≤ d₀ + d₁ := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hX'0 : 0 < (d₀ + d₁ + X : ℝ) := by linarith
  have t₃ : 0 ≤ (6 : ℝ) ^ (2 * n + 2) * n ^ (2 * n) * c₁ := by positivity
  -- The parameters `T + 1 = 2 ^ (m n)`, `S₁ = K m` and `S₀ = ⌈c₈ Λ / S₁⌉` with
  -- `Λ = L ^ (1 / n) = 2 ^ (m (d₀ + d₁))`.
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (m * n) := ⟨_, rfl⟩
  have hP4 : 4 ≤ P := by
    rw [hP]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m * n) :=
        Nat.pow_le_pow_right (by norm_num) (hm2.trans (Nat.le_mul_of_pos_right m hn))
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T + 1 = P := ⟨P - 1, by omega⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℕ, S₁ = K * m := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 ^ (m * (d₀ + d₁)) := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℕ, S₀ = ⌈c₈ * Λ / S₁⌉₊ := ⟨_, rfl⟩
  have hL : (((T + 1) ^ d₀ * (T + 1) ^ d₁ : ℕ) : ℝ) = Λ ^ n := by
    rw [hT, ← pow_add, hP, hΛ, ← pow_mul, ← pow_mul]
    push_cast
    ring_nf
  have hΛ' : (((T + 1) ^ d₀ * (T + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) = Λ := by
    rw [hL, hΛ, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  -- Elementary bounds on the parameters.
  have hT2 : 2 ≤ T := by omega
  have hTr : (T : ℝ) + 1 = P := by exact_mod_cast hT
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hTP : (T : ℝ) ≤ P := by linarith
  have hW0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨hPW', hlogP', hlogΛ'⟩ := two_pow_mul_le_and_log_le (m := m) hd
  have hPW : (P : ℝ) * 2 ^ m ≤ Λ := by rw [hP, hΛ]; exact hPW'
  have hlogP : Real.log P ≤ m * n := by rw [hP]; exact hlogP'
  have hlogΛ : Real.log Λ ≤ m * (d₀ + d₁) := by rw [hΛ]; exact_mod_cast hlogΛ'
  have hWΛ : (2 : ℝ) ^ m ≤ Λ := (le_mul_of_one_le_left hW0.le hP1).trans hPW
  have hΛ1 : (1 : ℝ) ≤ Λ := by rw [hΛ]; exact one_le_pow₀ one_le_two
  have hlogT : Real.log T ≤ m * n :=
    (Real.log_le_log (by positivity) hTP).trans hlogP
  have hS₁r : (S₁ : ℝ) = K * m := by rw [hS₁]; push_cast; ring
  have hS₁1 : (1 : ℝ) ≤ S₁ := by rw [hS₁r]; exact one_le_mul_of_one_le_of_one_le hK1 hm1
  have hS₁0 : (0 : ℝ) < S₁ := by linarith
  have hS₀lo : c₈ * Λ / S₁ ≤ S₀ := hS₀ ▸ Nat.le_ceil _
  have hS₀hi : (S₀ : ℝ) < c₈ * Λ / S₁ + 1 := hS₀ ▸ Nat.ceil_lt_add_one (by positivity)
  have hS₀S₁ : c₈ * Λ ≤ S₀ * S₁ := by rwa [div_le_iff₀ hS₁0] at hS₀lo
  have hS₁S₀ : (S₁ : ℝ) ≤ S₀ := by
    refine le_trans ?_ hS₀lo
    rw [le_div_iff₀ hS₁0, hS₁r]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₈0] at hE
    have := mul_le_mul_of_nonneg_right hWΛ hc₈0.le
    have : (K : ℝ) * m * (K * m) = K ^ 2 * m ^ 2 := by ring
    linarith
  have hS₀1 : (1 : ℝ) ≤ S₀ := hS₁1.trans hS₁S₀
  have hlogS₀ : Real.log S₀ ≤ m * (c₈ + (d₀ + d₁)) :=
    log_le_of_lt_div_add_one hc₈0 hS₁1 hΛ1 hlogΛ hm1 hS₀1 hS₀hi
  -- The logarithmic bounds of (4.17).
  have hlog₁ : Real.log (S₀ * T) ≤ m * κ := by
    rw [Real.log_mul (by positivity) (by positivity), hκ]
    linarith
  have hlog₂ : Real.log (S₀ * S₁ * Real.exp 1) ≤ m * κ₂ := by
    have hS₁K : (S₁ : ℝ) ≤ K * Λ := by
      rw [hS₁r]
      exact mul_le_mul_of_nonneg_left
        ((by exact_mod_cast (Nat.lt_two_pow_self).le : (m : ℝ) ≤ 2 ^ m).trans hWΛ)
        (by positivity)
    rw [hκ₂, show c₈ + K + d₀ + d₁ + 1 = c₈ + K + (d₀ + d₁ : ℝ) + 1 by ring]
    exact log_mul_mul_exp_one_le hc₈0 (by positivity) hS₁0 hS₁K hΛ1 hlogΛ hm1 hS₀1 hS₀hi
  refine ⟨T, T, S₀, S₁, Y + 2, c₃, c₄, c₇, c₈, Real.exp 1,
    c₃ * (((T + 1) ^ d₀ * (T + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log (Real.exp 1),
    c₄ * (c₃ * (((T + 1) ^ d₀ * (T + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log (Real.exp 1)),
    hT2, ?_, le_rfl, hc₄, hc₃, hc₇.ge, hc₈', le_rfl, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · have hK0 : 0 < K := by exact_mod_cast (by linarith : (0 : ℝ) < K)
    rw [hS₁]
    exact hm2.trans (Nat.le_mul_of_pos_left m hK0)
  · have : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
    rw [hL]
    calc (6 : ℝ) ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ * m ^ 2 :=
          le_mul_of_one_le_right t₃ this
      _ ≤ 2 ^ m := hD
      _ ≤ Λ := hWΛ
      _ ≤ Λ ^ n := le_self_pow₀ hΛ1 hn.ne'
  · rw [hΛ']
    exact le_of_mul_sq_le_two_pow_of_eq_mul hTP hS₁r hS₁1 hPW (by positivity) hc₃0 hX'0 hm1
      (by positivity) hA
  · rw [hΛ']
    exact lt_of_mul_sq_le_two_pow_of_eq_mul hT1 hTP hS₁r hS₁1 hS₀1 hS₀hi hPW hW0 hc₇0 hc₈0
      hκ0.le hm1 hK₁ hlog₁ hlog₂ hC
  · rw [hΛ']
    exact hS₀S₁
  · intro M hM
    have hN : (c₁ + 1) * (c₄ * (c₃ * (((T + 1) ^ d₀ * (T + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) *
        Real.log (Real.exp 1))) ≤ c₈ * Λ / (2 * n) := by
      rw [hΛ', Real.log_exp, mul_one]
      exact add_one_mul_le_div hn hc₁ hc₃0 (by positivity) hc₄ hc₈
    have hLg : Real.log (((T + 1) ^ d₀ * (T + 1) ^ d₁ : ℕ) : ℝ) ≤ n * (m * (d₀ + d₁)) := by
      rw [hL, Real.log_pow]
      exact mul_le_mul_of_nonneg_left hlogΛ (by positivity)
    exact exists_comparison_of_mul_sq_le hn hc₁ hX hY hB hc₈0 hN hT1 hTP hS₁r hm1 hPW hS₀lo
      hS₀S₁ hS₁S₀ hlogT
      (hlogS₀.trans (mul_le_mul_of_nonneg_left (by rw [hκ]; linarith) (by positivity)))
      hLg hK₂ hK₃ hK₄ (by positivity) hC₁ hC₂ hF hG hH hM

/-- The choice of parameters (`TauCeti.SchneiderLang.exists_parameters`) for nonnegative `Y` and
`B`. -/
private theorem exists_parameters_of_nonneg {n d₀ d₁ : ℕ} (hn : 0 < n) (hd : n < d₀ + d₁)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {X Y B : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) :
    ∃ (T₀ T₁ S₀ S₁ : ℕ) (c₂ c₃ c₄ c₇ c₈ E U N : ℝ), 2 ≤ T₁ ∧ 2 ≤ S₁ ∧
      Y + 2 ≤ c₂ ∧ c₄ = 1 / (2 * c₁) ∧ c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)) ∧
      2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇ ∧ 2 * n * c₃ ≤ c₈ ∧ Real.exp 1 ≤ E ∧
      6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ∧
      T₀ * Real.log (S₁ * E) + T₁ * S₁ * E ≤ c₃ / (c₂ * (d₀ + d₁ + X)) *
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      c₈ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁ ∧
      U = c₃ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      N = c₄ * U ∧
      ∀ M : ℕ, S₀ ≤ M → ∃ E' : ℝ, 1 ≤ E' ∧
        c₁ * (N + M * Real.log T₁ + T₀ * Real.log (S₁ + M) + T₁ * S₁) + M * Real.log M +
            Real.log (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) + N +
            d₀ * T₀ * Real.log (1 + 18 ^ n * E' * (S₁ + B) * Y) +
            T₁ * X * (18 ^ n * E' * (S₁ + B) * Y) <
          ((M / n * S₁ : ℕ) : ℝ) * Real.log E' := by
  -- The constants.
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdn : (n : ℝ) + 1 ≤ d₀ + d₁ := by exact_mod_cast hd
  obtain ⟨c₄, hc₄⟩ : ∃ c₄ : ℝ, c₄ = 1 / (2 * c₁) := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)) := ⟨_, rfl⟩
  have hc₄0 : 0 < c₄ := by rw [hc₄]; positivity
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  obtain ⟨c₇, hc₇⟩ : ∃ c₇ : ℝ, c₇ = 2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) := ⟨_, rfl⟩
  have hc₇0 : 0 < c₇ := by
    have : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
    rw [hc₇]
    positivity
  obtain ⟨c₈, hc₈⟩ : ∃ c₈ : ℝ, c₈ = 2 * n * c₃ * (1 + c₁⁻¹) := ⟨_, rfl⟩
  have hc₈0 : 0 < c₈ := by rw [hc₈]; positivity
  have hc₈' : 2 * n * c₃ ≤ c₈ := by
    rw [hc₈]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c₈ + d₀ + d₁ + n := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  -- The scale `K` of `S₁ = K m`.
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * c₇ * c₈ * κ + 2 * n ^ 2 * c₁ + 4 * n * κ + 4 * n + 1)
  have u₁ : 0 ≤ 4 * c₇ * c₈ * κ := by positivity
  have u₂ : 0 ≤ 2 * (n : ℝ) ^ 2 * c₁ := by positivity
  have u₃ : 0 ≤ 4 * n * κ := by positivity
  have u₄ : (0 : ℝ) ≤ 4 * n := by positivity
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK₁ : 4 * c₇ * c₈ * κ ≤ K := by linarith
  have hK₂ : 2 * (n : ℝ) ^ 2 * c₁ ≤ K := by linarith
  have hK₃ : 4 * n * κ ≤ K := by linarith
  have hK₄ : (4 * n : ℝ) ≤ K := by linarith
  clear u₁ u₂ u₃ u₄ hK
  -- The scale `m`, large enough for every condition below.
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
    C₁ = c₁ + c₁ * K + d₀ * (18 ^ n * (K + B) * Y) + 4 * d₀ + n * (d₀ + d₁) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ,
    C₂ = 4 * n * X * (18 ^ n * (K + B) * Y) * Real.exp 4 + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = c₈ + K + d₀ + d₁ + 1 := ⟨_, rfl⟩
  have hX'0 : 0 < (d₀ + d₁ + X : ℝ) := by linarith
  have t₁ : 0 ≤ 4 * K * (Y + 2) * (d₀ + d₁ + X) / c₃ := by positivity
  have t₂ : 0 ≤ 2 * c₇ * (κ + κ₂ + 3 * K) := by rw [hκ₂]; positivity
  have t₃ : 0 ≤ (6 : ℝ) ^ (2 * n + 2) * n ^ (2 * n) * c₁ := by positivity
  have t₄ : 0 ≤ (K : ℝ) ^ 2 / c₈ := by positivity
  have t₅ : 0 ≤ 2 * (c₁ + d₀) * K / c₈ := by positivity
  have t₆ : 0 ≤ 4 * n * C₁ / c₈ := by positivity
  have t₇ : 0 ≤ K * Real.exp 1 * C₂ / c₈ := by positivity
  obtain ⟨m, hm2, hma⟩ := ((eventually_ge_atTop 2).and (eventually_mul_sq_le_two_pow
    (4 * K * (Y + 2) * (d₀ + d₁ + X) / c₃ + 2 * c₇ * (κ + κ₂ + 3 * K) +
      6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ + K ^ 2 / c₈ + 2 * (c₁ + d₀) * K / c₈ +
      4 * n * C₁ / c₈ + K * Real.exp 1 * C₂ / c₈))).exists
  have hle {b : ℝ} (hb : b ≤ 4 * K * (Y + 2) * (d₀ + d₁ + X) / c₃ +
      2 * c₇ * (κ + κ₂ + 3 * K) + 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ + K ^ 2 / c₈ +
      2 * (c₁ + d₀) * K / c₈ + 4 * n * C₁ / c₈ + K * Real.exp 1 * C₂ / c₈) :
      b * m ^ 2 ≤ 2 ^ m :=
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans hma
  have hA := hle (b := 4 * K * (Y + 2) * (d₀ + d₁ + X) / c₃) (by linarith)
  have hC := hle (b := 2 * c₇ * (κ + κ₂ + 3 * K)) (by linarith)
  have hD := hle (b := 6 ^ (2 * n + 2) * n ^ (2 * n) * c₁) (by linarith)
  have hE := hle (b := K ^ 2 / c₈) (by linarith)
  have hF := hle (b := 2 * (c₁ + d₀) * K / c₈) (by linarith)
  have hG := hle (b := 4 * n * C₁ / c₈) (by linarith)
  have hH := hle (b := K * Real.exp 1 * C₂ / c₈) (by linarith)
  exact exists_parameters_of_mul_sq_le hn hd hm2 hc₁ hX hY hB hc₄ hc₃ hc₃0 hc₇ hc₇0 hc₈ hc₈0 hc₈'
    hκ hκ0 hκ₂ hC₁ hC₂ hK1 hK₁ hK₂ hK₃ hK₄ hA hC hD hE hF hG hH


/-- **The choice of parameters for the Schneider–Lang criterion** (Waldschmidt, §4.6, step 6, with
other values). Let `0 < n < d₀ + d₁`, `c₁ > 0`, `X ≥ 0` and `Y, B ∈ ℝ`. Then there are natural
numbers `T₀`, `T₁ ≥ 2`, `S₀`, `S₁ ≥ 2` and real numbers `c₂, c₃, c₄, c₇, c₈, E, U, N` such that,
with `L = (T₀ + 1) ^ d₀ (T₁ + 1) ^ d₁`: `c₂ ≥ Y + 2`, `c₄ = 1 / (2 c₁)`,
`c₃ = c₄ ^ (1 / n) 6 ^ (-1 - 1 / n)`, `c₇ ≥ (2 c₁ / c₃) (n + 1 + log (n + 1))`, `c₈ ≥ 2 n c₃`,
`E ≥ e`, `L ≥ 6 ^ (2n + 2) n ^ (2n) c₁`, Waldschmidt's conditions (4.15), (4.17) and (4.18),
`U = c₃ L ^ (1 / n) log E`, `N = c₄ U`, and the comparison condition: for every `M ≥ S₀` there is
`E' ≥ 1` with
`c₁ (N + M log T₁ + T₀ log (S₁ + M) + T₁ S₁) + M log M + log L + N + d₀ T₀ log (1 + R') +
T₁ X R' < ⌊M / n⌋ S₁ log E'`, where `R' = 18ⁿ E' (S₁ + B) Y`. These are the hypotheses of
`TauCeti.SchneiderLang.exists_forall_false_auxiliaryExponent` with `X = ∑ᵢ ∑_v ‖x_{i,v}‖` and
`Y = ∑ⱼ ‖yⱼ‖`. -/
theorem exists_parameters {n d₀ d₁ : ℕ} (hn : 0 < n) (hd : n < d₀ + d₁) {c₁ : ℝ} (hc₁ : 0 < c₁)
    {X : ℝ} (hX : 0 ≤ X) {Y B : ℝ} :
    ∃ (T₀ T₁ S₀ S₁ : ℕ) (c₂ c₃ c₄ c₇ c₈ E U N : ℝ), 2 ≤ T₁ ∧ 2 ≤ S₁ ∧
      Y + 2 ≤ c₂ ∧ c₄ = 1 / (2 * c₁) ∧ c₃ = c₄ ^ (n⁻¹ : ℝ) * 6 ^ (-1 - (n⁻¹ : ℝ)) ∧
      2 * c₁ / c₃ * (n + 1 + Real.log (n + 1)) ≤ c₇ ∧ 2 * n * c₃ ≤ c₈ ∧ Real.exp 1 ≤ E ∧
      6 ^ (2 * n + 2) * n ^ (2 * n) * c₁ ≤ (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ∧
      T₀ * Real.log (S₁ * E) + T₁ * S₁ * E ≤ c₃ / (c₂ * (d₀ + d₁ + X)) *
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      c₇ * (S₀ * Real.log (S₀ * T₁) + T₀ * Real.log (S₀ * S₁ * E) + T₁ * S₁ * E) <
        (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      c₈ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) ≤ S₀ * S₁ ∧
      U = c₃ * (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) ^ (n⁻¹ : ℝ) * Real.log E ∧
      N = c₄ * U ∧
      ∀ M : ℕ, S₀ ≤ M → ∃ E' : ℝ, 1 ≤ E' ∧
        c₁ * (N + M * Real.log T₁ + T₀ * Real.log (S₁ + M) + T₁ * S₁) + M * Real.log M +
            Real.log (((T₀ + 1) ^ d₀ * (T₁ + 1) ^ d₁ : ℕ) : ℝ) + N +
            d₀ * T₀ * Real.log (1 + 18 ^ n * E' * (S₁ + B) * Y) +
            T₁ * X * (18 ^ n * E' * (S₁ + B) * Y) <
          ((M / n * S₁ : ℕ) : ℝ) * Real.log E' := by
  -- The parameters for `|Y|` and `|B|` also work for `Y` and `B`.
  obtain ⟨T₀, T₁, S₀, S₁, c₂, c₃, c₄, c₇, c₈, E, U, N, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀,
    h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ :=
    exists_parameters_of_nonneg hn hd hc₁ hX (abs_nonneg Y) (abs_nonneg B)
  refine ⟨T₀, T₁, S₀, S₁, c₂, c₃, c₄, c₇, c₈, E, U, N, h₁, h₂, by linarith [le_abs_self Y], h₄,
    h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, fun M hM ↦ ?_⟩
  obtain ⟨E', hE', h⟩ := h₁₅ M hM
  refine ⟨E', hE', lt_of_le_of_lt ?_ h⟩
  have hR : |18 ^ n * E' * (S₁ + B) * Y| ≤ 18 ^ n * E' * (S₁ + |B|) * |Y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 18 ^ n * E')]
    gcongr
    exact (abs_add_le _ _).trans (by simp)
  have hlog : Real.log (1 + 18 ^ n * E' * (S₁ + B) * Y) ≤
      Real.log (1 + 18 ^ n * E' * (S₁ + |B|) * |Y|) := by
    have hR0 := (abs_nonneg _).trans hR
    rw [← Real.log_abs]
    rcases (abs_nonneg (1 + 18 ^ n * E' * (S₁ + B) * Y)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log h0 ((abs_add_le _ _).trans (by rw [abs_one]; linarith))
  gcongr _ + _ * ?_ + _ * ?_
  exact (le_abs_self _).trans hR

end TauCeti.SchneiderLang
