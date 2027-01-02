/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.SelbergRemainder.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.NumberTheory.AbelSummation.MonotoneWeight

/-!
# Bounds for `∑_{d ≤ D} μ(d) log² d` from bounds for the Selberg remainder

The hyperbola decomposition
(`TauCeti.sum_moebius_mul_log_sq_eq_sum_selbergRemainder_add_sum_moebiusSum`) writes, for a
natural `K`,

`∑_{d ≤ D} μ(d) log² d = -2γ + ∑_{ℓ ≤ D / (K + 1)} μ(ℓ) R₂*(D / ℓ)
  + ∑_{k ≤ K} (Λ * Λ - Λ · log + 2γ)(k) M(D / k) - R₂*(K) M(D / (K + 1))`.

A linear bound `|M(x)| ≤ x / A` for `x ≥ X` bounds the last two terms by `S_K D / A` once
`D ≥ (K + 1) X`, where

`S_K = ∑_{k ≤ K} |Λ * Λ - Λ · log + 2γ|(k) / k + |R₂*(K)| / K`

is a finite computation. The remaining sum is at most `D ∑_{ℓ ≤ D / (K + 1)} (μ(ℓ)² / ℓ) w(ℓ)`
whenever `|R₂*(D / ℓ)| ≤ w(ℓ) D / ℓ`, and summation by parts against the squarefree sums
`(6 / π²) log t + cₗ ≤ ∑_{ℓ ≤ t} μ(ℓ)² / ℓ ≤ (6 / π²) log t + cᵤ` evaluates it. This is
Ramaré's Lemma 7.2, in two forms.

* With one ratio, `|R₂*(y)| ≤ ρ y` for every `y ≥ K + 1`, it gives Ramaré's form
  `|∑_{d ≤ D} μ(d) log² d| / D ≤ 2γ / D + ρ ((6 / π²) log (D / (K + 1)) + cᵤ) + S_K / A`.
* With square-root bounds `|R₂*(y)| ≤ c₁ √y log y` on `[K + 1, Y₀]` and `≤ c₂ √y log y` on
  `(Y₀, Y)`, `c₁ ≤ c₂`, and the ratio `ρ` only from `Y` on, the weight `g(y) = c log y / √y`
  increases in `ℓ = D / y` as long as `y ≥ e²`, and Abel summation against a nondecreasing weight
  (`TauCeti.sum_Ioc_mul_le_integral_div_add`) gives
  `|∑_{d ≤ D} μ(d) log² d| / D ≤ 2γ / D + ρ ((6 / π²) log (D / Y) + cᵤ)
    + (cᵤ - cₗ) (g(K + 1) + J) + (6 / π²) ∫_{K + 1}^{Y} g(y) dy / y + S_K / A`,
  with `g(K + 1) = c₁ log (K + 1) / √(K + 1)` and `J = (c₂ - c₁) log Y₀ / √Y₀`. The integral is
  written in closed form, from `∫ log y · y^(-3/2) dy = -2 (log y + 2) / √y`.

The second form is the one that closes at the parameters of Ramaré's Theorem 1.1: with one ratio
the slope `(6 / π²) ρ` in `log D` exceeds the target slope unless `ρ` is small, whereas the
square-root bounds make the contribution of the small arguments `y ≤ Y` independent of `D`.

## Main declarations

* `TauCeti.abs_sum_moebius_mul_log_sq_le_sum_abs_selbergRemainder_add`: the reduction to
  `∑_{ℓ ≤ D / (K + 1)} μ(ℓ)² |R₂*(D / ℓ)|` for `D ≥ K X`, with the boundary term
  `|R₂*(K) M(D / (K + 1))|` left as it is.
* `TauCeti.sum_sq_moebius_mul_abs_selbergRemainder_le_of_le_sqrt_mul_log`: the bound for that sum
  from square-root bounds below `Y` and the ratio `ρ` from `Y` on.
* `TauCeti.abs_sum_moebius_mul_log_sq_div_le_of_abs_selbergRemainder_le`: the form with one ratio.
* `TauCeti.abs_sum_moebius_mul_log_sq_div_le_of_abs_selbergRemainder_le_sqrt_mul_log`: the form
  with square-root bounds below `Y`.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, Lemmas 7.1 and 7.2.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace TauCeti

/-! ### The reduction to a weighted sum of `R₂*` -/

/-- **The reduction of Ramaré's Lemma 7.2.** Let `K` be a natural number and suppose that
`|M(x)| ≤ x / A` for every `x ≥ X`. Then for every real `D ≥ 0` with `D ≥ K X`,
`|∑_{d ≤ D} μ(d) log² d| ≤ 2γ + ∑_{ℓ ≤ D / (K + 1)} μ(ℓ)² |R₂*(D / ℓ)|
  + (∑_{k ≤ K} |Λ * Λ - Λ · log + 2γ|(k) / k) D / A + |R₂*(K) M(D / (K + 1))|`.
The argument `D / (K + 1)` of the boundary term may be below `X`, so that term is left as it is;
for `D ≥ (K + 1) X` the hypothesis on `M` bounds it too. -/
theorem abs_sum_moebius_mul_log_sq_le_sum_abs_selbergRemainder_add {A X D : ℝ} {K : ℕ}
    (hM : ∀ x, X ≤ x → |moebiusSum x| ≤ x / A) (hD0 : 0 ≤ D) (hD : K * X ≤ D) :
    |∑ d ∈ Icc 1 ⌊D⌋₊, (μ d : ℝ) * Real.log d ^ 2| ≤
      2 * Real.eulerMascheroniConstant +
        ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| +
        (∑ k ∈ Icc 1 K,
          |(Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant| / k) / A * D +
        |selbergRemainder K * moebiusSum (D / (K + 1))| := by
  have hMpart := abs_sum_mul_moebiusSum_div_le
    (fun k ↦ (Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant) hM hD0 hD
  have hγ0 : 0 ≤ 2 * Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hR : 0 ≤ ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| :=
    sum_nonneg fun ℓ _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
  rcases lt_or_ge D 1 with hD₁ | hD₁
  · -- For `D < 1` the sum over `d ≤ D` is empty, and each term of the bound is nonnegative.
    rw [Nat.floor_eq_zero.mpr hD₁, Icc_eq_empty (by omega), sum_empty, abs_zero]
    linarith [abs_nonneg (∑ k ∈ Icc 1 K,
        ((Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant) * moebiusSum (D / k)),
      abs_nonneg (selbergRemainder K * moebiusSum (D / (K + 1)))]
  -- The sum over `ℓ`, term by term, with `|μ(ℓ)| = μ(ℓ)²`.
  have hlarge : |∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) * selbergRemainder (D / ℓ)| ≤
      ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun ℓ _ ↦ by
      rw [abs_mul, ← Int.cast_abs, ← Int.cast_pow, ArithmeticFunction.abs_moebius,
        ArithmeticFunction.moebius_sq])
  have hγ : |-(2 * Real.eulerMascheroniConstant)| = 2 * Real.eulerMascheroniConstant := by
    rw [abs_neg, abs_of_nonneg hγ0]
  rw [sum_moebius_mul_log_sq_eq_sum_selbergRemainder_add_sum_moebiusSum hD₁ K]
  set a := -(2 * Real.eulerMascheroniConstant)
  set b := ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) * selbergRemainder (D / ℓ)
  set c := ∑ k ∈ Icc 1 K,
    ((Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant) * moebiusSum (D / k)
  have h₁ := abs_sub (a + b + c) (selbergRemainder K * moebiusSum (D / (K + 1)))
  have h₂ := abs_add_le (a + b) c
  have h₃ := abs_add_le a b
  linarith

/-- The reduction with the boundary term bounded as well: for `D > 0` with `D ≥ (K + 1) X`, the
terms of the hyperbola decomposition that involve the Mertens function are at most `S_K D / A`,
where `S_K = ∑_{k ≤ K} |Λ * Λ - Λ · log + 2γ|(k) / k + |R₂*(K)| / K`. -/
private theorem abs_sum_moebius_mul_log_sq_le_of_add_one_mul_le {A X D : ℝ} {K : ℕ}
    (hM : ∀ x, X ≤ x → |moebiusSum x| ≤ x / A) (hD0 : 0 < D) (hD : (K + 1) * X ≤ D) :
    |∑ d ∈ Icc 1 ⌊D⌋₊, (μ d : ℝ) * Real.log d ^ 2| ≤
      2 * Real.eulerMascheroniConstant +
        ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| +
        (∑ k ∈ Icc 1 K,
            |(Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant| / k +
          |selbergRemainder K| / K) / A * D := by
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hKX : K * X ≤ D := by rcases le_total 0 X with h | h <;> nlinarith
  have hMK : |moebiusSum (D / (K + 1))| ≤ D / (K + 1) / A :=
    hM _ (by rw [le_div_iff₀ hK1]; linarith)
  have hA : 0 ≤ A := by
    rcases div_nonneg_iff.mp ((abs_nonneg _).trans hMK) with h | h
    · exact h.2
    · exact absurd h.1 (not_le.mpr (div_pos hD0 hK1))
  -- The boundary term: `|M(D / (K + 1))| ≤ D / ((K + 1) A) ≤ D / (K A)`; it vanishes for
  -- `K = 0`, since `R₂*(0) = 0`.
  have hbound : |selbergRemainder K * moebiusSum (D / (K + 1))| ≤
      |selbergRemainder K| * (D / K / A) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [selbergRemainder_of_lt_one]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hMK (abs_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
      hD0.le (by exact_mod_cast hK) (by linarith)) hA) (abs_nonneg _)
  linear_combination
    abs_sum_moebius_mul_log_sq_le_sum_abs_selbergRemainder_add hM hD0.le hKX + hbound

/-- The part of the sum with `D / ℓ ≥ Y`: if `|R₂*(y)| ≤ ρ y` for every `y ≥ Y > 0` and
`∑_{ℓ ≤ D / Y} μ(ℓ)² / ℓ ≤ (6 / π²) log (D / Y) + cᵤ`, then for `D > 0`,
`∑_{ℓ ≤ D / Y} μ(ℓ)² |R₂*(D / ℓ)| ≤ ρ ((6 / π²) log (D / Y) + cᵤ) D`. -/
private theorem sum_sq_moebius_mul_abs_selbergRemainder_le {ρ Y cᵤ D : ℝ} (hY : 0 < Y)
    (hρ : ∀ y, Y ≤ y → |selbergRemainder y| ≤ ρ * y)
    (hQ : ∑ ℓ ∈ Icc 1 ⌊D / Y⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ ≤
      6 / Real.pi ^ 2 * Real.log (D / Y) + cᵤ)
    (hD0 : 0 < D) :
    ∑ ℓ ∈ Icc 1 ⌊D / Y⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤
      ρ * (6 / Real.pi ^ 2 * Real.log (D / Y) + cᵤ) * D := by
  have hρ0 : 0 ≤ ρ := by
    have := (abs_nonneg _).trans (hρ Y le_rfl)
    exact nonneg_of_mul_nonneg_left this hY
  calc _ ≤ ∑ ℓ ∈ Icc 1 ⌊D / Y⌋₊, ρ * D * ((μ ℓ : ℝ) ^ 2 / ℓ) := by
        refine sum_le_sum fun ℓ hℓ ↦ ?_
        obtain ⟨hℓ1, hℓT⟩ := mem_Icc.mp hℓ
        have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
        have hℓT' : (ℓ : ℝ) ≤ D / Y := (Nat.le_floor_iff (div_pos hD0 hY).le).mp hℓT
        have hy : Y ≤ D / ℓ := by
          rw [le_div_iff₀ hℓ0]
          rw [le_div_iff₀ hY] at hℓT'
          linarith
        calc (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤ (μ ℓ : ℝ) ^ 2 * (ρ * (D / ℓ)) :=
              mul_le_mul_of_nonneg_left (hρ _ hy) (sq_nonneg _)
          _ = _ := by ring
    _ = ρ * D * ∑ ℓ ∈ Icc 1 ⌊D / Y⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ := (mul_sum _ _ _).symm
    _ ≤ ρ * D * (6 / Real.pi ^ 2 * Real.log (D / Y) + cᵤ) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg hρ0 hD0.le)
    _ = _ := by ring

/-- **Ramaré's Lemma 7.2, with one ratio.** Let `K` be a natural number, and suppose that
`|R₂*(y)| ≤ ρ y` for every `y ≥ K + 1` and that `|M(x)| ≤ x / A` for every `x ≥ X`. Then for
every real `D > 0` with `D ≥ (K + 1) X` and
`∑_{ℓ ≤ D / (K + 1)} μ(ℓ)² / ℓ ≤ (6 / π²) log (D / (K + 1)) + cᵤ`,
`|∑_{d ≤ D} μ(d) log² d| / D ≤ 2γ / D + ρ ((6 / π²) log (D / (K + 1)) + cᵤ) + S_K / A`, where
`S_K = ∑_{k ≤ K} |Λ * Λ - Λ · log + 2γ|(k) / k + |R₂*(K)| / K`. -/
theorem abs_sum_moebius_mul_log_sq_div_le_of_abs_selbergRemainder_le {ρ A X cᵤ D : ℝ} {K : ℕ}
    (hρ : ∀ y : ℝ, K + 1 ≤ y → |selbergRemainder y| ≤ ρ * y)
    (hM : ∀ x, X ≤ x → |moebiusSum x| ≤ x / A)
    (hQ : ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ ≤
      6 / Real.pi ^ 2 * Real.log (D / (K + 1)) + cᵤ)
    (hD0 : 0 < D) (hD : (K + 1) * X ≤ D) :
    |∑ d ∈ Icc 1 ⌊D⌋₊, (μ d : ℝ) * Real.log d ^ 2| / D ≤
      2 * Real.eulerMascheroniConstant / D +
        ρ * (6 / Real.pi ^ 2 * Real.log (D / (K + 1)) + cᵤ) +
        (∑ k ∈ Icc 1 K,
            |(Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant| / k +
          |selbergRemainder K| / K) / A := by
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  have h' := sum_sq_moebius_mul_abs_selbergRemainder_le hK0 hρ hQ hD0
  rw [div_le_iff₀ hD0, add_mul, add_mul, div_mul_cancel₀ _ hD0.ne']
  linarith [abs_sum_moebius_mul_log_sq_le_of_add_one_mul_le hM hD0 hD]

/-! ### The form with square-root bounds below `Y` -/

/-- If `u` has derivative `u'` at `D / t`, with `D, t > 0`, then `s ↦ u (D / s) / √(D / s)` has
derivative `(u (D / t) - 2 (D / t) u') / (2 t √(D / t))` at `t`. -/
private theorem hasDerivAt_comp_div_div_sqrt_div {u : ℝ → ℝ} {u' D t : ℝ} (hD : 0 < D)
    (ht : 0 < t) (hu : HasDerivAt u u' (D / t)) :
    HasDerivAt (fun s ↦ u (D / s) / √(D / s))
      ((u (D / t) - 2 * (D / t) * u') / (2 * t * √(D / t))) t := by
  have hy : 0 < D / t := div_pos hD ht
  have hq : HasDerivAt (fun s ↦ D / s) ((0 * t - D * 1) / t ^ 2) t :=
    (hasDerivAt_const t D).div (hasDerivAt_id' t) ht.ne'
  have hs : √(D / t) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  refine ((hu.comp t hq).div (hq.sqrt hy.ne') hs).congr_deriv ?_
  rw [Function.comp_apply]
  -- With `s = √(D / t)`, write `D = s² t`; the identity is then one of rational functions.
  have hss : D = √(D / t) ^ 2 * t := by rw [Real.sq_sqrt hy.le, div_mul_cancel₀ _ ht.ne']
  generalize u (D / t) = U at *
  generalize √(D / t) = s at *
  subst hss
  field_simp
  ring

/-- The weight `t ↦ log (D / t) / √(D / t)` has derivative `(log (D / t) - 2) / (2 t √(D / t))`
at `t > 0`; it is nondecreasing where `D / t ≥ e²`. -/
private theorem hasDerivAt_log_div_div_sqrt_div {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.log (D / s) / √(D / s))
      ((Real.log (D / t) - 2) / (2 * t * √(D / t))) t := by
  convert hasDerivAt_comp_div_div_sqrt_div hD ht
    (Real.hasDerivAt_log (div_pos hD ht).ne') using 2
  rw [mul_assoc, mul_inv_cancel₀ (div_pos hD ht).ne', mul_one]

/-- A primitive of `t ↦ c (log (D / t) / √(D / t)) / t` on `t > 0`:
`t ↦ c · 2 (log (D / t) + 2) / √(D / t)`, from `∫ log y · y^(-3/2) dy = -2 (log y + 2) / √y`. -/
private theorem hasDerivAt_two_mul_log_div_add_two_div_sqrt_div {c D t : ℝ} (hD : 0 < D)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ c * (2 * (Real.log (D / s) + 2) / √(D / s)))
      (c * (Real.log (D / t) / √(D / t)) / t) t := by
  have hy : 0 < D / t := div_pos hD ht
  have hs : √(D / t) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  convert (hasDerivAt_comp_div_div_sqrt_div hD ht
    (((Real.hasDerivAt_log hy.ne').add_const 2).const_mul 2)).const_mul c using 1
  field_simp
  ring

/-- The sum of `μ(k)² / k` against the weight `c log (D / k) / √(D / k)` over `p < k ≤ q`, when
`c ≥ 0`, `0 < p ≤ q` and `e² q ≤ D`, so that the weight is nonnegative and nondecreasing, given
the upper bound `cᵤ` for `∑_{ℓ ≤ t} μ(ℓ)² / ℓ` at `t = q` and the lower bound `cₗ` on `[p, q]`:
with `F(y) = 2 (log y + 2) / √y`, it is at most
`(6 / π²) c (F(D / q) - F(D / p)) + (cᵤ - cₗ) c log (D / q) / √(D / q)`. -/
private theorem sum_Ioc_sq_moebius_div_mul_le {c p q D cₗ cᵤ : ℝ} (hc : 0 ≤ c) (hp0 : 0 < p)
    (hpq : p ≤ q) (hqD : Real.exp 2 * q ≤ D)
    (hQu : ∑ ℓ ∈ Icc 1 ⌊q⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ ≤ 6 / Real.pi ^ 2 * Real.log q + cᵤ)
    (hQl : ∀ t ∈ Set.Icc p q,
      6 / Real.pi ^ 2 * Real.log t + cₗ ≤ ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ) :
    ∑ k ∈ Ioc ⌊p⌋₊ ⌊q⌋₊, (μ k : ℝ) ^ 2 / k * (c * (Real.log (D / k) / √(D / k))) ≤
      6 / Real.pi ^ 2 * (c * (2 * (Real.log (D / q) + 2) / √(D / q)) -
          c * (2 * (Real.log (D / p) + 2) / √(D / p))) +
        (cᵤ - cₗ) * (c * (Real.log (D / q) / √(D / q))) := by
  have hD : 0 < D := (mul_pos (Real.exp_pos 2) (hp0.trans_le hpq)).trans_le hqD
  have hpos (t : ℝ) (ht : t ∈ Set.Icc p q) : 0 < t := hp0.trans_le ht.1
  -- On `[p, q]` the argument `D / t` is at least `e²`, so `log (D / t) ≥ 2`.
  have hlog (t : ℝ) (ht : t ∈ Set.Icc p q) : 2 ≤ Real.log (D / t) := by
    rw [Real.le_log_iff_exp_le (div_pos hD (hpos t ht)), le_div_iff₀ (hpos t ht)]
    nlinarith [Real.exp_pos 2, ht.2]
  have hcont (t : ℝ) (ht : t ∈ Set.Icc p q) :
      ContinuousAt (fun s ↦ c * ((Real.log (D / s) - 2) / (2 * s * √(D / s)))) t := by
    have h0 : t ≠ 0 := (hpos t ht).ne'
    have h1 : D / t ≠ 0 := (div_pos hD (hpos t ht)).ne'
    have h2 : 2 * t * √(D / t) ≠ 0 :=
      (mul_pos (mul_pos two_pos (hpos t ht)) (Real.sqrt_pos.2 (div_pos hD (hpos t ht)))).ne'
    fun_prop (disch := assumption)
  have hcont' (t : ℝ) (ht : t ∈ Set.Icc p q) :
      ContinuousAt (fun s ↦ c * (Real.log (D / s) / √(D / s)) / s) t := by
    have h0 : t ≠ 0 := (hpos t ht).ne'
    have h1 : D / t ≠ 0 := (div_pos hD (hpos t ht)).ne'
    have h2 : √(D / t) ≠ 0 := (Real.sqrt_pos.2 (div_pos hD (hpos t ht))).ne'
    fun_prop (disch := assumption)
  have huIcc : Set.uIcc p q = Set.Icc p q := Set.uIcc_of_le hpq
  have habel := sum_Ioc_mul_le_integral_div_add (a := fun k ↦ (μ k : ℝ) ^ 2 / k)
    (w := fun s ↦ c * (Real.log (D / s) / √(D / s)))
    (w' := fun t ↦ c * ((Real.log (D / t) - 2) / (2 * t * √(D / t)))) (κ := 6 / Real.pi ^ 2)
    hp0 hpq (fun t ht ↦ (hasDerivAt_log_div_div_sqrt_div hD (hpos t ht)).const_mul c)
    (ContinuousOn.intervalIntegrable (huIcc ▸ fun t ht ↦ (hcont t ht).continuousWithinAt))
    (fun t ht ↦ mul_nonneg hc (div_nonneg (by linarith [hlog t ht]) (by
      have := hpos t ht
      positivity)))
    (mul_nonneg hc (div_nonneg (by linarith [hlog p ⟨le_rfl, hpq⟩]) (Real.sqrt_nonneg _)))
    hQl hQu
  have hint : ∫ t in p..q, c * (Real.log (D / t) / √(D / t)) / t =
      c * (2 * (Real.log (D / q) + 2) / √(D / q)) -
        c * (2 * (Real.log (D / p) + 2) / √(D / p)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_two_mul_log_div_add_two_div_sqrt_div hD (hpos t (huIcc ▸ ht)))
      (ContinuousOn.intervalIntegrable (huIcc ▸ fun t ht ↦ (hcont' t ht).continuousWithinAt))
  rw [hint] at habel
  exact habel

/-- `μ(ℓ)² |R₂*(D / ℓ)| ≤ D (μ(ℓ)² / ℓ) c log (D / ℓ) / √(D / ℓ)` from
`|R₂*(D / ℓ)| ≤ c √(D / ℓ) log (D / ℓ)`. -/
private theorem sq_moebius_mul_abs_selbergRemainder_le {c D : ℝ} {ℓ : ℕ} (hD : 0 < D)
    (hℓ : (0 : ℝ) < ℓ) (h : |selbergRemainder (D / ℓ)| ≤ c * √(D / ℓ) * Real.log (D / ℓ)) :
    (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤
      D * ((μ ℓ : ℝ) ^ 2 / ℓ * (c * (Real.log (D / ℓ) / √(D / ℓ)))) := by
  have hy : 0 < D / ℓ := div_pos hD hℓ
  have hs : √(D / ℓ) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  -- With `s = √(D / ℓ)`, write `D = s² ℓ`; the identity is then one of rational functions.
  have hss : D = √(D / ℓ) ^ 2 * ℓ := by rw [Real.sq_sqrt hy.le, div_mul_cancel₀ _ hℓ.ne']
  generalize Real.log (D / ℓ) = L
  generalize √(D / ℓ) = s at *
  subst hss
  field_simp

/-- For `ℓ` with `⌊D / b⌋₊ < ℓ ≤ ⌊D / a⌋₊`, where `0 < a`, `0 < b` and `0 < D`, the argument
`D / ℓ` lies in `[a, b)`. -/
private theorem le_div_natCast_and_div_natCast_lt {a b D : ℝ} {ℓ : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hD : 0 < D) (hℓ : ℓ ∈ Ioc ⌊D / b⌋₊ ⌊D / a⌋₊) :
    (0 : ℝ) < ℓ ∧ a ≤ D / ℓ ∧ D / ℓ < b := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hℓ
  have hlo' := (div_lt_iff₀ hb).mp ((Nat.floor_lt (div_pos hD hb).le).mp hlo)
  have hhi' := (le_div_iff₀ ha).mp ((Nat.le_floor_iff (div_pos hD ha).le).mp hhi)
  have hℓ0 : (0 : ℝ) < ℓ := by nlinarith
  exact ⟨hℓ0, by rw [le_div_iff₀ hℓ0]; linarith, by rw [div_lt_iff₀ hℓ0]; linarith⟩

/-- The part of the sum with `K + 1 ≤ D / ℓ < Y`, under the square-root bounds
`|R₂*(y)| ≤ c₁ √y log y` on `[K + 1, Y₀]` and `≤ c₂ √y log y` on `(Y₀, Y)`: summation by parts
against the weights `c₁ g(D / ℓ)` on `D / Y < ℓ ≤ D / (K + 1)` and `(c₂ - c₁) g(D / ℓ)` on
`D / Y < ℓ ≤ D / Y₀`, with `g(y) = log y / √y`. -/
private theorem sum_Ioc_sq_moebius_mul_abs_selbergRemainder_le {c₁ c₂ cₗ cᵤ Y₀ Y T D : ℝ} {K : ℕ}
    (hK : Real.exp 2 ≤ K + 1) (hY₀ : K + 1 ≤ Y₀) (hY : Y₀ ≤ Y) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (h₁ : ∀ y : ℝ, K + 1 ≤ y → y ≤ Y₀ → |selbergRemainder y| ≤ c₁ * √y * Real.log y)
    (h₂ : ∀ y, Y₀ < y → y < Y → |selbergRemainder y| ≤ c₂ * √y * Real.log y)
    (hQu : ∀ t : ℝ, T ≤ t →
      ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ ≤ 6 / Real.pi ^ 2 * Real.log t + cᵤ)
    (hQl : ∀ t : ℝ, T ≤ t →
      6 / Real.pi ^ 2 * Real.log t + cₗ ≤ ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ)
    (hT : T ≤ D / Y) (hD0 : 0 < D) :
    ∑ ℓ ∈ Ioc ⌊D / Y⌋₊ ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤
      ((cᵤ - cₗ) * (c₁ * (Real.log (K + 1) / √(K + 1)) + (c₂ - c₁) * (Real.log Y₀ / √Y₀)) +
        6 / Real.pi ^ 2 * (c₁ * (2 * (Real.log (K + 1) + 2) / √(K + 1) -
            2 * (Real.log Y₀ + 2) / √Y₀) +
          c₂ * (2 * (Real.log Y₀ + 2) / √Y₀ - 2 * (Real.log Y + 2) / √Y))) * D := by
  have hK0 : (0 : ℝ) < K + 1 := by linarith [Real.exp_pos 2]
  have hY₀pos : 0 < Y₀ := by linarith
  have hYpos : 0 < Y := by linarith
  -- The cut points `0 < D / Y ≤ D / Y₀ ≤ D / (K + 1)`, and `e² D / (K + 1) ≤ D`.
  have hT₀₁ : D / Y ≤ D / Y₀ := div_le_div_of_nonneg_left hD0.le hY₀pos hY
  have hT₁₂ : D / Y₀ ≤ D / (K + 1) := div_le_div_of_nonneg_left hD0.le hK0 hY₀
  have hT₂D : Real.exp 2 * (D / (K + 1)) ≤ D := by
    rw [mul_div_assoc', div_le_iff₀ hK0, mul_comm]
    exact mul_le_mul_of_nonneg_left hK hD0.le
  have hT₁D : Real.exp 2 * (D / Y₀) ≤ D :=
    (mul_le_mul_of_nonneg_left hT₁₂ (Real.exp_pos 2).le).trans hT₂D
  -- Term by term: `Y₀ ≤ D / ℓ < Y` on the first range, `K + 1 ≤ D / ℓ < Y₀` on the second.
  have hpiece₁ (ℓ : ℕ) (hℓ : ℓ ∈ Ioc ⌊D / Y⌋₊ ⌊D / Y₀⌋₊) :
      (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤
        D * ((μ ℓ : ℝ) ^ 2 / ℓ * (c₁ * (Real.log (D / ℓ) / √(D / ℓ))) +
          (μ ℓ : ℝ) ^ 2 / ℓ * ((c₂ - c₁) * (Real.log (D / ℓ) / √(D / ℓ)))) := by
    obtain ⟨hℓ0, hyY₀, hyY⟩ := le_div_natCast_and_div_natCast_lt hY₀pos hYpos hD0 hℓ
    have hbd : |selbergRemainder (D / ℓ)| ≤ c₂ * √(D / ℓ) * Real.log (D / ℓ) := by
      rcases hyY₀.eq_or_lt with h | h
      · have hlog : 0 ≤ √(D / ℓ) * Real.log (D / ℓ) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
        calc _ ≤ c₁ * √(D / ℓ) * Real.log (D / ℓ) := h₁ _ (by linarith) h.ge
          _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hc hlog
      · exact h₂ _ h hyY
    exact (sq_moebius_mul_abs_selbergRemainder_le hD0 hℓ0 hbd).trans_eq (by ring)
  have hpiece₂ (ℓ : ℕ) (hℓ : ℓ ∈ Ioc ⌊D / Y₀⌋₊ ⌊D / (K + 1)⌋₊) :
      (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤
        D * ((μ ℓ : ℝ) ^ 2 / ℓ * (c₁ * (Real.log (D / ℓ) / √(D / ℓ)))) := by
    obtain ⟨hℓ0, hyK, hyY₀⟩ := le_div_natCast_and_div_natCast_lt hK0 hY₀pos hD0 hℓ
    exact sq_moebius_mul_abs_selbergRemainder_le hD0 hℓ0 (h₁ _ hyK hyY₀.le)
  -- Summation by parts against the squarefree sums, for each weight.
  have e₁ := mul_le_mul_of_nonneg_left (sum_Ioc_sq_moebius_div_mul_le (D := D) hc₁
    (div_pos hD0 hYpos) (hT₀₁.trans hT₁₂) hT₂D (hQu _ (hT.trans (hT₀₁.trans hT₁₂)))
    fun t ht ↦ hQl t (hT.trans ht.1)) hD0.le
  have e₂ := mul_le_mul_of_nonneg_left (sum_Ioc_sq_moebius_div_mul_le (D := D)
    (sub_nonneg.mpr hc) (div_pos hD0 hYpos) hT₀₁ hT₁D (hQu _ (hT.trans hT₀₁))
    fun t ht ↦ hQl t (hT.trans ht.1)) hD0.le
  rw [div_div_cancel₀ hD0.ne', div_div_cancel₀ hD0.ne'] at e₁ e₂
  -- The sum, split at `D / Y₀`.
  have hn₀₁ : ⌊D / Y⌋₊ ≤ ⌊D / Y₀⌋₊ := Nat.floor_le_floor hT₀₁
  have hn₁₂ : ⌊D / Y₀⌋₊ ≤ ⌊D / (K + 1)⌋₊ := Nat.floor_le_floor hT₁₂
  have hS₁ := sum_le_sum hpiece₁
  have hS₂ := sum_le_sum hpiece₂
  rw [← mul_sum, sum_add_distrib] at hS₁
  rw [← mul_sum] at hS₂
  have hrec := congrArg (D * ·) (sum_Ioc_consecutive
    (fun ℓ : ℕ ↦ (μ ℓ : ℝ) ^ 2 / ℓ * (c₁ * (Real.log (D / ℓ) / √(D / ℓ)))) hn₀₁ hn₁₂)
  rw [← sum_Ioc_consecutive _ hn₀₁ hn₁₂]
  linear_combination hS₁ + hS₂ + e₁ + e₂ + hrec

/-- **The sum over `R₂*` in Ramaré's Lemma 7.2, with square-root bounds below `Y`.** Let
`K + 1 ≥ e²`, `K + 1 ≤ Y₀ ≤ Y` and `c₁ ≤ c₂`. Suppose that `|R₂*(y)| ≤ ρ y` for every `y ≥ Y`, that
`|R₂*(y)| ≤ c₁ √y log y` for `K + 1 ≤ y ≤ Y₀` and `|R₂*(y)| ≤ c₂ √y log y` for `Y₀ < y < Y`, and
that `(6 / π²) log t + cₗ ≤ ∑_{ℓ ≤ t} μ(ℓ)² / ℓ ≤ (6 / π²) log t + cᵤ` for every `t ≥ T`. Then for
every real `D > 0` with `D / Y ≥ T`,
`∑_{ℓ ≤ D / (K + 1)} μ(ℓ)² |R₂*(D / ℓ)| ≤ (ρ ((6 / π²) log (D / Y) + cᵤ)
  + (cᵤ - cₗ) (g(K + 1) + J) + (6 / π²) ∫_{K + 1}^{Y} g(y) dy / y) D`,
where `g(y) = c₁ log y / √y` on `[K + 1, Y₀]` and `g(y) = c₂ log y / √y` on `(Y₀, Y)`, and
`J = (c₂ - c₁) log Y₀ / √Y₀`. The integral is written in closed form, with
`∫_a^b log y / y^(3/2) dy = F(a) - F(b)` for `F(y) = 2 (log y + 2) / √y`. -/
theorem sum_sq_moebius_mul_abs_selbergRemainder_le_of_le_sqrt_mul_log
    {ρ c₁ c₂ cₗ cᵤ Y₀ Y T D : ℝ} {K : ℕ} (hK : Real.exp 2 ≤ K + 1) (hY₀ : K + 1 ≤ Y₀)
    (hY : Y₀ ≤ Y) (hc : c₁ ≤ c₂) (hρ : ∀ y, Y ≤ y → |selbergRemainder y| ≤ ρ * y)
    (h₁ : ∀ y : ℝ, K + 1 ≤ y → y ≤ Y₀ → |selbergRemainder y| ≤ c₁ * √y * Real.log y)
    (h₂ : ∀ y, Y₀ < y → y < Y → |selbergRemainder y| ≤ c₂ * √y * Real.log y)
    (hQu : ∀ t : ℝ, T ≤ t →
      ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ ≤ 6 / Real.pi ^ 2 * Real.log t + cᵤ)
    (hQl : ∀ t : ℝ, T ≤ t →
      6 / Real.pi ^ 2 * Real.log t + cₗ ≤ ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ)
    (hT : T ≤ D / Y) (hD0 : 0 < D) :
    ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| ≤
      (ρ * (6 / Real.pi ^ 2 * Real.log (D / Y) + cᵤ) +
        (cᵤ - cₗ) * (c₁ * (Real.log (K + 1) / √(K + 1)) +
          (c₂ - c₁) * (Real.log Y₀ / √Y₀)) +
        6 / Real.pi ^ 2 * (c₁ * (2 * (Real.log (K + 1) + 2) / √(K + 1) -
            2 * (Real.log Y₀ + 2) / √Y₀) +
          c₂ * (2 * (Real.log Y₀ + 2) / √Y₀ - 2 * (Real.log Y + 2) / √Y))) * D := by
  have hKpos : (1 : ℝ) < K + 1 := (Real.one_lt_exp_iff.2 two_pos).trans_le hK
  have hYpos : 0 < Y := by linarith
  -- `c₁ ≥ 0`, from the bound at `y = K + 1`, where `√y log y > 0`.
  have hc₁ : 0 ≤ c₁ := by
    have h := (abs_nonneg _).trans (h₁ (K + 1) le_rfl hY₀)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h
      (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.log_pos hKpos))
  -- The sum over `ℓ ≤ D / (K + 1)`, split at `D / Y`.
  have hsplit : ∑ ℓ ∈ Icc 1 ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| =
      ∑ ℓ ∈ Icc 1 ⌊D / Y⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| +
        ∑ ℓ ∈ Ioc ⌊D / Y⌋₊ ⌊D / (K + 1)⌋₊, (μ ℓ : ℝ) ^ 2 * |selbergRemainder (D / ℓ)| := by
    have hI (n : ℕ) : Icc 1 n = Ioc 0 n := Icc_add_one_left_eq_Ioc 0 n
    rw [hI, hI, sum_Ioc_consecutive _ (Nat.zero_le _)
        (Nat.floor_le_floor (div_le_div_of_nonneg_left hD0.le (by linarith) (by linarith)))]
  have hS₀ := sum_sq_moebius_mul_abs_selbergRemainder_le hYpos hρ (hQu _ hT) hD0
  have hS₁ := sum_Ioc_sq_moebius_mul_abs_selbergRemainder_le hK hY₀ hY hc₁ hc h₁ h₂ hQu hQl hT
    hD0
  rw [hsplit]
  linear_combination hS₀ + hS₁

/-- **Ramaré's Lemma 7.2, with square-root bounds below `Y`.** Let `K` be a natural number with
`K + 1 ≥ e²`, and let `K + 1 ≤ Y₀ ≤ Y` and `c₁ ≤ c₂`. Suppose that `|R₂*(y)| ≤ ρ y` for every
`y ≥ Y`, that `|R₂*(y)| ≤ c₁ √y log y` for `K + 1 ≤ y ≤ Y₀` and `|R₂*(y)| ≤ c₂ √y log y` for
`Y₀ < y < Y`, that `|M(x)| ≤ x / A` for every `x ≥ X`, and that
`(6 / π²) log t + cₗ ≤ ∑_{ℓ ≤ t} μ(ℓ)² / ℓ ≤ (6 / π²) log t + cᵤ` for every `t ≥ T`. Then for
every real `D > 0` with `D ≥ (K + 1) X` and `D / Y ≥ T`,
`|∑_{d ≤ D} μ(d) log² d| / D ≤ 2γ / D + ρ ((6 / π²) log (D / Y) + cᵤ)
  + (cᵤ - cₗ) (g(K + 1) + J) + (6 / π²) ∫_{K + 1}^{Y} g(y) dy / y + S_K / A`,
where `g(y) = c₁ log y / √y` on `[K + 1, Y₀]` and `g(y) = c₂ log y / √y` on `(Y₀, Y)`,
`J = (c₂ - c₁) log Y₀ / √Y₀` and `S_K = ∑_{k ≤ K} |Λ * Λ - Λ · log + 2γ|(k) / k + |R₂*(K)| / K`.
The integral is written in closed form, with `∫_a^b log y / y^(3/2) dy = F(a) - F(b)` for
`F(y) = 2 (log y + 2) / √y`. -/
theorem abs_sum_moebius_mul_log_sq_div_le_of_abs_selbergRemainder_le_sqrt_mul_log
    {ρ A X c₁ c₂ cₗ cᵤ Y₀ Y T D : ℝ} {K : ℕ} (hK : Real.exp 2 ≤ K + 1) (hY₀ : K + 1 ≤ Y₀)
    (hY : Y₀ ≤ Y) (hc : c₁ ≤ c₂) (hρ : ∀ y, Y ≤ y → |selbergRemainder y| ≤ ρ * y)
    (h₁ : ∀ y : ℝ, K + 1 ≤ y → y ≤ Y₀ → |selbergRemainder y| ≤ c₁ * √y * Real.log y)
    (h₂ : ∀ y, Y₀ < y → y < Y → |selbergRemainder y| ≤ c₂ * √y * Real.log y)
    (hM : ∀ x, X ≤ x → |moebiusSum x| ≤ x / A)
    (hQu : ∀ t : ℝ, T ≤ t →
      ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ ≤ 6 / Real.pi ^ 2 * Real.log t + cᵤ)
    (hQl : ∀ t : ℝ, T ≤ t →
      6 / Real.pi ^ 2 * Real.log t + cₗ ≤ ∑ ℓ ∈ Icc 1 ⌊t⌋₊, (μ ℓ : ℝ) ^ 2 / ℓ)
    (hT : T ≤ D / Y) (hD0 : 0 < D) (hD : (K + 1) * X ≤ D) :
    |∑ d ∈ Icc 1 ⌊D⌋₊, (μ d : ℝ) * Real.log d ^ 2| / D ≤
      2 * Real.eulerMascheroniConstant / D + ρ * (6 / Real.pi ^ 2 * Real.log (D / Y) + cᵤ) +
        (cᵤ - cₗ) * (c₁ * (Real.log (K + 1) / √(K + 1)) +
          (c₂ - c₁) * (Real.log Y₀ / √Y₀)) +
        6 / Real.pi ^ 2 * (c₁ * (2 * (Real.log (K + 1) + 2) / √(K + 1) -
            2 * (Real.log Y₀ + 2) / √Y₀) +
          c₂ * (2 * (Real.log Y₀ + 2) / √Y₀ - 2 * (Real.log Y + 2) / √Y)) +
        (∑ k ∈ Icc 1 K,
            |(Λ * Λ) k - Λ k * Real.log k + 2 * Real.eulerMascheroniConstant| / k +
          |selbergRemainder K| / K) / A := by
  have hS := sum_sq_moebius_mul_abs_selbergRemainder_le_of_le_sqrt_mul_log hK hY₀ hY hc hρ h₁ h₂
    hQu hQl hT hD0
  have hred := abs_sum_moebius_mul_log_sq_le_of_add_one_mul_le hM hD0 hD
  have hγD : 2 * Real.eulerMascheroniConstant / D * D = 2 * Real.eulerMascheroniConstant :=
    div_mul_cancel₀ _ hD0.ne'
  rw [div_le_iff₀ hD0]
  linear_combination hred + hS - hγD

end TauCeti
