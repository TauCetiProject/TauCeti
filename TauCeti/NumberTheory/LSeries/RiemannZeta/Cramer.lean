/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ShortInterval
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.Nat.Nth
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.FiniteDifference
import TauCeti.NumberTheory.LSeries.RiemannZeta.Riesz.Window

/-!
# Cramér's theorem on primes in short intervals

Under the Riemann hypothesis, some constant `C > 0` works for every real `x ≥ 2`:
there are more than `√x` primes in `(x, x + C √x log x]`. In particular consecutive
primes have gaps bounded by `C √p log p`, where `p` is the smaller prime.
The count, consecutive gap and two-sided intervals all extend to `x^σ log x`
under the corresponding zero-free hypothesis for `1/2 ≤ σ < 1`.

We take a second difference of the first Riesz sum at the geometric progression
`x, xr, xr²`. On the prime side the difference is supported on `(x, xr²]`.
On the zero side the factors `r^ρ - 1` and `r^ρ - r` cancel both denominators at low
height, saving one logarithm compared with subtracting two global ψ estimates.

## References

* A. W. Dudek, *On the Riemann Hypothesis and the Difference Between Primes*,
  arXiv:1402.6417v2, Theorem 1, for Cramér's theorem and the gap bound.
  The geometric window here replaces the additive window used in that paper.
-/

public section

open Real Filter
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- The affine part of the main term disappears under the geometric difference.
The remaining `y log y` term contributes `x r (r - 1) log r`. -/
private theorem riesz_main_le_psi_geometric {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    x * (r - 1) * (r - 1) ≤ (r - 1) * (ψ (x * r * r) - ψ x) +
      ‖R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x‖ := by
  intro R
  let S := rieszSum (fun n ↦ (Λ n : ℂ))
  have hx₀ : 0 < x := by linarith
  have hr₀ : 0 < r := by linarith
  have h₁ := le_mul_of_one_le_right hx₀.le hr
  have h₂ := le_mul_of_one_le_right (hx₀.le.trans h₁) hr
  have hS : ‖S (x * r * r) - (1 + r : ℂ) * S (x * r) + (r : ℂ) * S x‖ ≤
      (r - 1) * (ψ (x * r * r) - ψ x) := by
    rw [Chebyshev.psi_sub_psi_eq_sum_Ioc (h₁.trans h₂)]
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using
      norm_rieszSum_geometricSecondDiff_le (fun n ↦ (Λ n : ℂ)) hr
  have he : ((x * (r - 1) * (r * log r) : ℝ) : ℂ) =
      (S (x * r * r) - (1 + r : ℂ) * S (x * r) + (r : ℂ) * S x) -
      (R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x) := by
    unfold R S
    rw [rieszRemainder_one, rieszRemainder_one, rieszRemainder_one,
      log_mul (mul_pos hx₀ hr₀).ne' hr₀.ne', log_mul hx₀.ne' hr₀.ne']
    push_cast
    ring
  calc
    _ ≤ x * (r - 1) * (r * log r) :=
      mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log hr₀.le)
        (mul_nonneg hx₀.le (sub_nonneg.mpr hr))
    _ ≤ ‖((x * (r - 1) * (r * log r) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by rw [he]; exact (norm_sub_le ..).trans (add_le_add_left hS _)

/-- A zero-free half-plane gives `ψ(x(1+δ)²) − ψ(x) ≥ xδ − A x^σ log x`
with one constant `A` over the stated range of `x` and `δ`. The weight scale
for the full zero series is `T = 1 / δ`. -/
theorem exists_mul_le_psi_sub_psi_add_of_zeroFreeRightOf {σ : ℝ} (hσ : σ ≤ 1)
    (hz : ZeroFreeRightOf σ riemannZeta) :
    ∃ A ≥ (0 : ℝ), ∀ {x δ : ℝ}, 1 ≤ x → 1 ≤ log x → δ ≤ 1 / 2 →
      1 ≤ δ * x ^ σ →
      x * δ ≤ ψ (x * (1 + δ) * (1 + δ)) - ψ x + A * x ^ σ * log x := by
  obtain ⟨C, hC, B, hB, hR⟩ := exists_norm_rieszRemainder_one_geometricSecondDiff_le
  refine ⟨2 * C + B, by positivity, fun {x δ} hx₁ hl hδ' hδx ↦ ?_⟩
  have hδ : 0 < δ := pos_of_mul_pos_left (zero_lt_one.trans_le hδx)
    (Real.rpow_nonneg (zero_le_one.trans hx₁) _)
  have hT : 2 ≤ δ⁻¹ := by rw [← one_div, le_div_iff₀ hδ]; linarith
  have hTx : δ⁻¹ ≤ x := by
    refine (show δ⁻¹ ≤ x ^ σ by rw [← one_div, div_le_iff₀ hδ, mul_comm]; exact hδx).trans ?_
    exact rpow_le_self_of_one_le hx₁ hσ
  have ht := hR hz hx₁ (r := 1 + δ) (by linarith) hT
    (by rw [add_sub_cancel_left, inv_mul_cancel₀ hδ.ne'])
  have hm := riesz_main_le_psi_geometric hx₁ (r := 1 + δ) (by linarith)
  dsimp only at ht hm
  rw [add_sub_cancel_left] at hm
  have hlog : 1 + log δ⁻¹ ≤ 2 * log x := by linarith [log_le_log (by positivity) hTx]
  have hErr : C * x ^ σ * ((1 + log δ⁻¹) / δ⁻¹) + B ≤ δ * ((2 * C + B) * x ^ σ * log x) := by
    rw [div_inv_eq_mul]
    calc
      _ ≤ C * x ^ σ * (2 * log x * δ) + B * (δ * x ^ σ * log x) := by
        refine add_le_add ?_ (le_mul_of_one_le_right hB
          (one_le_mul_of_one_le_of_one_le hδx hl))
        gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add, mul_comm δ (x * δ)]
  exact hm.trans (add_le_add le_rfl (ht.trans hErr))

/-- For `1/2 ≤ σ < 1`, a zero-free half-plane to the right of `σ` gives more
than `x^σ` primes in `(x, x + C x^σ log x]` for every real `x ≥ 2`. -/
theorem exists_lt_primeCounting_sub_of_zeroFreeRightOf {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1) (hz : ZeroFreeRightOf σ riemannZeta) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨A, _, h⟩ := exists_mul_le_psi_sub_psi_add_of_zeroFreeRightOf hσ'.le hz
  apply Chebyshev.exists_lt_primeCounting_sub_of_mul_le_psi_sub_psi_add (A := A) hσ hσ'
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hx hl
  exact fun {_} ↦ h hx hl

/-- A uniform bound on all consecutive prime gaps from any zero-free half-plane
to the right of an exponent in `[1/2,1)`. -/
theorem exists_primeGap_le_of_zeroFreeRightOf {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1) (hz : ZeroFreeRightOf σ riemannZeta) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, let p : ℝ := Nat.nth Nat.Prime n
      (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ C * p ^ σ * log p := by
  obtain ⟨C, hC, hc⟩ := exists_lt_primeCounting_sub_of_zeroFreeRightOf hσ hσ' hz
  refine ⟨C, hC, fun n ↦ ?_⟩
  let p := Nat.nth Nat.Prime n
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hπ := sub_pos.mp ((rpow_nonneg (Nat.cast_nonneg p) σ).trans_lt (hc p hp))
  rw [Nat.floor_natCast, Nat.cast_lt] at hπ
  simp only [p, Nat.primeCounting_nth_prime] at hπ
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'] at hπ
  have hnext := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) hπ)
  rw [sub_le_iff_le_add', ← Nat.le_floor_iff (by positivity)]
  exact hnext

/-- One constant bounds the distances from each real `x ≥ 2` to a prime at or below `x`
and a prime strictly above `x`. -/
theorem exists_primes_mem_Ioc_of_zeroFreeRightOf {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1) (hz : ZeroFreeRightOf σ riemannZeta) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      (∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x - C * x ^ σ * log x) x) ∧
      (∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Ioc x (x + C * x ^ σ * log x)) := by
  obtain ⟨C, hC, hg⟩ := exists_primeGap_le_of_zeroFreeRightOf hσ hσ' hz
  refine ⟨C, hC, fun x hx ↦ Nat.infinite_setOfPred_prime.exists_mem_Ioc_of_nth_gap_le
    (b := 2)
    ⟨2, Nat.prime_two, by norm_num, by simpa⟩ fun n hn hnx ↦ ?_⟩
  refine (hg n).trans ?_
  have h₀ : 0 < (Nat.nth Nat.Prime n : ℝ) := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ (Nat.nth Nat.Prime n : ℝ))
  have hm := rpow_le_rpow h₀.le hnx (show 0 ≤ σ by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le)
    (log_le_log h₀ hnx) hl (by positivity)

end TauCeti

open TauCeti

namespace RiemannHypothesis

/-- **Cramér's theorem.** Under RH, for one positive constant `C` and every real
`x ≥ 2`, more than `√x` primes lie in `(x, x + C √x log x]`. -/
theorem cramer_primeCounting (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → √x <
      (Nat.primeCounting ⌊x + C * √x * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  simpa only [sqrt_eq_rpow] using exists_lt_primeCounting_sub_of_zeroFreeRightOf
    le_rfl (by norm_num) (riemannHypothesis_iff_zeroFreeRightOf.mp h)

/-- **Cramér's prime gap bound.** This uses the zero-based enumeration of primes,
so the bound includes the first gap from `2` to `3`. -/
theorem cramer_primeGap (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, let p : ℝ := Nat.nth Nat.Prime n
      (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ C * √p * log p := by
  simpa only [sqrt_eq_rpow] using exists_primeGap_le_of_zeroFreeRightOf
    le_rfl (by norm_num) (riemannHypothesis_iff_zeroFreeRightOf.mp h)

/-- With a single constant, one gets a prime up to and including the starting
point and a strictly larger prime in the forward interval. -/
theorem cramer_intervals (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      (∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x - C * √x * log x) x) ∧
      (∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Ioc x (x + C * √x * log x)) := by
  simpa only [sqrt_eq_rpow] using exists_primes_mem_Ioc_of_zeroFreeRightOf
    le_rfl (by norm_num) (riemannHypothesis_iff_zeroFreeRightOf.mp h)

end RiemannHypothesis
