/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Basic
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Algebra of Gevrey asymptotic functions

Let `f` be Gevrey asymptotic of order `s` to `∑ aₙ xⁿ` on a sector `logSector α β ρ` (in the
coordinate `x = exp ζ`) with `α < β` and `0 < ρ`. Then the series `∑ aₙ xⁿ` is a Gevrey series of
order `s`: at a fixed point of a proper subsector, `aₙ xⁿ` is the difference of the remainders
after `n` and after `n + 1` terms.

Conversely, the sum of a convergent series (Gevrey of order `0`) is Gevrey asymptotic of order `0`
to it on every sector of small enough radius: the remainder after `N` terms is a geometric tail.

Gevrey asymptotics of order `s` are stable under products and under the derivative
`d/dx = exp(−ζ) d/dζ`, for every real `s`, and the map to the asymptotic series is compatible with
both. The remainder of the product after `N` terms is `∑_{n<N} aₙ xⁿ R^g_{N−n} + R^f_N g`
(`TauCeti.mul_sub_sum_range_smul_sum_range_mul`), which is bounded using the Gevrey bound on the
coefficients `aₙ`. The derivative of the remainder after `N + 1` terms is bounded by Cauchy's
estimate on discs of a fixed radius `δ` in the coordinate `ζ`, that is of radius comparable to
`|x|`, inside a slightly larger proper subsector.

## Main results

* `TauCeti.IsGevreyAsymp.isGevrey`: a Gevrey asymptotic series is a Gevrey series.
* `TauCeti.IsGevrey.isGevreyAsymp_tsum`: the sum of a convergent series is Gevrey asymptotic to
  it.
* `TauCeti.IsGevreyAsymp.mul`: products, in a normed algebra over `ℂ`, with the Cauchy product of
  the series.
* `TauCeti.IsGevreyAsymp.exp_neg_smul_deriv`: the derivative `exp(−ζ) f′(ζ)`, in a complete normed
  space over `ℂ`, with the series `(n + 1) aₙ₊₁`.
* `TauCeti.isGevreyAsymp_mul_deriv`: both statements for complex functions.
* `TauCeti.exists_pos_widen_subsector`, `TauCeti.exp_neg_smul_sub_sum_range`: two steps of the proof
  for the derivative: a slightly larger proper subsector, and the derivative of the remainder.
* `TauCeti.mul_sub_sum_range_smul_sum_range_mul`: the remainder of a Cauchy product in `x = exp ζ`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Propositions 1.2.10 and 1.2.12,
  pp. 17–19.
-/

public section

open Set Complex Finset Metric
open scoped Nat

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Gevrey asymptotic series are Gevrey.** If `f` is Gevrey asymptotic of order `s` to
`∑ aₙ xⁿ` on `logSector α β ρ` with `α < β` and `0 < ρ`, then `a` is Gevrey of order `s`
(Loday-Richaud, Proposition 1.2.10). -/
theorem IsGevreyAsymp.isGevrey {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E} (hαβ : α < β)
    (hρ : 0 < ρ) (h : IsGevreyAsymp s a f α β ρ) : IsGevrey s a := by
  obtain ⟨C, A, hC, hA, hCA⟩ := h.exists_bound_nonneg (α' := (α + β) / 2) (β' := (α + β) / 2)
    (ρ' := ρ / 2) (by linarith) (by linarith) (half_pos hρ) (half_lt_self hρ)
  -- A point of the subsector, at `|x| = r`.
  set ζ₀ : ℂ := Real.log (ρ / 2) + (α + β) / 2 * I
  have hζ₀ (N : ℕ) := hCA N ζ₀ (by simp [ζ₀]) (by simp [ζ₀])
  set r := Real.exp ζ₀.re
  have hr : 0 < r := Real.exp_pos _
  have hb : IsGevrey s fun n : ℕ ↦ C * A ^ n * (n ! : ℝ) ^ s :=
    isGevrey_iff.2 ⟨C, A, fun n ↦ (Real.norm_of_nonneg (by positivity)).le⟩
  refine (hb.add (hb.succ.const_smul r)).of_norm_le fun n ↦ ?_
  rw [Real.norm_of_nonneg (by positivity), smul_eq_mul]
  -- The term `aₙ xⁿ` is the difference of the remainders after `n` and `n + 1` terms.
  have hterm : cexp (n * ζ₀) • a n = (f ζ₀ - ∑ k ∈ range n, cexp (k * ζ₀) • a k) -
      (f ζ₀ - ∑ k ∈ range (n + 1), cexp (k * ζ₀) • a k) := by
    rw [sum_range_succ]
    abel
  have hnorm : ‖cexp (n * ζ₀) • a n‖ = r ^ n * ‖a n‖ := by
    simp [norm_smul, Complex.norm_exp, Real.exp_natCast_mul, r]
  refine le_of_mul_le_mul_left ?_ (pow_pos hr n)
  calc r ^ n * ‖a n‖ ≤ C * A ^ n * (n ! : ℝ) ^ s * r ^ n +
        C * A ^ (n + 1) * ((n + 1)! : ℝ) ^ s * r ^ (n + 1) := by
        rw [← hnorm, hterm]
        exact norm_sub_le_of_le (hζ₀ n) (hζ₀ (n + 1))
    _ = r ^ n * (C * A ^ n * (n ! : ℝ) ^ s + r * (C * A ^ (n + 1) * ((n + 1)! : ℝ) ^ s)) := by
        ring

/-- **Convergent series are Gevrey asymptotic to their sums.** If `a` is Gevrey of order `0`, that
is `∑ aₙ xⁿ` has a positive radius of convergence, then for some `ρ > 0` the sum
`∑' n, exp (n ζ) • aₙ` of the series in the coordinate `x = exp ζ` is Gevrey asymptotic of order
`0` to `a` on every sector `logSector α β ρ`. -/
theorem IsGevrey.isGevreyAsymp_tsum [CompleteSpace E] {a : ℕ → E} (ha : IsGevrey 0 a) :
    ∃ ρ > 0, ∀ α β : ℝ, IsGevreyAsymp 0 a (fun ζ ↦ ∑' n : ℕ, cexp (n * ζ) • a n) α β ρ := by
  obtain ⟨C, A, -, hA, hCA⟩ := ha.exists_nonneg_one_le
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hc (n : ℕ) : ‖a n‖ ≤ C * A ^ n := by simpa using hCA n
  -- On `|x| < ρ = (2 A)⁻¹` the terms are bounded by `C (1 / 2)ⁿ`.
  have hx {ζ : ℂ} (hζ : ζ.re < Real.log (2 * A)⁻¹) : Real.exp ζ.re < (2 * A)⁻¹ :=
    (Real.lt_log_iff_exp_lt (by positivity)).1 hζ
  have hterm {ζ : ℂ} (hζ : ζ.re < Real.log (2 * A)⁻¹) (n : ℕ) :
      ‖cexp (n * ζ) • a n‖ ≤ C * (1 / 2) ^ n := by
    rw [Complex.exp_natCast_mul]
    exact norm_pow_smul_le_of_geometric_bound hc ((Complex.norm_exp ζ).trans_le (hx hζ).le) n
  refine ⟨(2 * A)⁻¹, by positivity, fun α β ↦ isGevreyAsymp_iff.2 ⟨?_, fun _ _ ρ' _ _ hρ' hρ ↦ ?_⟩⟩
  · exact differentiableOn_tsum_of_summable_norm (summable_geometric_two.mul_left C)
      (fun n ↦ by fun_prop) isOpen_logSector fun n ζ hζ ↦ hterm (mem_logSector.1 hζ).1 n
  · refine ⟨2 * C, A, fun N ζ hre _ ↦ ?_⟩
    have hζ : ζ.re < Real.log (2 * A)⁻¹ := hre.trans_lt (Real.log_lt_log hρ' hρ)
    -- In the coordinate `z = 1 / x = exp (-ζ)`, `|z| ≥ 2 A`.
    have hinv (n : ℕ) : (cexp (-ζ) ^ n)⁻¹ = cexp (n * ζ) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_neg, mul_neg, neg_neg]
    have hz : 2 * ‖(A : ℂ)‖ ≤ ‖cexp (-ζ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp, neg_re,
        Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)]
      exact (hx hζ).le
    have h := Asymptotics.norm_sub_sum_le_of_hasSum (z₀ := (A : ℂ)) (by simpa using hA₀.ne') hz
      (by simpa [Real.norm_of_nonneg hA₀.le] using hc)
      (Summable.of_norm_bounded (summable_geometric_two.mul_left C) (hinv · ▸ hterm hζ _)).hasSum N
    simp only [hinv, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp] at h
    simpa [Real.rpow_zero, mul_assoc] using h

end NormedSpace

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- The remainder after `N` terms of the Cauchy product of two series in `x = exp ζ`, at values
`F` and `G`, is `∑_{n<N} aₙ xⁿ (G − ∑_{m<N−n} bₘ xᵐ) + (F − ∑_{n<N} aₙ xⁿ) G`. -/
theorem mul_sub_sum_range_smul_sum_range_mul (a b : ℕ → 𝔸) (F G : 𝔸) (ζ : ℂ) (N : ℕ) :
    F * G - ∑ k ∈ range N, cexp (k * ζ) • ∑ i ∈ range (k + 1), a i * b (k - i) =
      ∑ n ∈ range N, cexp (n * ζ) • a n * (G - ∑ m ∈ range (N - n), cexp (m * ζ) • b m) +
        (F - ∑ n ∈ range N, cexp (n * ζ) • a n) * G := by
  have hterm (k i : ℕ) (hi : i ≤ k) : cexp (k * ζ) • (a i * b (k - i)) =
      cexp (i * ζ) • a i * cexp ((k - i : ℕ) * ζ) • b (k - i) := by
    rw [smul_mul_smul_comm, ← Complex.exp_add, Nat.cast_sub hi, ← add_mul, add_sub_cancel]
  have hsum : ∑ k ∈ range N, cexp (k * ζ) • ∑ i ∈ range (k + 1), a i * b (k - i) =
      ∑ n ∈ range N, cexp (n * ζ) • a n * ∑ m ∈ range (N - n), cexp (m * ζ) • b m := by
    calc _ = ∑ k ∈ range N, ∑ i ∈ range (k + 1),
          cexp (i * ζ) • a i * cexp ((k - i : ℕ) * ζ) • b (k - i) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [smul_sum]
          exact sum_congr rfl fun i hi ↦ hterm k i (Nat.lt_succ_iff.1 (mem_range.1 hi))
      _ = _ := by
          rw [sum_range_diag_flip N fun n m ↦ cexp (n * ζ) • a n * cexp (m * ζ) • b m]
          simp only [mul_sum]
  rw [hsum]
  simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul]
  abel

end Algebra

section NormedAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- **Products of Gevrey asymptotic functions.** If `f` and `g` are Gevrey asymptotic of order `s`
to `∑ aₙ xⁿ` and `∑ bₙ xⁿ` on `logSector α β ρ`, then `f g` is Gevrey asymptotic of order `s` to
the Cauchy product of the two series, for every real `s` (Loday-Richaud, Proposition 1.2.12). -/
theorem IsGevreyAsymp.mul {s α β ρ : ℝ} {a b : ℕ → 𝔸} {f g : ℂ → 𝔸}
    (hf : IsGevreyAsymp s a f α β ρ) (hg : IsGevreyAsymp s b g α β ρ) :
    IsGevreyAsymp s (fun n ↦ ∑ i ∈ range (n + 1), a i * b (n - i)) (f * g) α β ρ := by
  refine isGevreyAsymp_iff.2
    ⟨hf.differentiableOn.mul hg.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  -- An empty subsector needs no bound.
  rcases lt_or_ge β' α' with hβα | hαβ
  · exact ⟨0, 0, fun N ζ _ him ↦ absurd (him.1.trans him.2) (not_le.2 hβα)⟩
  obtain ⟨Ca, Aa, hCa, hAa, ha⟩ :=
    (hf.isGevrey (by linarith) (hρ'.trans hρ)).exists_nonneg_one_le
  obtain ⟨C₁, A₁, hC₁, hA₁, h₁⟩ := hf.exists_bound_nonneg hα hβ hρ' hρ
  obtain ⟨C₂, A₂, hC₂, hA₂, h₂⟩ := hg.exists_bound_nonneg hα hβ hρ' hρ
  -- The Cauchy product of the real majorants of `aₙ` and of the remainders of `g` is Gevrey.
  set u : ℕ → ℝ := fun n ↦ Ca * Aa ^ n * (n ! : ℝ) ^ s
  set v : ℕ → ℝ := fun m ↦ C₂ * A₂ ^ m * (m ! : ℝ) ^ s
  have hu : IsGevrey s u :=
    isGevrey_iff.2 ⟨Ca, Aa, fun n ↦ (Real.norm_of_nonneg (by positivity)).le⟩
  have hv : IsGevrey s v :=
    isGevrey_iff.2 ⟨C₂, A₂, fun m ↦ (Real.norm_of_nonneg (by positivity)).le⟩
  obtain ⟨C, A, hC, hA, huv⟩ := (hu.sum_range_mul hv).exists_nonneg_one_le
  refine ⟨C + C₁ * C₂, A * A₁, fun N ζ hre him ↦ ?_⟩
  rw [Pi.mul_apply, mul_sub_sum_range_smul_sum_range_mul, Real.exp_natCast_mul]
  set x := Real.exp ζ.re
  -- Each term of the remainder of the product is at most `x ^ N u n v (N - n)`.
  have hterm (n : ℕ) (hn : n ≤ N) :
      ‖cexp (n * ζ) • a n * (g ζ - ∑ m ∈ range (N - n), cexp (m * ζ) • b m)‖ ≤
        x ^ N * (u n * v (N - n)) := by
    have hnorm : ‖cexp (n * ζ) • a n‖ = x ^ n * ‖a n‖ := by
      simp [norm_smul, Complex.norm_exp, Real.exp_natCast_mul, x]
    have hx : x ^ N = x ^ n * x ^ (N - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
    calc _ ≤ x ^ n * u n * (v (N - n) * x ^ (N - n)) := by
          refine (norm_mul_le _ _).trans ?_
          rw [hnorm]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (ha n) (by positivity))
            (h₂ (N - n) ζ hre him) (norm_nonneg _) (by positivity)
      _ = x ^ N * (u n * v (N - n)) := by rw [hx]; ring
  -- The sum over `n < N` is part of the Cauchy product of the majorants at `N`.
  have hsum : ∑ n ∈ range N, u n * v (N - n) ≤ C * A ^ N * (N ! : ℝ) ^ s :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun _ _ _ ↦
      by positivity).trans ((Real.le_norm_self _).trans (huv N))
  calc _ ≤ x ^ N * (C * A ^ N * (N ! : ℝ) ^ s) + C₁ * A₁ ^ N * (N ! : ℝ) ^ s * x ^ N * C₂ := by
        refine norm_add_le_of_le ((norm_sum_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
        · refine (sum_le_sum fun n hn ↦ hterm n (mem_range.1 hn).le).trans ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
        · exact mul_le_mul (h₁ N ζ hre him) (by simpa using h₂ 0 ζ hre him) (norm_nonneg _)
            (by positivity)
    _ ≤ _ := by
        have hF : 0 ≤ (N ! : ℝ) ^ s * x ^ N := by positivity
        obtain ⟨h₀, h₀'⟩ : (0 : ℝ) ≤ A ∧ (0 : ℝ) ≤ A₁ := ⟨by linarith, by linarith⟩
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ (le_mul_of_one_le_right h₀ hA₁) N)
          (mul_nonneg hC hF), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀'
            (le_mul_of_one_le_left h₀' hA) N) (mul_nonneg (mul_nonneg hC₁ hC₂) hF)]

end NormedAlgebra

/-- A proper subsector `α' ≤ im ζ ≤ β'`, `re ζ ≤ log ρ'` of `logSector α β ρ` stays proper when
widened by some `δ > 0` in the coordinate `ζ`. -/
theorem exists_pos_widen_subsector {α β ρ α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β)
    (hρ' : 0 < ρ') (hρ : ρ' < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ α < α' - δ ∧ β' + δ < β ∧ Real.log ρ' + δ < Real.log ρ := by
  have hlog : Real.log ρ' < Real.log ρ := Real.log_lt_log hρ' hρ
  set δ := min (min ((α' - α) / 2) ((β - β') / 2)) ((Real.log ρ - Real.log ρ') / 2)
  have h₁ : δ ≤ (α' - α) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ (β - β') / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ (Real.log ρ - Real.log ρ') / 2 := min_le_right _ _
  exact ⟨δ, lt_min (lt_min (by linarith) (by linarith)) (by linarith), by linarith, by linarith,
    by linarith⟩

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative of the remainder after `N + 1` terms, multiplied by `exp(−ζ)`, is the remainder
of `exp(−ζ) f′` after `N` terms of the derived series. Here `D` is the value of `f′` at `ζ`. -/
theorem exp_neg_smul_sub_sum_range (a : ℕ → E) (D : E) (ζ : ℂ) (N : ℕ) :
    cexp (-ζ) • (D - ∑ n ∈ range (N + 1), (cexp (n * ζ) * (n * 1)) • a n) =
      cexp (-ζ) • D - ∑ m ∈ range N, cexp (m * ζ) • (((m : ℂ) + 1) • a (m + 1)) := by
  rw [sum_range_succ', smul_sub, smul_add, smul_sum]
  have h1 : cexp (-ζ) * cexp ζ = 1 := by rw [← Complex.exp_add, neg_add_cancel, exp_zero]
  have hm (m : ℕ) : cexp (-ζ) • ((cexp ((m + 1 : ℕ) * ζ) * ((m + 1 : ℕ) * 1)) • a (m + 1)) =
      cexp (m * ζ) • (((m : ℂ) + 1) • a (m + 1)) := by
    have hexp : cexp ((m + 1 : ℕ) * ζ) = cexp (m * ζ) * cexp ζ := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [smul_smul, smul_smul, hexp]
    congr 1
    push_cast
    linear_combination ((m + 1) * cexp (m * ζ)) * h1
  simp only [hm, Nat.cast_zero, zero_mul, mul_zero, zero_smul, smul_zero, add_zero]

/-- **Derivatives of Gevrey asymptotic functions.** If `f` is Gevrey asymptotic of order `s` to
`∑ aₙ xⁿ` on `logSector α β ρ`, then the derivative `exp(−ζ) f′(ζ)` in the coordinate
`x = exp ζ` is Gevrey asymptotic of order `s` to the derived series `∑ (n + 1) aₙ₊₁ xⁿ`, for every
real `s` (Loday-Richaud, Proposition 1.2.12). -/
theorem IsGevreyAsymp.exp_neg_smul_deriv [CompleteSpace E] {s α β ρ : ℝ} {a : ℕ → E}
    {f : ℂ → E} (hf : IsGevreyAsymp s a f α β ρ) :
    IsGevreyAsymp s (fun n ↦ ((n : ℂ) + 1) • a (n + 1)) (fun ζ ↦ cexp (-ζ) • deriv f ζ)
      α β ρ := by
  refine isGevreyAsymp_iff.2 ⟨(differentiable_exp.comp differentiable_neg).differentiableOn.smul
    (hf.differentiableOn.deriv isOpen_logSector), fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  -- Discs of radius `δ` about points of the subsector lie in a larger proper subsector.
  obtain ⟨δ, hδ, hδα, hδβ, hδρ⟩ := exists_pos_widen_subsector hα hβ hρ' hρ
  have hlog : Real.log (ρ' * Real.exp δ) = Real.log ρ' + δ := by
    rw [Real.log_mul hρ'.ne' (Real.exp_pos δ).ne', Real.log_exp]
  obtain ⟨C, A, hC, hA, hCA⟩ := hf.exists_bound_nonneg (ρ' := ρ' * Real.exp δ) hδα hδβ
    (by positivity) (by rwa [← Real.log_lt_log_iff (by positivity) (hρ'.trans hρ), hlog])
  refine ⟨C * A * Real.exp δ / δ, A * Real.exp δ * 2 ^ |s|, fun N ζ hre him ↦ ?_⟩
  set x := Real.exp ζ.re
  have hnear (w : ℂ) (hw : ‖w - ζ‖ ≤ δ) :
      w.re ≤ Real.log (ρ' * Real.exp δ) ∧ w.re ≤ ζ.re + δ ∧ w.im ∈ Icc (α' - δ) (β' + δ) := by
    have hre' := (abs_le.1 ((abs_re_le_norm (w - ζ)).trans hw)).2
    have him' := abs_le.1 ((abs_im_le_norm (w - ζ)).trans hw)
    simp only [sub_re, sub_im] at hre' him'
    exact ⟨by linarith, by linarith, by linarith [him.1], by linarith [him.2]⟩
  have hball : closedBall ζ δ ⊆ logSector α β ρ := fun w hw ↦ by
    obtain ⟨h₁, -, h₂, h₃⟩ := hnear w (mem_closedBall_iff_norm.1 hw)
    exact mem_logSector.2 ⟨by linarith, by linarith, by linarith⟩
  -- The remainder `R` after `N + 1` terms, its derivative at `ζ` and Cauchy's estimate for it.
  set R : ℂ → E := fun w ↦ f w - ∑ n ∈ range (N + 1), cexp (n * w) • a n
  have hsum : HasDerivAt (fun w ↦ ∑ n ∈ range (N + 1), cexp (n * w) • a n)
      (∑ n ∈ range (N + 1), (cexp (n * ζ) * (n * 1)) • a n) ζ :=
    HasDerivAt.fun_sum fun n _ ↦ (((hasDerivAt_id ζ).const_mul (n : ℂ)).cexp).smul_const (a n)
  have hderiv : deriv R ζ = deriv f ζ - ∑ n ∈ range (N + 1), (cexp (n * ζ) * (n * 1)) • a n :=
    ((hf.differentiableOn.differentiableAt (isOpen_logSector.mem_nhds
      (hball (mem_closedBall_self hδ.le)))).hasDerivAt.sub hsum).deriv
  have hcauchy : ‖deriv R ζ‖ ≤
      C * A ^ (N + 1) * ((N + 1)! : ℝ) ^ s * (x * Real.exp δ) ^ (N + 1) / δ := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      ((hf.differentiableOn.sub ?_).diffContOnCl_ball hball) fun w hw ↦ ?_
    · exact (Differentiable.fun_sum fun n _ ↦ by fun_prop).differentiableOn
    obtain ⟨h₁, h₂, h₃⟩ := hnear w (mem_sphere_iff_norm.1 hw).le
    refine (hCA (N + 1) w h₁ h₃).trans ?_
    gcongr
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 h₂
  rw [← exp_neg_smul_sub_sum_range, ← hderiv, norm_smul, Complex.norm_exp, neg_re, Real.exp_neg,
    Real.exp_natCast_mul]
  have hfact := Real.factorial_succ_rpow_le N s
  have hx0 : x ≠ 0 := (Real.exp_pos _).ne'
  calc x⁻¹ * ‖deriv R ζ‖
      ≤ x⁻¹ * (C * A ^ (N + 1) * ((N + 1)! : ℝ) ^ s * (x * Real.exp δ) ^ (N + 1) / δ) := by
        gcongr
    _ = C * A * Real.exp δ / δ * (A * Real.exp δ) ^ N * ((N + 1)! : ℝ) ^ s * x ^ N := by
        field_simp
        ring
    _ ≤ C * A * Real.exp δ / δ * (A * Real.exp δ) ^ N * (((2 : ℝ) ^ |s|) ^ N * (N ! : ℝ) ^ s) *
        x ^ N := by gcongr
    _ = _ := by rw [mul_pow (A * Real.exp δ)]; ring

end Deriv

/-- **Products and derivatives of complex Gevrey asymptotic functions.** If `f` and `g` are Gevrey
asymptotic of order `s` to `∑ aₙ xⁿ` and `∑ bₙ xⁿ` on `logSector α β ρ`, then `f g` is Gevrey
asymptotic of order `s` to the Cauchy product and `exp(−ζ) f′(ζ)` to `∑ (n + 1) aₙ₊₁ xⁿ`, for
every real `s` (Loday-Richaud, Proposition 1.2.12). -/
theorem isGevreyAsymp_mul_deriv {s α β ρ : ℝ} {a b : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf : IsGevreyAsymp s a f α β ρ) (hg : IsGevreyAsymp s b g α β ρ) :
    IsGevreyAsymp s (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) (f * g) α β ρ ∧
      IsGevreyAsymp s (fun n ↦ ((n : ℂ) + 1) * a (n + 1)) (fun ζ ↦ cexp (-ζ) * deriv f ζ)
        α β ρ :=
  ⟨hf.mul hg, by simpa only [smul_eq_mul] using hf.exp_neg_smul_deriv⟩

end TauCeti
