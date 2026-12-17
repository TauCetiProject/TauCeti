/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.AnalyticTsum
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The regularized hypergeometric series as a function of its parameters

Mathlib's `Complex.regularizedHGFun a b z` is the sum of the regularized hypergeometric series
`∑ₙ (a₁)ₙ ⋯ (a_p)ₙ zⁿ/(Γ(b₁ + n) ⋯ Γ(b_q + n) n!)`. Write its parameters as vectors
`α : Fin p → ℂ` and `β : Fin q → ℂ`, that is `a = univ.val.map α` and `b = univ.val.map β`. Every
term of the series is then entire in `(α, β, z)`, because `1/Γ` is entire. When `p ≤ q + 1` the
series converges locally uniformly in all variables on `{(α, β, z) | ‖z‖ < 1}`, and when `p ≤ q`
on the whole space. So its sum is jointly holomorphic there (DLMF §16.2(v)).

The local bound is the classical majorant argument. On a ball where every parameter has norm at
most `M - 1` and `‖z‖ ≤ r`, the estimates `|(α)ₙ| ≤ (M)ₙ` and, from the index `M` on,
`|1/Γ(β + M + k)| ≤ C/k!` dominate the term of index `M + k` by a constant times the term of
index `k` of the series with `p` upper parameters `2M` and `q` lower parameters `1` at the point
`r`. That series converges absolutely for every `r` when `p ≤ q`, and for `r < 1` when
`p = q + 1`. This generalises to all `p` and `q` the in-tree majorant argument for `₀F₁`
(`Complex.analyticAt_uncurry_regularizedHGFun_zero_singleton`). The joint holomorphy of the
regularized Kummer function `₁F₁`, of `₁F₂(1; b₁, b₂; x)` and of Gauss's `₂F₁`
(`Complex.differentiable_regularizedHGFun_singleton`,
`Complex.analyticAt_uncurry_regularizedHGFun_one_pair`,
`Complex.analyticAt_uncurry_regularizedGaussHGFun`) are special cases of the theorem here.

## Main results

* `Complex.analyticOnNhd_uncurry_regularizedHGFun`: for `p ≤ q + 1`,
  `(α, β, z) ↦ regularizedHGFun (univ.val.map α) (univ.val.map β) z` is analytic on
  `(Fin p → ℂ) × (Fin q → ℂ) × ℂ` where `‖z‖ < 1`, and everywhere when `p ≤ q`.

## References

* NIST Digital Library of Mathematical Functions, §16.2(v).
-/

public section

noncomputable section

open Filter Finset
open scoped Nat

namespace Complex

variable {p q : ℕ}

/-- The coefficients of the regularized hypergeometric series with parameter vectors `α` and `β`,
as finite products: `(α₁)ₙ ⋯ (α_p)ₙ / (n! Γ(β₁ + n) ⋯ Γ(β_q + n))`. -/
private theorem regularizedHGFunCoeff_map_univ (α : Fin p → ℂ) (β : Fin q → ℂ) (n : ℕ) :
    regularizedHGFunCoeff (univ.val.map α) (univ.val.map β) n =
      (∏ i, (ascPochhammer ℂ n).eval (α i)) * ((n ! : ℂ)⁻¹ * ∏ j, (Gamma (β j + n))⁻¹) := by
  simp only [regularizedHGFunCoeff, Multiset.map_map, Function.comp_def, prod_map_val,
    div_eq_mul_inv, mul_inv, prod_inv_distrib]

/-- Each term of the regularized hypergeometric series is entire in the parameter vectors and the
argument. -/
private theorem differentiable_regularizedHGFunCoeff_map_univ_mul_pow (n : ℕ) :
    Differentiable ℂ fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      regularizedHGFunCoeff (univ.val.map x.1) (univ.val.map x.2.1) n * x.2.2 ^ n := by
  simp only [regularizedHGFunCoeff_map_univ]
  have hΓ (j : Fin q) : Differentiable ℂ fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      (Gamma (x.2.1 j + n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  fun_prop

/-- The norm of the term of index `k` of the majorant series, with `p` upper parameters `N` and
`q` lower parameters `1`, at a point `r ≥ 0`: `((N)ₖ)ᵖ rᵏ / (k!)^(q + 1)`. -/
private theorem norm_regularizedHGFunCoeff_replicate_mul_pow (N k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖regularizedHGFunCoeff (Multiset.replicate p (N : ℂ)) (Multiset.replicate q 1) k *
        (r : ℂ) ^ k‖ =
      (N.ascFactorial k : ℝ) ^ p * ((k ! : ℝ)⁻¹ * ((k ! : ℝ)⁻¹) ^ q) * r ^ k := by
  rw [regularizedHGFunCoeff, Multiset.map_replicate, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.prod_replicate, ascPochhammer_nat_eq_natCast_ascFactorial,
    add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]
  ring

/-- The tail estimate behind the joint holomorphy. If every upper parameter has norm at most `M`,
every lower parameter `β` has `‖β‖ + 1 ≤ M` and `‖1/Γ(β + M)‖ ≤ CΓ`, and `‖z‖ ≤ r`, then the term
of index `M + k` of the series is at most a constant times the term of index `k` of the majorant
series with upper parameters `2M` and lower parameters `1` at `r`. -/
private theorem norm_regularizedHGFunCoeff_map_univ_mul_pow_add_le {α : Fin p → ℂ}
    {β : Fin q → ℂ} {z : ℂ} {M k : ℕ} {CΓ r : ℝ} (hα : ∀ i, ‖α i‖ ≤ M)
    (hβ : ∀ j, ‖β j‖ + 1 ≤ M) (hCΓ : ∀ j, ‖(Gamma (β j + M))⁻¹‖ ≤ CΓ) (hz : ‖z‖ ≤ r) :
    ‖regularizedHGFunCoeff (univ.val.map α) (univ.val.map β) (M + k) * z ^ (M + k)‖ ≤
      (M.ascFactorial M : ℝ) ^ p * CΓ ^ q * r ^ M *
        ‖regularizedHGFunCoeff (Multiset.replicate p ((2 * M : ℕ) : ℂ))
            (Multiset.replicate q 1) k * (r : ℂ) ^ k‖ := by
  have hr₀ : 0 ≤ r := (norm_nonneg z).trans hz
  rw [norm_regularizedHGFunCoeff_replicate_mul_pow _ _ hr₀, regularizedHGFunCoeff_map_univ]
  simp only [norm_mul, norm_inv, Complex.norm_prod, norm_pow, Complex.norm_natCast]
  -- `(M)_{M + k} = (M)_M (2M)_k` bounds the upper Pochhammer symbols.
  have hpoch : ∏ i, ‖(ascPochhammer ℂ (M + k)).eval (α i)‖ ≤
      ((M.ascFactorial M : ℝ) * ((2 * M).ascFactorial k : ℝ)) ^ p := by
    have hM : (M.ascFactorial (M + k) : ℝ) = M.ascFactorial M * (2 * M).ascFactorial k := by
      rw [← Nat.ascFactorial_mul_ascFactorial M M k, two_mul, Nat.cast_mul]
    calc ∏ i, ‖(ascPochhammer ℂ (M + k)).eval (α i)‖
        ≤ ∏ _i : Fin p, (M.ascFactorial (M + k) : ℝ) :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun i _ => TauCeti.norm_ascPochhammer_eval_le_ascFactorial _ (hα i)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, hM]
  -- From the index `M` on, `1/Γ` decays factorially.
  have hgamma : ∏ j, ‖Gamma (β j + ((M + k : ℕ) : ℂ))‖⁻¹ ≤ (CΓ / k !) ^ q := by
    calc ∏ j, ‖Gamma (β j + ((M + k : ℕ) : ℂ))‖⁻¹
        ≤ ∏ _j : Fin q, CΓ / k ! := prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
          rw [← norm_inv, Nat.cast_add, ← add_assoc]
          exact norm_inv_Gamma_add_natCast_le_of_norm_le (hβ j) (hCΓ j) k
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hfac : (((M + k)! : ℕ) : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (mod_cast k.factorial_pos) (mod_cast Nat.factorial_le (Nat.le_add_left k M))
  have hgamma₀ : 0 ≤ (CΓ / k !) ^ q := (prod_nonneg fun _ _ => by positivity).trans hgamma
  calc (∏ i, ‖(ascPochhammer ℂ (M + k)).eval (α i)‖) *
        ((((M + k)! : ℕ) : ℝ)⁻¹ * ∏ j, ‖Gamma (β j + ((M + k : ℕ) : ℂ))‖⁻¹) * ‖z‖ ^ (M + k)
      ≤ ((M.ascFactorial M : ℝ) * ((2 * M).ascFactorial k : ℝ)) ^ p *
          ((k ! : ℝ)⁻¹ * (CΓ / k !) ^ q) * r ^ (M + k) := by
        gcongr
    _ = (M.ascFactorial M : ℝ) ^ p * CΓ ^ q * r ^ M *
          ((((2 * M : ℕ).ascFactorial k : ℕ) : ℝ) ^ p * ((k ! : ℝ)⁻¹ * ((k ! : ℝ)⁻¹) ^ q) *
            r ^ k) := by
        rw [div_eq_mul_inv, pow_add]
        ring

/-- **Joint holomorphy of the regularized hypergeometric series** (DLMF §16.2(v)). With `p` upper
parameters `α : Fin p → ℂ` and `q` lower parameters `β : Fin q → ℂ`, where `p ≤ q + 1`, the sum
`regularizedHGFun (univ.val.map α) (univ.val.map β) z` of the series is jointly analytic in
`(α, β, z)` at every point with `‖z‖ < 1`, and at every point when `p ≤ q`. -/
theorem analyticOnNhd_uncurry_regularizedHGFun (h : p ≤ q + 1) :
    AnalyticOnNhd ℂ (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
        regularizedHGFun (univ.val.map x.1) (univ.val.map x.2.1) x.2.2)
      {x | p = q + 1 → ‖x.2.2‖ < 1} := by
  intro x₀ hx₀
  -- A ball of radius `δ` about `x₀` on which `‖z‖ ≤ r`, with `r < 1` when `p = q + 1`.
  obtain ⟨δ, hδ, r, hr, hr₁⟩ : ∃ δ > 0, ∃ r, ‖x₀.2.2‖ + δ ≤ r ∧ (p = q + 1 → r < 1) := by
    by_cases hz : ‖x₀.2.2‖ < 1
    · exact ⟨(1 - ‖x₀.2.2‖) / 2, by linarith, (1 + ‖x₀.2.2‖) / 2, by linarith,
        fun _ => by linarith⟩
    · exact ⟨1, one_pos, ‖x₀.2.2‖ + 1, le_rfl, fun hpq => absurd (hx₀ hpq) hz⟩
  have hr₀ : 0 ≤ r := by linarith [norm_nonneg x₀.2.2]
  -- Every parameter on the ball has norm at most `M - 1`, and `1/Γ(s + M)` is bounded by `CΓ` for
  -- `‖s‖ ≤ M`.
  obtain ⟨M, hM⟩ := exists_nat_ge (‖x₀‖ + δ + 1)
  obtain ⟨CΓ, hCΓ⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    (differentiable_one_div_Gamma.comp
      (by fun_prop : Differentiable ℂ fun s : ℂ => s + M)).continuous.continuousOn
  have hu : Summable fun k => (M.ascFactorial M : ℝ) ^ p * CΓ ^ q * r ^ M *
      ‖regularizedHGFunCoeff (Multiset.replicate p ((2 * M : ℕ) : ℂ))
          (Multiset.replicate q 1) k * (r : ℂ) ^ k‖ := by
    refine Summable.mul_left _ (summable_norm_regularizedHGFun_of_mem_eball ?_)
    rcases h.lt_or_eq with h | h
    · have hc : (Multiset.replicate p ((2 * M : ℕ) : ℂ)).card ≤
          (Multiset.replicate q (1 : ℂ)).card := by
        simp only [Multiset.card_replicate]
        omega
      rw [radius_regularizedHGFunSeries_eq_top hc]
      simp
    · rw [Metric.mem_eball, edist_zero_right]
      refine enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one (by simp [h]) ?_
      rw [Complex.norm_of_nonneg hr₀]
      exact hr₁ h
  refine (TauCeti.analyticAt_tsum_of_norm_add_le
    differentiable_regularizedHGFunCoeff_map_univ_mul_pow hδ (M := M) hu fun k y hy => ?_).congr
      (Eventually.of_forall fun y => (regularizedHGFun_eq_tsum _ _ _).symm)
  have hyx : ‖y - x₀‖ < δ := mem_ball_iff_norm.1 hy
  have hy_norm : ‖y‖ + 1 ≤ M := by linarith [norm_le_insert' y x₀]
  have hy₁ (i : Fin p) : ‖y.1 i‖ ≤ ‖y‖ := (norm_le_pi_norm y.1 i).trans (norm_fst_le y)
  have hy₂ (j : Fin q) : ‖y.2.1 j‖ ≤ ‖y‖ :=
    ((norm_le_pi_norm y.2.1 j).trans (norm_fst_le y.2)).trans (norm_snd_le y)
  have hz : ‖y.2.2‖ ≤ r := by
    have : ‖y.2.2 - x₀.2.2‖ ≤ ‖y - x₀‖ := (norm_snd_le (y - x₀).2).trans (norm_snd_le (y - x₀))
    linarith [norm_le_insert' y.2.2 x₀.2.2]
  refine norm_regularizedHGFunCoeff_map_univ_mul_pow_add_le
    (fun i => by linarith [hy₁ i]) (fun j => by linarith [hy₂ j]) (fun j => hCΓ _ ?_) hz
  rw [mem_closedBall_zero_iff]
  linarith [hy₂ j]

end Complex
