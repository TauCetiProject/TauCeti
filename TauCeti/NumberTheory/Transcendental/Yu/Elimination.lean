/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Exp.Elimination
public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Delta

/-!
# Eliminating a logarithm from Yu's auxiliary function

In Yu's `p`-adic method the auxiliary function of the main inductive argument is

`φ(z, τ) = ∑_λ p(λ) Λ(z, τ) ∏ j, (β j ^ N ζ ^ r j) ^ (λ j z)`,

where `β j` are the algebraic numbers of the linear form (Yu's `α j`), `N = p ^ κ`, and `ζ` is a
root of unity chosen so that each `β j ^ N ζ ^ r j` lies in the exponential disc, and

`Λ(z, τ) = Δ(q⁻ᴶ z + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀) ∏ j, Δ(b_n λ j - b j λ_n; τ j)`

is a product of Baker's binomial polynomials and their divided derivatives. Yu's Lemma 2.2
compares `φ` with the function `f` in which the logarithm of the distinguished number `β_n` is
eliminated through `γ j = λ j - (b j / b_n) λ_n`: if `Θ = ∏ j, β j ^ b j - 1`, then

`v_p(φ(y, τ) - f(y, τ)) ≥ v_p(Θ) - T log (L₋₁ + 1) / log p - v_p(b_n)`

for every `p`-adic integer `y`. This file proves this estimate in norm form,
`‖φ(y, τ) - f(y, τ)‖ ≤ (L₋₁ + 1) ^ τ₀ ‖Θ‖ / ‖b_n‖`
(`Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`).
It combines three inputs:

* the exponential comparison `Finset.norm_sum_mul_exp_sub_sum_mul_exp_eliminate_log_le`, which
  bounds the change by `‖∏ j, (β j ^ N ζ ^ r j) ^ b j - 1‖ / ‖b_n‖`;
* `Finset.norm_prod_pow_mul_pow_zpow_sub_one_le`: this product differs from `1` by at most
  `‖Θ‖`, because the root of unity `ζ ^ (∑ j, r j b j)` in it is `1` when `Θ` is small;
* the `p`-adic size bound `PadicInt.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le` for
  `Λ(y, τ)`, whose first factor is evaluated at the `p`-adic integer `q⁻ᴶ y + λ₋₁`.

The polynomial factors are stated at arbitrary `p`-adic integer points, and the coefficients
`p(λ)` may be any elements bounded by `C`; in Yu's application `C = 1`.

## Main results

* `Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`:
  Yu's Lemma 2.2.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113,
  (2.21)–(2.24), (2.50), (2.71)–(2.73) and Lemma 2.2.
-/

public section

open Finset NormedSpace Polynomial

namespace TauCeti

namespace Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {ι : Type*} [Fintype ι]

/-- **Yu's Lemma 2.2.** Let `ζ` be a root of unity such that each `α j = β j ^ N ζ ^ r j` lies
in the exponential disc, let `‖b (some j)‖ ≤ ‖b none‖ ≠ 0` and `Θ = ∏ j, β j ^ b j - 1`, and
let `‖y‖ ≤ 1`. Consider the sum over `λ ∈ s` of `p(λ) Λ(λ) ∏ j, α j ^ (λ j y)`, where
`‖p(λ)‖ ≤ C` and

`Λ(λ) = Δ(x λ; M, e λ, τ₀) ∏ j, Δ(z λ j; τ j)`

at `p`-adic integer points `x λ` and `z λ j`. Replacing the exponents `λ j` by
`γ j = λ j - (b j / b none) λ none` for `j ≠ none` changes it by at most
`C M ^ τ₀ ‖Θ‖ / ‖b none‖`.

In Yu's notation (with `C = 1`), `none` is the index `n`, `N = p ^ κ`, `M = L₋₁ + 1`,
`e λ = λ₀ + 1`, `x λ = q⁻ᴶ y + λ₋₁` and `z λ j = b_n λ j - b j λ_n`. Then this is
`v_p(φ_{J,t}(y, τ) - f_{J,t}(y, τ)) ≥ v_p(Θ) - T log (L₋₁ + 1) / log p - v_p(b_n)`, since
`τ₀ ≤ T`. -/
theorem _root_.Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le
    {κ : Type*} (s : Finset κ)
    {β : Option ι → K} {ζ : K} (hζ : IsOfFinOrder ζ) {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖β j ^ N * ζ ^ r j - 1‖ < amiceRadius p 0) (b : Option ι → ℤ)
    (hb : (b none : K) ≠ 0) (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {c : κ → K} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ C) (M τ₀ : ℕ) (τ : ι → ℕ) (e : κ → ℕ) (x : κ → ℤ_[p])
    (z : κ → ι → ℤ_[p]) (l : κ → Option ι → ℤ) {y : K} (hy : ‖y‖ ≤ 1) :
    ‖(∑ i ∈ s, c i * algebraMap ℚ_[p] K
          (aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
            ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp (y * ∑ j, (l i j : K) * log (β j ^ N * ζ ^ r j))) -
        ∑ i ∈ s, c i * algebraMap ℚ_[p] K
          (aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
            ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp (y * ∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
            (l i none : K)) * log (β (some j) ^ N * ζ ^ r (some j)))‖ ≤
      C * M ^ τ₀ * ‖∏ j, β j ^ b j - 1‖ / ‖(b none : K)‖ := by
  have hΛ (i : κ) : ‖aeval (x i : ℚ_[p])
      (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
        ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))‖ ≤ (M : ℝ) ^ τ₀ := by
    rw [norm_mul, norm_prod, ← mul_one ((M : ℝ) ^ τ₀)]
    refine mul_le_mul ((x i).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le M (e i) τ₀)
      (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_) (by positivity) (by positivity)
    simpa using (z i j).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (τ j) 1 0
  have h := s.norm_sum_mul_exp_sub_sum_mul_exp_eliminate_log_le hα b hb hb_le l
    (c := fun i ↦ c i * algebraMap ℚ_[p] K
      (aeval (x i : ℚ_[p]) (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
        ∏ j, aeval (z i j : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))))
    (C := C * M ^ τ₀) (by positivity) (fun i hi ↦ by
      rw [norm_mul, norm_algebraMap']
      exact mul_le_mul (hc i hi) (hΛ i) (norm_nonneg _) hC) hy
  refine h.trans ?_
  gcongr
  exact univ.norm_prod_pow_mul_pow_zpow_sub_one_le hζ N r b (fun j _ ↦ hα j)

end Yu

end TauCeti
