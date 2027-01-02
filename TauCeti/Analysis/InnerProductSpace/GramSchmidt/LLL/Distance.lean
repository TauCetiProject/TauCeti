/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LatticeDistance

/-!
# Lower bounds for the distance to a lattice from an LLL-type basis

Let `c₀, …, cₙ` be vectors of a real inner product space `E`, with Gram–Schmidt vectors
`c*ᵢ = gramSchmidt ℝ c i`, let `Γ` be the `ℤ`-span of the `cᵢ`, and let `y = ∑ᵢ sᵢ cᵢ` with real
coefficients `sᵢ`. Suppose that `‖c₀‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i ≥ i₀`; for an LLL-reduced family
this holds at every `i` by
`InnerProductSpace.IsLLLReduced.norm_sq_le_two_pow_mul_norm_gramSchmidt_sq`. Then
`‖c₀‖ / √2ⁿ ≤ ‖c*ᵢ‖` for all `i ≥ i₀`, and the bounds of
`TauCeti.Analysis.InnerProductSpace.GramSchmidt.LatticeDistance` with `ℓ = ‖c₀‖ / √2ⁿ` show that
`y` is far from `Γ` as soon as `distInt s_{i₀}` is large and the later coefficients are integers,
or nearly so. These are the target-vector counterparts of the LLL approximation factor
`InnerProductSpace.IsLLLReduced.norm_sq_le_two_pow_mul_norm_sq`.

## Main results

* `TauCeti.norm_sq_mul_distInt_sq_le_two_pow_mul_norm_sub_sum_smul_sq`: if `sᵢ ∈ ℤ` for all
  `i > i₀`, then `‖c₀‖² · (distInt s_{i₀})² ≤ 2ⁿ ‖v - y‖²` for every `v ∈ Γ`.
* `TauCeti.norm_div_sqrt_two_pow_mul_sub_mul_le_norm_sub_sum_smul`: if `distInt sᵢ ≤ δ₁` and
  `‖cᵢ‖ ≤ M` for all `i > i₀`, and `δ₂ ≤ distInt s_{i₀}`, then
  `‖c₀‖ / √2ⁿ · δ₂ - (n - i₀) δ₁ M ≤ ‖v - y‖` for every `v ∈ Γ`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine Equations*, CWI Tract 65, Centrum voor Wiskunde
  en Informatica, Amsterdam, 1989, Lemmas 3.5 and 3.6.
* A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, Proposition 1.11.
-/

public section

open Finset InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inequality behind the LLL-type bounds: `x² ≤ 2ⁿ y²` with `0 ≤ y` gives
`x / √2ⁿ ≤ y`. -/
private theorem div_sqrt_two_pow_le_of_sq_le {n : ℕ} {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ 2 ^ n * y ^ 2) : x / √2 ^ n ≤ y := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, pow_right_comm, Real.sq_sqrt zero_le_two, mul_comm]

/-- Let `c₀, …, cₙ` satisfy `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i ≥ i₀`, which holds for an LLL-reduced
family by `InnerProductSpace.IsLLLReduced.norm_sq_le_two_pow_mul_norm_gramSchmidt_sq`, and let
`y = ∑ i, s i • c i` where `s i` is an integer for every `i > i₀`. Then every point `v` of the
`ℤ`-span of the `c i` satisfies `2⁻ⁿ (distInt (s i₀))² ‖c 0‖² ≤ ‖v - y‖²`, where `distInt` is the
distance to the nearest integer. -/
theorem norm_sq_mul_distInt_sq_le_two_pow_mul_norm_sub_sum_smul_sq {n : ℕ}
    {c : Fin (n + 1) → E} {i₀ : Fin (n + 1)}
    (hc : ∀ i, i₀ ≤ i → ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2) {s : Fin (n + 1) → ℝ}
    (hs : ∀ i, i₀ < i → ∃ z : ℤ, s i = z) {v : E} (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ‖c 0‖ ^ 2 * distInt (s i₀) ^ 2 ≤ 2 ^ n * ‖v - ∑ i, s i • c i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (distInt_nonneg _))
    (mul_distInt_le_norm_sub_sum_smul
      (fun i hi ↦ div_sqrt_two_pow_le_of_sq_le (norm_nonneg _) (hc i hi)) hs hv) 2
  rw [mul_pow, div_pow, pow_right_comm, Real.sq_sqrt zero_le_two,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- Let `c₀, …, cₙ` satisfy `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for all `i ≥ i₀`, which holds for an LLL-reduced
family by `InnerProductSpace.IsLLLReduced.norm_sq_le_two_pow_mul_norm_gramSchmidt_sq`, and let
`y = ∑ i, s i • c i`. Suppose that `distInt (s i) ≤ δ₁` and `‖c i‖ ≤ M` for every `i > i₀`, and
that `δ₂ ≤ distInt (s i₀)`, where `distInt` is the distance to the nearest integer. Then every
point `v` of the `ℤ`-span of the `c i` satisfies
`‖c 0‖ / √2ⁿ · δ₂ - (n - i₀) δ₁ M ≤ ‖v - y‖`. -/
theorem norm_div_sqrt_two_pow_mul_sub_mul_le_norm_sub_sum_smul {n : ℕ} {c : Fin (n + 1) → E}
    {i₀ : Fin (n + 1)} (hc : ∀ i, i₀ ≤ i → ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2)
    {s : Fin (n + 1) → ℝ} {δ₁ δ₂ M : ℝ} (hδ₁ : ∀ i, i₀ < i → distInt (s i) ≤ δ₁)
    (hδ₂ : δ₂ ≤ distInt (s i₀)) (hM : ∀ i, i₀ < i → ‖c i‖ ≤ M) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range c)) :
    ‖c 0‖ / √2 ^ n * δ₂ - ((n - i₀ : ℕ) : ℝ) * δ₁ * M ≤ ‖v - ∑ i, s i • c i‖ := by
  simpa [filter_lt_eq_Ioi, Fin.card_Ioi] using mul_sub_card_mul_le_norm_sub_sum_smul
    (by positivity) (fun i hi ↦ div_sqrt_two_pow_le_of_sq_le (norm_nonneg _) (hc i hi)) hδ₁ hδ₂
    hM hv

end TauCeti
