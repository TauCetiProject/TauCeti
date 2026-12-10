/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The local Heun function as a hypergeometric function: the cases `a = 1` and `ε = 0`

For the accessory parameter `q = aαβ`, Heun's equation loses its singular point `a` in two cases:
when `a = 1` (the points `1` and `a` coincide) and when `ε = α + β + 1 - γ - δ = 0` (the point `a`
is ordinary). In both cases the three-term recurrence of the Maclaurin coefficients of the local
Heun function `Hl(a, aαβ; α, β, γ, δ; z)` is solved by the coefficients
`(α)ⱼ (β)ⱼ / ((γ)ⱼ j!)` of Gauss's hypergeometric series, so that `Hl` is `₂F₁(α, β; γ; z)`
(DLMF 31.7.1).

## Main results

* `TauCeti.heunLocalCoeff_eq_ordinaryHypergeometricCoefficient`: for `a ≠ 0`,
  `γ ≠ -n` for `n < j` and `a = 1 ∨ ε = 0`, the coefficient at index `j` of
  `Hl(a, aαβ; α, β, γ, δ; ·)` is the hypergeometric coefficient.
* `TauCeti.heunLocal_eq_ordinaryHypergeometric`: for `a ≠ 0`, `γ ∉ {0, -1, -2, …}` and
  `a = 1 ∨ ε = 0`,
  `Hl(a, aαβ; α, β, γ, δ; z) = ₂F₁(α, β; γ; z)` for every `z`, as an identity of the two series
  (outside the discs of convergence both sides are the same `tsum`).
* `TauCeti.heunLocal_one_eq_ordinaryHypergeometric`: the case `a = 1`,
  `Hl(1, αβ; α, β, γ, δ; z) = ₂F₁(α, β; γ; z)` for every `δ`.
* `TauCeti.heunLocal_eps_zero_eq_ordinaryHypergeometric`: the case `ε = 0`,
  `Hl(a, aαβ; α, β, γ, α + β + 1 - γ; z) = ₂F₁(α, β; γ; z)` for `a ≠ 0`.

## References

* *NIST Digital Library of Mathematical Functions*, 31.7.1.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  (1.3.2) and (1.3.6)–(1.3.7).
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Comment 8.1, p. 143.

The proof by the coefficient recurrence is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/Hypergeometric.lean`
(`heunLocalCoeff_eq_ordinaryHypergeometricCoefficient`, `heunLocal_one_eq_hypergeometric`,
`heunLocal_eps_zero_eq_hypergeometric`).
-/

public section

namespace TauCeti

variable {a α β γ δ : ℂ}

/-- For `a ≠ 0`, `γ ≠ -n` for `n < j` and `a = 1` or `ε = 0`, the Maclaurin coefficient at
index `j` of the local Heun function with accessory parameter `q = aαβ` is the coefficient
`(α)ⱼ (β)ⱼ / ((γ)ⱼ j!)` of Gauss's hypergeometric series. -/
theorem heunLocalCoeff_eq_ordinaryHypergeometricCoefficient (ha : a ≠ 0) (j : ℕ)
    (hγ : ∀ n < j, γ ≠ -(n : ℂ)) (h : a = 1 ∨ heunEps α β γ δ = 0) :
    heunLocalCoeff a (a * α * β) α β γ δ j = ordinaryHypergeometricCoefficient α β γ j := by
  revert hγ
  induction j using Nat.twoStepInduction with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | one =>
    intro _
    rw [heunLocalCoeff_one, ← zero_add 1, ordinaryHypergeometricCoefficient_add_one]
    simp only [ordinaryHypergeometricCoefficient, Nat.cast_zero, add_zero, zero_add, one_mul,
      ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
      inv_one, mul_one]
    rw [mul_assoc, mul_div_mul_left _ _ ha]
  | more j ih₀ ih₁ =>
    intro hγ
    have hγ' (n : ℕ) (hn : n < j + 2) : γ + n ≠ 0 :=
      fun h0 ↦ hγ n hn (by linear_combination h0)
    have hR := heunR_ne_zero (a := a) ha (hγ (j + 1) (by omega))
    have e₀ := ordinaryHypergeometricCoefficient_add_one_mul α β (Nat.cast_add_one_ne_zero j)
      (hγ' j (by omega))
    have e₁ := ordinaryHypergeometricCoefficient_add_one_mul α β
      (Nat.cast_add_one_ne_zero (j + 1)) (hγ' (j + 1) (by omega))
    -- The recurrence of `Hl` collapses to that of `₂F₁` exactly when `(a - 1) ε = 0`.
    have hε : (a - 1) * (α + β + 1 - γ - δ) = 0 := by
      rcases h with rfl | h
      · rw [sub_self, zero_mul]
      · rw [← heunEps, h, mul_zero]
    have hQ : heunQ a α β γ δ (j + 1) + a * α * β - ((j : ℂ) + 1) * (γ + j) =
        a * (α + (j + 1)) * (β + (j + 1)) := by
      rw [heunQ_def, heunEps]
      push_cast
      linear_combination -((j : ℂ) + 1) * hε
    rw [← mul_right_inj' hR, heunR_mul_heunLocalCoeff_add_two hR,
      ih₀ (fun n hn ↦ hγ n (by omega)), ih₁ (fun n hn ↦ hγ n (by omega)),
      heunP_add_one, heunR_def]
    push_cast at e₁ ⊢
    -- `ring` would unfold the coefficients into Pochhammer symbols and factorials.
    generalize ordinaryHypergeometricCoefficient α β γ (j + 1 + 1) = F₂ at e₁ ⊢
    generalize ordinaryHypergeometricCoefficient α β γ (j + 1) = F₁ at e₀ e₁ ⊢
    generalize ordinaryHypergeometricCoefficient α β γ j = F₀ at e₀ ⊢
    linear_combination e₀ + F₁ * hQ - a * e₁

/-- **The local Heun function without the singular point `a`** (DLMF 31.7.1). For `a ≠ 0`,
`γ ∉ {0, -1, -2, …}` and `a = 1` or `ε = 0`,
`Hl(a, aαβ; α, β, γ, δ; z) = ₂F₁(α, β; γ; z)` for every `z`: the two power series are equal. -/
theorem heunLocal_eq_ordinaryHypergeometric (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n)
    (h : a = 1 ∨ heunEps α β γ δ = 0) (z : ℂ) :
    heunLocal a (a * α * β) α β γ δ z = ₂F₁ α β γ z := by
  rw [heunLocal_def, ordinaryHypergeometric_eq_tsum]
  exact tsum_congr fun j ↦ by
    rw [heunLocalCoeff_eq_ordinaryHypergeometricCoefficient ha j (fun n _ ↦ hγ n) h, smul_eq_mul]

/-- **The case `a = 1`** (DLMF 31.7.1, first equality). For `γ ∉ {0, -1, -2, …}` and every `δ`,
`Hl(1, αβ; α, β, γ, δ; z) = ₂F₁(α, β; γ; z)` for every `z`: the two power series are equal. -/
theorem heunLocal_one_eq_ordinaryHypergeometric (hγ : ∀ n : ℕ, γ ≠ -n) (z : ℂ) :
    heunLocal 1 (α * β) α β γ δ z = ₂F₁ α β γ z := by
  have h := heunLocal_eq_ordinaryHypergeometric (α := α) (β := β) (δ := δ) one_ne_zero hγ
    (.inl rfl) z
  rwa [one_mul] at h

/-- **The case `ε = 0`** (DLMF 31.7.1, third equality). For `a ≠ 0` and `γ ∉ {0, -1, -2, …}`,
`Hl(a, aαβ; α, β, γ, α + β + 1 - γ; z) = ₂F₁(α, β; γ; z)` for every `z`: the two power series are
equal. -/
theorem heunLocal_eps_zero_eq_ordinaryHypergeometric (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n)
    (z : ℂ) :
    heunLocal a (a * α * β) α β γ (α + β + 1 - γ) z = ₂F₁ α β γ z :=
  heunLocal_eq_ordinaryHypergeometric ha hγ (.inr (by rw [heunEps]; ring)) z

end TauCeti
