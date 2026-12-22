/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Reductions of the local Heun function to the Gauss hypergeometric function

For the accessory parameter `q = aαβ`, Heun's equation loses its singular point `a` in two cases:
when `a = 1` (the points `1` and `a` coincide) and when `ε = α + β + 1 - γ - δ = 0` (the point `a`
is ordinary). In both cases the three-term recurrence of the Maclaurin coefficients of the local
Heun function `Hl(a, aαβ; α, β, γ, δ; z)` is solved by the coefficients
`(α)ⱼ (β)ⱼ / ((γ)ⱼ j!)` of Gauss's hypergeometric series, so that `Hl` is `₂F₁(α, β; γ; z)`
(DLMF 31.7.1).

Let `ψ` be an entire map satisfying two polynomial identities in `u`, `ψ(u)`, `ψ'(u)`, `ψ''(u)`
and the parameters (Maier's conditions for pulling back Gauss's equation with parameters
`A, B; γ` to Heun's equation with parameters `a, q; α, β, γ, δ`), and let `γ ∉ {0, -1, -2, …}`.
Then `u ↦ ₂F₁(A, B; γ; ψ(u))` solves Heun's equation on every set that avoids `0`, `1`, `a`, the
zeros of `ψ` and the points with `‖ψ(u)‖ ≥ 1`. Separately, if moreover `a ≠ 0` and `ψ(0) = 0`,
this solution is analytic at `0` and equals `1` there, so by uniqueness of the local solution it
agrees with the local Heun function `Hl` on every disc about `0` on which `ψ` takes values in the
unit disc and vanishes only at `0`. By the identity theorem it then agrees with `Hl` on the
connected component of `0` in the set where `‖u‖ < min 1 ‖a‖` and `‖ψ(u)‖ < 1`,
where the series of `Hl` and the Gauss series are guaranteed to converge. This gives the reductions
DLMF 31.7.2–31.7.4 of `Hl` to `₂F₁`.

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

* `TauCeti.isHeunSolutionOn_ordinaryHypergeometric_comp`: if `ψ` is entire,
  `γ ∉ {0, -1, -2, …}`, and two polynomial identities relating `ψ`, `ψ'`, `ψ''` to the parameters
  hold, then `u ↦ ₂F₁(A, B; γ; ψ(u))` solves Heun's equation on every set avoiding `0`, `1`, `a`,
  the zeros of `ψ` and the points with `‖ψ(u)‖ ≥ 1`.
* `TauCeti.heunLocal_eq_ordinaryHypergeometric_comp`: if moreover `a ≠ 0`, `ψ(0) = 0`, `ψ` maps
  the punctured disc `0 < ‖u‖ < r` into the punctured unit disc, and `γ ∉ {0, -1, -2, …}`, then
  `Hl(a, q; α, β, γ, δ; z) = ₂F₁(A, B; γ; ψ(z))` for `‖z‖ < r`.
* `TauCeti.heunLocal_two_eq_ordinaryHypergeometric` (the quadratic reduction, DLMF 31.7.2): for
  `γ ∉ {0, -1, -2, …}` and `‖z‖ < √2 - 1`,
  `Hl(2, αβ; α, β, γ, α + β - 2γ + 1; z) = ₂F₁(α/2, β/2; γ; 1 - (1 - z)²)`.
* `TauCeti.heunLocal_four_eq_ordinaryHypergeometric` (the cubic reduction, DLMF 31.7.3): for
  `‖z‖ < 1/3`, `Hl(4, αβ; α, β, 1/2, 2(α + β)/3; z) = ₂F₁(α/3, β/3; 1/2; 1 - (1 - z)²(1 - z/4))`.
* `TauCeti.heunLocal_eq_ordinaryHypergeometric_of_sq_sub_add_eq_zero` (the cubic reduction at a
  primitive sixth root of unity `ω`, `ω² - ω + 1 = 0`): for `(α + β + 1)/3 ∉ {0, -1, -2, …}` and
  `‖z‖ < 1/7`, `Hl(ω, αβ(1 + ω)/3; α, β, (α + β + 1)/3, (α + β + 1)/3; z)` is
  `₂F₁(α/3, β/3; (α + β + 1)/3; 1 - (1 - (2 - ω)z)³)`; it holds for both roots `ω = 1/2 ± i√3/2`,
  and `TauCeti.heunLocal_sixthRoot_eq_ordinaryHypergeometric` is DLMF 31.7.4, the root
  `ω = 1/2 + i√3/2`.
* `TauCeti.heunLocal_eqOn_ordinaryHypergeometric_comp`: a local identity
  `Hl = ₂F₁(A, B; γ; ψ)` near `0` extends to the connected component of `0` in the set where
  `‖u‖ < min 1 ‖a‖` and `‖ψ(u)‖ < 1`. Its instances
  `TauCeti.heunLocal_two_eqOn_ordinaryHypergeometric`,
  `TauCeti.heunLocal_four_eqOn_ordinaryHypergeometric` and
  `TauCeti.heunLocal_eqOn_ordinaryHypergeometric_of_sq_sub_add_eq_zero` extend the three
  reductions to the connected component of `0` in `{u | ‖u‖ < 1, ‖ψ(u)‖ < 1}`.

## References

* *NIST Digital Library of Mathematical Functions*, 31.7.1.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  (1.3.2) and (1.3.6)–(1.3.7).
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Comment 8.1, p. 143.

* R. S. Maier, *On reducing the Heun equation to the hypergeometric equation*, J. Differential
  Equations 213 (2005), Theorems 3.7–3.8.
* *NIST Digital Library of Mathematical Functions*, equations 31.7.2–31.7.4,
  <https://dlmf.nist.gov/31.7>.

The proof by the coefficient recurrence is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/Hypergeometric.lean`
(`heunLocalCoeff_eq_ordinaryHypergeometricCoefficient`, `heunLocal_one_eq_hypergeometric`,
`heunLocal_eps_zero_eq_hypergeometric`).

The three reductions follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Heun/Hypergeometric.lean` (`heunLocal_two_eq_hypergeometric`,
`heunLocal_four_eq_hypergeometric`, `heunLocal_cubic_eq_hypergeometric`): both sides solve Heun's
equation, by pulling back Gauss's equation along the polynomial map, and are `1` at `0`. Here the
pullback is done once for all three, the identities are proved on discs, and then extended by
the identity theorem.
-/

public section

open Metric Filter
open scoped Topology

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

section Reductions

variable {a q α β γ δ A B : ℂ} {ψ : ℂ → ℂ}

/-- **Pulling back Gauss's equation to Heun's equation.** Let `ψ` be entire, `γ ∉ {0, -1, -2, …}`,
and let `U` avoid `0`, `1`, `a`, the zeros of `ψ`, and the points where `‖ψ(u)‖ ≥ 1`. If on `U`

* `ψ (1 - ψ) (ψ'' u(u - 1)(u - a) + (γ(u - 1)(u - a) + δ u(u - a) + ε u(u - 1)) ψ')` equals
  `(γ - (A + B + 1) ψ) ψ'² u(u - 1)(u - a)` and
* `ψ (1 - ψ) (αβu - q) + AB ψ'² u(u - 1)(u - a) = 0`,

with `ε = α + β + 1 - γ - δ`, then `u ↦ ₂F₁(A, B; γ; ψ(u))` solves Heun's equation with parameters
`a, q; α, β, γ, δ` on `U`. -/
theorem isHeunSolutionOn_ordinaryHypergeometric_comp (hγ : ∀ n : ℕ, γ ≠ -n) {U : Set ℂ}
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ a) (hψ : Differentiable ℂ ψ)
    (hψU : ∀ u ∈ U, ‖ψ u‖ < 1) (hψne : ∀ u ∈ U, ψ u ≠ 0)
    (h₁ : ∀ u ∈ U, ψ u * (1 - ψ u) * (deriv (deriv ψ) u * (u * (u - 1) * (u - a)) +
        (γ * ((u - 1) * (u - a)) + δ * (u * (u - a)) + heunEps α β γ δ * (u * (u - 1))) *
          deriv ψ u) = (γ - (A + B + 1) * ψ u) * deriv ψ u ^ 2 * (u * (u - 1) * (u - a)))
    (h₀ : ∀ u ∈ U, ψ u * (1 - ψ u) * (α * β * u - q) +
        A * B * deriv ψ u ^ 2 * (u * (u - 1) * (u - a)) = 0) :
    IsHeunSolutionOn a q α β γ δ (fun u ↦ ₂F₁ A B γ (ψ u)) U := by
  set F : ℂ → ℂ := ₂F₁ A B γ
  set V : Set ℂ := {v | ‖ψ v‖ < 1}
  have hV : IsOpen V := isOpen_lt (continuous_norm.comp hψ.continuous) continuous_const
  have hF : ∀ v ∈ V, AnalyticAt ℂ F (ψ v) := fun v hv ↦
    analyticOnNhd_ordinaryHypergeometric ℂ A B γ _ (mem_ball_zero_iff.2 hv)
  have hG : ∀ v ∈ V, HasDerivAt (fun u ↦ F (ψ u)) (deriv F (ψ v) * deriv ψ v) v := fun v hv ↦
    (hF v hv).differentiableAt.hasDerivAt.comp v (hψ v).hasDerivAt
  refine ⟨fun u hu ↦ (hG u (hψU u hu)).differentiableAt.differentiableWithinAt,
    fun u hu ↦ ?_⟩
  obtain ⟨hu0, hu1, hua⟩ := hU u hu
  have hd : deriv (fun u ↦ F (ψ u)) =ᶠ[𝓝 u] fun v ↦ deriv F (ψ v) * deriv ψ v :=
    eventually_of_mem (hV.mem_nhds (hψU u hu)) fun v hv ↦ (hG v hv).deriv
  have hdd : deriv (deriv fun u ↦ F (ψ u)) u =
      deriv (deriv F) (ψ u) * deriv ψ u * deriv ψ u + deriv F (ψ u) * deriv (deriv ψ) u := by
    rw [hd.deriv_eq]
    exact (((hF u (hψU u hu)).deriv.differentiableAt.hasDerivAt.comp u (hψ u).hasDerivAt).mul
      (hψ.analyticAt u).deriv.differentiableAt.hasDerivAt).deriv
  rw [hdd, (hG u (hψU u hu)).deriv]
  have hgauss := ordinaryHypergeometric_gaussEquation_of_norm_lt_one A B γ
    (fun k hk ↦ hγ k (by rw [hk, neg_neg])) (hψU u hu)
  set X := deriv (deriv F) (ψ u)
  set Y := deriv F (ψ u)
  set Z := F (ψ u)
  have hpoly : ψ u * (1 - ψ u) * (u * (u - 1) * (u - a) *
      (X * deriv ψ u * deriv ψ u + Y * deriv (deriv ψ) u) +
      (γ * ((u - 1) * (u - a)) + δ * (u * (u - a)) + heunEps α β γ δ * (u * (u - 1))) *
        (Y * deriv ψ u) + (α * β * u - q) * Z) = 0 := by
    linear_combination (u * (u - 1) * (u - a) * deriv ψ u ^ 2) * hgauss + Y * h₁ u hu +
      Z * h₀ u hu
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.2 hu1
  have hua' : u - a ≠ 0 := sub_ne_zero.2 hua
  have hψ1 : 1 - ψ u ≠ 0 := fun h ↦ by
    have := hψU u hu
    rw [← sub_eq_zero.1 h, norm_one] at this
    exact lt_irrefl _ this
  have hden : u * (u - 1) * (u - a) * (ψ u * (1 - ψ u)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hu1') hua') (mul_ne_zero (hψne u hu) hψ1)
  refine (mul_eq_zero.1 ?_).resolve_right hden
  rw [← hpoly]
  field_simp
  ring

/-- **Reduction of `Hl` along an entire map.** In the setting of
`TauCeti.isHeunSolutionOn_ordinaryHypergeometric_comp`, with the two identities holding on all of
`ℂ`, let moreover `a ≠ 0`, `ψ(0) = 0`, and let `ψ` map the punctured disc `0 < ‖u‖ < r` into the
punctured unit disc. Then `Hl(a, q; α, β, γ, δ; z) = ₂F₁(A, B; γ; ψ(z))` for `‖z‖ < r`,
without requiring `r ≤ min 1 ‖a‖`. -/
theorem heunLocal_eq_ordinaryHypergeometric_comp {r : ℝ} (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n)
    (hψ : Differentiable ℂ ψ) (hψ0 : ψ 0 = 0)
    (hψr : ∀ u ∈ ball (0 : ℂ) r, ‖ψ u‖ < 1) (hψne : ∀ u ∈ ball (0 : ℂ) r, u ≠ 0 → ψ u ≠ 0)
    (h₁ : ∀ u, ψ u * (1 - ψ u) * (deriv (deriv ψ) u * (u * (u - 1) * (u - a)) +
        (γ * ((u - 1) * (u - a)) + δ * (u * (u - a)) + heunEps α β γ δ * (u * (u - 1))) *
          deriv ψ u) = (γ - (A + B + 1) * ψ u) * deriv ψ u ^ 2 * (u * (u - 1) * (u - a)))
    (h₀ : ∀ u, ψ u * (1 - ψ u) * (α * β * u - q) +
        A * B * deriv ψ u ^ 2 * (u * (u - 1) * (u - a)) = 0)
    {z : ℂ} (hz : ‖z‖ < r) :
    heunLocal a q α β γ δ z = ₂F₁ A B γ (ψ z) := by
  set G : ℂ → ℂ := fun u ↦ ₂F₁ A B γ (ψ u)
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  set ρ := min r (min 1 ‖a‖)
  have hρ : 0 < ρ := lt_min hr (lt_min one_pos (norm_pos_iff.2 ha))
  have hρa : ball (0 : ℂ) ρ ⊆ ball 0 (min 1 ‖a‖) := ball_subset_ball (min_le_right _ _)
  have hρr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsol : IsHeunSolutionOn a q α β γ δ G (ball 0 ρ \ {0}) := by
    refine isHeunSolutionOn_ordinaryHypergeometric_comp hγ (fun u hu ↦ ?_) hψ
      (fun u hu ↦ hψr u (hρr hu.1)) (fun u hu ↦ hψne u (hρr hu.1) hu.2) (fun u _ ↦ h₁ u)
      (fun u _ ↦ h₀ u)
    exact ⟨hu.2, ne_of_mem_of_not_mem (hρa hu.1) (by simp),
      ne_of_mem_of_not_mem (hρa hu.1) (by simp)⟩
  have hGan : AnalyticOnNhd ℂ G (ball 0 r) := fun u hu ↦
    (analyticOnNhd_ordinaryHypergeometric ℂ A B γ _ (mem_ball_zero_iff.2 (hψr u hu))).comp
      (hψ.analyticAt u)
  have hev : G =ᶠ[𝓝 0] heunLocal a q α β γ δ := heunLocal_unique ha hγ hρ hsol
    (hGan 0 (mem_ball_self hr)) (by simp only [G, hψ0, ordinaryHypergeometric_zero])
  -- The Cauchy power series of `G` on a closed disc through `z` is the Maclaurin series of `Hl`.
  set R : NNReal := ⟨(‖z‖ + r) / 2, by positivity⟩
  -- Record the real radius explicitly to avoid unfolding the `NNReal` coercion in estimates.
  have hR : (R : ℝ) = (‖z‖ + r) / 2 := rfl
  have hzR : ‖z‖ < R := by rw [hR]; linarith
  have hGp := DifferentiableOn.hasFPowerSeriesOnBall (c := 0) (R := R) (f := G)
    (fun u hu ↦ (hGan u (closedBall_subset_ball (by rw [hR]; linarith)
      hu)).differentiableWithinAt) ((norm_nonneg z).trans_lt hzR)
  rw [hGp.hasFPowerSeriesAt.eq_formalMultilinearSeries
    ((hasFPowerSeriesOnBall_heunLocal ha).hasFPowerSeriesAt.congr hev.symm)] at hGp
  rw [heunLocal_def]
  exact (hGp.hasSum_ofScalars (ENNReal.coe_lt_coe.2 hzR)).tsum_eq

/-- **The quadratic reduction** (DLMF 31.7.2). For `γ ∉ {0, -1, -2, …}` and `‖z‖ < √2 - 1`,
`Hl(2, αβ; α, β, γ, α + β - 2γ + 1; z) = ₂F₁(α/2, β/2; γ; 1 - (1 - z)²)`. -/
theorem heunLocal_two_eq_ordinaryHypergeometric {α β γ z : ℂ} (hγ : ∀ n : ℕ, γ ≠ -n)
    (hz : ‖z‖ < Real.sqrt 2 - 1) :
    heunLocal 2 (α * β) α β γ (α + β - 2 * γ + 1) z =
      ordinaryHypergeometric (α / 2) (β / 2) γ (1 - (1 - z) ^ 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs1 : Real.sqrt 2 - 1 < 1 := by nlinarith [Real.sqrt_nonneg 2]
  have hball (u : ℂ) (hu : u ∈ ball (0 : ℂ) (Real.sqrt 2 - 1)) :
      ‖u‖ < 1 ∧ ‖u‖ * (2 + ‖u‖) < 1 := by
    rw [mem_ball_zero_iff] at hu
    exact ⟨hu.trans hs1, by nlinarith [norm_nonneg u, Real.sqrt_nonneg 2]⟩
  have hd1 : deriv (fun u : ℂ ↦ 1 - (1 - u) ^ 2) = fun u ↦ 2 * (1 - u) := funext fun u ↦ by
    have h : HasDerivAt (fun u : ℂ ↦ 1 - (1 - u) ^ 2) (2 * (1 - u)) u := by
      simpa using ((hasDerivAt_id' u).const_sub 1).pow 2 |>.const_sub 1
    exact h.deriv
  have hd2 : deriv (fun u : ℂ ↦ 2 * (1 - u)) = fun _ ↦ -2 := funext fun u ↦ by
    have h : HasDerivAt (fun u : ℂ ↦ 2 * (1 - u)) (-2) u := by
      simpa using ((hasDerivAt_id' u).const_sub 1).const_mul 2
    exact h.deriv
  refine heunLocal_eq_ordinaryHypergeometric_comp (ψ := fun u ↦ 1 - (1 - u) ^ 2) two_ne_zero hγ
    (by fun_prop) (by simp) (fun u hu ↦ ?_) (fun u hu hu0 ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_) hz
  · obtain ⟨-, h⟩ := hball u hu
    calc ‖1 - (1 - u) ^ 2‖ = ‖u‖ * ‖2 - u‖ := by
          rw [show (1 : ℂ) - (1 - u) ^ 2 = u * (2 - u) by ring, norm_mul]
      _ ≤ ‖u‖ * (2 + ‖u‖) := by
          gcongr
          exact (norm_sub_le _ _).trans (by simp)
      _ < 1 := h
  · obtain ⟨h, -⟩ := hball u hu
    have h2 : (2 : ℂ) - u ≠ 0 := fun h0 ↦ by
      rw [← sub_eq_zero.1 h0] at h
      norm_num at h
    rw [show (1 : ℂ) - (1 - u) ^ 2 = u * (2 - u) by ring]
    exact mul_ne_zero hu0 h2
  · simp only [hd1, hd2, heunEps]
    ring
  · simp only [hd1]
    ring

/-- **The cubic reduction** (DLMF 31.7.3). For `‖z‖ < 1/3`,
`Hl(4, αβ; α, β, 1/2, 2(α + β)/3; z) = ₂F₁(α/3, β/3; 1/2; 1 - (1 - z)²(1 - z/4))`. -/
theorem heunLocal_four_eq_ordinaryHypergeometric {α β z : ℂ} (hz : ‖z‖ < 1 / 3) :
    heunLocal 4 (α * β) α β (1 / 2) (2 * (α + β) / 3) z =
      ordinaryHypergeometric (α / 3) (β / 3) (1 / 2) (1 - (1 - z) ^ 2 * (1 - z / 4)) := by
  have hγ : ∀ n : ℕ, (1 / 2 : ℂ) ≠ -n := fun n h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hball (u : ℂ) (hu : u ∈ ball (0 : ℂ) (1 / 3)) :
      ‖u‖ < 1 ∧ ‖u‖ * (3 + ‖u‖) ^ 2 / 4 < 1 := by
    rw [mem_ball_zero_iff] at hu
    refine ⟨hu.trans (by norm_num), ?_⟩
    have h1 : (3 + ‖u‖) ^ 2 ≤ (10 / 3) ^ 2 := by gcongr; linarith
    nlinarith [norm_nonneg u]
  have hd1 : deriv (fun u : ℂ ↦ 1 - (1 - u) ^ 2 * (1 - u / 4)) =
      fun u ↦ 3 / 4 * (1 - u) * (3 - u) := funext fun u ↦ by
    have h : HasDerivAt (fun u : ℂ ↦ 1 - (1 - u) ^ 2 * (1 - u / 4))
        (3 / 4 * (1 - u) * (3 - u)) u := by
      convert ((((hasDerivAt_id' u).const_sub 1).pow 2).mul
        (((hasDerivAt_id' u).div_const 4).const_sub 1)).const_sub 1 using 1
      simp only [Pi.pow_apply]
      ring
    exact h.deriv
  have hd2 : deriv (fun u : ℂ ↦ 3 / 4 * (1 - u) * (3 - u)) = fun u ↦ -3 + 3 / 2 * u :=
    funext fun u ↦ by
      have h : HasDerivAt (fun u : ℂ ↦ 3 / 4 * (1 - u) * (3 - u)) (-3 + 3 / 2 * u) u := by
        convert (((hasDerivAt_id' u).const_sub 1).const_mul (3 / 4)).mul
          ((hasDerivAt_id' u).const_sub 3) using 1
        ring
      exact h.deriv
  refine heunLocal_eq_ordinaryHypergeometric_comp (ψ := fun u ↦ 1 - (1 - u) ^ 2 * (1 - u / 4))
    (by norm_num) hγ (by fun_prop) (by simp) (fun u hu ↦ ?_) (fun u hu hu0 ↦ ?_) (fun u ↦ ?_)
    (fun u ↦ ?_) hz
  · obtain ⟨-, h⟩ := hball u hu
    calc ‖1 - (1 - u) ^ 2 * (1 - u / 4)‖ = ‖u‖ * ‖3 - u‖ ^ 2 / 4 := by
          rw [show (1 : ℂ) - (1 - u) ^ 2 * (1 - u / 4) = u * (3 - u) ^ 2 / 4 by ring]
          simp [norm_pow]
      _ ≤ ‖u‖ * (3 + ‖u‖) ^ 2 / 4 := by
          gcongr
          exact (norm_sub_le _ _).trans (by simp)
      _ < 1 := h
  · obtain ⟨h, -⟩ := hball u hu
    have h3 : (3 : ℂ) - u ≠ 0 := fun h0 ↦ by
      rw [← sub_eq_zero.1 h0] at h
      norm_num at h
    rw [show (1 : ℂ) - (1 - u) ^ 2 * (1 - u / 4) = u * (3 - u) ^ 2 / 4 by ring]
    exact div_ne_zero (mul_ne_zero hu0 (pow_ne_zero 2 h3)) (by norm_num)
  · simp only [hd1, hd2, heunEps]
    ring
  · simp only [hd1]
    ring

/-- For `‖w‖ < 1/4`, `‖1 - (1 - w)³‖ < 1`, and `1 - (1 - w)³ ≠ 0` unless `w = 0`. -/
private theorem norm_one_sub_one_sub_pow_three {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    ‖1 - (1 - w) ^ 3‖ < 1 ∧ (w ≠ 0 → 1 - (1 - w) ^ 3 ≠ 0) := by
  have h0 := norm_nonneg w
  have e : (1 : ℂ) - (1 - w) ^ 3 = w * (3 - (3 * w - w ^ 2)) := by ring
  have hb : ‖3 * w - w ^ 2‖ ≤ 3 * ‖w‖ + ‖w‖ ^ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_mul, norm_pow]; norm_num)
  refine ⟨?_, fun hw0 ↦ ?_⟩
  · rw [e, norm_mul]
    have h3 : ‖(3 : ℂ) - (3 * w - w ^ 2)‖ ≤ 3 + (3 * ‖w‖ + ‖w‖ ^ 2) :=
      (norm_sub_le _ _).trans (by norm_num; exact hb)
    calc ‖w‖ * ‖(3 : ℂ) - (3 * w - w ^ 2)‖ ≤ ‖w‖ * (3 + (3 * ‖w‖ + ‖w‖ ^ 2)) := by gcongr
      _ < 1 := by nlinarith
  · rw [e]
    refine mul_ne_zero hw0 fun h ↦ ?_
    have h3 : (3 : ℂ) = 3 * w - w ^ 2 := sub_eq_zero.1 h
    have := congrArg norm h3
    norm_num at this
    nlinarith

/-- **The cubic reduction at a primitive sixth root of unity.** Let `ω² - ω + 1 = 0`, that is
`ω = 1/2 ± i√3/2`. For `(α + β + 1)/3 ∉ {0, -1, -2, …}` and `‖z‖ < 1/7`,
`Hl(ω, αβ(1 + ω)/3; α, β, (α + β + 1)/3, (α + β + 1)/3; z)` equals
`₂F₁(α/3, β/3; (α + β + 1)/3; 1 - (1 - (2 - ω)z)³)`. -/
theorem heunLocal_eq_ordinaryHypergeometric_of_sq_sub_add_eq_zero {ω α β z : ℂ}
    (hω : ω ^ 2 - ω + 1 = 0) (hγ : ∀ n : ℕ, (α + β + 1) / 3 ≠ -n) (hz : ‖z‖ < 1 / 7) :
    heunLocal ω (α * β * (1 + ω) / 3) α β ((α + β + 1) / 3) ((α + β + 1) / 3) z =
      ordinaryHypergeometric (α / 3) (β / 3) ((α + β + 1) / 3)
        (1 - (1 - (2 - ω) * z) ^ 3) := by
  -- `ω⁶ = 1` gives `‖ω‖ = 1`, and `(2 - ω)² = -3 ω²` gives `‖2 - ω‖² = 3`.
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 6)
    (by linear_combination (ω + 1) * (ω ^ 3 - 1) * hω) (by norm_num)
  have hb2 : ‖2 - ω‖ ^ 2 = 3 := by
    rw [← norm_pow, show (2 - ω) ^ 2 = -3 * ω ^ 2 by linear_combination 4 * hω, norm_mul, norm_pow,
      hω1]
    norm_num
  have hb : ‖2 - ω‖ < 7 / 4 := by nlinarith [norm_nonneg (2 - ω)]
  have hball (u : ℂ) (hu : u ∈ ball (0 : ℂ) (1 / 7)) : ‖(2 - ω) * u‖ < 1 / 4 := by
    rw [mem_ball_zero_iff] at hu
    rw [norm_mul]
    nlinarith [norm_nonneg u, norm_nonneg (2 - ω)]
  have hd1 : deriv (fun u : ℂ ↦ 1 - (1 - (2 - ω) * u) ^ 3) =
      fun u ↦ 3 * (2 - ω) * (1 - (2 - ω) * u) ^ 2 := funext fun u ↦ by
    have h : HasDerivAt (fun u : ℂ ↦ 1 - (1 - (2 - ω) * u) ^ 3)
        (3 * (2 - ω) * (1 - (2 - ω) * u) ^ 2) u := by
      convert ((((hasDerivAt_id' u).const_mul (2 - ω)).const_sub 1).pow 3).const_sub 1 using 1
      ring
    exact h.deriv
  have hd2 : deriv (fun u : ℂ ↦ 3 * (2 - ω) * (1 - (2 - ω) * u) ^ 2) =
      fun u ↦ -6 * (2 - ω) ^ 2 * (1 - (2 - ω) * u) := funext fun u ↦ by
    have h : HasDerivAt (fun u : ℂ ↦ 3 * (2 - ω) * (1 - (2 - ω) * u) ^ 2)
        (-6 * (2 - ω) ^ 2 * (1 - (2 - ω) * u)) u := by
      convert ((((hasDerivAt_id' u).const_mul (2 - ω)).const_sub 1).pow 2).const_mul
        (3 * (2 - ω)) using 1
      ring
    exact h.deriv
  have hω0 : ω ≠ 0 := fun h ↦ by
    rw [h] at hω
    norm_num at hω
  refine heunLocal_eq_ordinaryHypergeometric_comp (ψ := fun u ↦ 1 - (1 - (2 - ω) * u) ^ 3) hω0
    hγ (by fun_prop) (by simp) (fun u hu ↦ ?_) (fun u hu hu0 ↦ ?_) (fun u ↦ ?_) (fun u ↦ ?_) hz
  · exact (norm_one_sub_one_sub_pow_three (hball u hu)).1
  · refine (norm_one_sub_one_sub_pow_three (hball u hu)).2 (mul_ne_zero ?_ hu0)
    intro h
    rw [← sub_eq_zero.1 h] at hω
    norm_num at hω
  · simp only [hd1, hd2, heunEps]
    linear_combination u ^ 2 * (ω - 2) ^ 2 * (α + β + 1) * (ω * u - 2 * u + 1) ^ 5 *
      (ω * u ^ 2 - 2 * ω * u - 2 * u ^ 2 + 6 * u - 3) * hω
  · simp only [hd1]
    linear_combination -α * β * u * (ω - 2) * (ω * u - 2 * u + 1) ^ 3 *
      (2 * ω * u ^ 2 - 3 * ω * u - 4 * u ^ 2 + 9 * u - 3) / 3 * hω

/-- **The cubic reduction at a sixth root of unity** (DLMF 31.7.4): `a = 1/2 + i√3/2 = e^{iπ/3}`.
For `(α + β + 1)/3 ∉ {0, -1, -2, …}` and `‖z‖ < 1/7`,
`Hl(1/2 + i√3/2, αβ(1/2 + i√3/6); α, β, (α + β + 1)/3, (α + β + 1)/3; z)` equals
`₂F₁(α/3, β/3; (α + β + 1)/3; 1 - (1 - (3/2 - i√3/2)z)³)`. -/
theorem heunLocal_sixthRoot_eq_ordinaryHypergeometric {α β z : ℂ}
    (hγ : ∀ n : ℕ, (α + β + 1) / 3 ≠ -n) (hz : ‖z‖ < 1 / 7) :
    heunLocal (1 / 2 + Real.sqrt 3 / 2 * Complex.I) (α * β * (1 / 2 + Real.sqrt 3 / 6 * Complex.I))
        α β ((α + β + 1) / 3) ((α + β + 1) / 3) z =
      ordinaryHypergeometric (α / 3) (β / 3) ((α + β + 1) / 3)
        (1 - (1 - (3 / 2 - Real.sqrt 3 / 2 * Complex.I) * z) ^ 3) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  set ω : ℂ := 1 / 2 + Real.sqrt 3 / 2 * Complex.I
  have hω : ω ^ 2 - ω + 1 = 0 := by
    linear_combination Complex.I ^ 2 / 4 * hs + (3 / 4 : ℂ) * Complex.I_sq
  have hq : α * β * (1 / 2 + Real.sqrt 3 / 6 * Complex.I) = α * β * (1 + ω) / 3 := by
    simp only [ω]
    ring
  have hb : (3 / 2 - Real.sqrt 3 / 2 * Complex.I : ℂ) = 2 - ω := by
    simp only [ω]
    ring
  rw [hq, hb]
  exact heunLocal_eq_ordinaryHypergeometric_of_sq_sub_add_eq_zero hω hγ hz

/-! ### Extension to the connected component of `0` -/

/-- **Extension of a local reduction by the identity theorem.** If `ψ` is entire and
`Hl(a, q; α, β, γ, δ; ·)` agrees with `u ↦ ₂F₁(A, B; γ; ψ(u))` near `0`, then they agree on the
connected component of `0` in the set where `‖u‖ < min 1 ‖a‖` and `‖ψ(u)‖ < 1`, where
both the Maclaurin series of `Hl` and the Gauss series are guaranteed to converge. -/
theorem heunLocal_eqOn_ordinaryHypergeometric_comp (hψ : Differentiable ℂ ψ)
    (hloc : heunLocal a q α β γ δ =ᶠ[𝓝 0] fun u ↦ ₂F₁ A B γ (ψ u)) :
    Set.EqOn (heunLocal a q α β γ δ) (fun u ↦ ₂F₁ A B γ (ψ u))
      (connectedComponentIn (ball 0 (min 1 ‖a‖) ∩ {u | ‖ψ u‖ < 1}) 0) := by
  intro z hz
  set S : Set ℂ := ball 0 (min 1 ‖a‖) ∩ {u | ‖ψ u‖ < 1}
  have hS : connectedComponentIn S 0 ⊆ S := connectedComponentIn_subset _ _
  have hG : AnalyticOnNhd ℂ (fun u ↦ ₂F₁ A B γ (ψ u)) (connectedComponentIn S 0) := fun u hu ↦
    (analyticOnNhd_ordinaryHypergeometric ℂ A B γ _
      (mem_ball_zero_iff.2 (hS hu).2)).comp (hψ.analyticAt u)
  exact (analyticOnNhd_heunLocal.mono (hS.trans Set.inter_subset_left)
    ).eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)) hloc hz

/-- **The quadratic reduction on the connected component of `0`.** For `γ ∉ {0, -1, -2, …}`,
`Hl(2, αβ; α, β, γ, α + β - 2γ + 1; z) = ₂F₁(α/2, β/2; γ; 1 - (1 - z)²)` for every `z` in the
connected component of `0` in `{z | ‖z‖ < 1, ‖1 - (1 - z)²‖ < 1}`. -/
theorem heunLocal_two_eqOn_ordinaryHypergeometric {α β γ : ℂ} (hγ : ∀ n : ℕ, γ ≠ -n) :
    Set.EqOn (heunLocal 2 (α * β) α β γ (α + β - 2 * γ + 1))
      (fun z ↦ ordinaryHypergeometric (α / 2) (β / 2) γ (1 - (1 - z) ^ 2))
      (connectedComponentIn (ball 0 1 ∩ {z | ‖1 - (1 - z) ^ 2‖ < 1}) 0) := by
  have h := heunLocal_eqOn_ordinaryHypergeometric_comp (a := 2) (q := α * β) (α := α) (β := β)
    (γ := γ) (δ := α + β - 2 * γ + 1) (A := α / 2) (B := β / 2) (ψ := fun z ↦ 1 - (1 - z) ^ 2)
    (by fun_prop) (eventually_of_mem (ball_mem_nhds 0 (by norm_num [Real.lt_sqrt])) fun z hz ↦
      heunLocal_two_eq_ordinaryHypergeometric hγ (mem_ball_zero_iff.1 hz))
  rwa [min_eq_left (by norm_num : (1 : ℝ) ≤ ‖(2 : ℂ)‖)] at h

/-- **The cubic reduction on the connected component of `0`.**
`Hl(4, αβ; α, β, 1/2, 2(α + β)/3; z) = ₂F₁(α/3, β/3; 1/2; 1 - (1 - z)²(1 - z/4))` for every `z`
in the connected component of `0` in `{z | ‖z‖ < 1, ‖1 - (1 - z)²(1 - z/4)‖ < 1}`. -/
theorem heunLocal_four_eqOn_ordinaryHypergeometric {α β : ℂ} :
    Set.EqOn (heunLocal 4 (α * β) α β (1 / 2) (2 * (α + β) / 3))
      (fun z ↦ ordinaryHypergeometric (α / 3) (β / 3) (1 / 2) (1 - (1 - z) ^ 2 * (1 - z / 4)))
      (connectedComponentIn (ball 0 1 ∩ {z | ‖1 - (1 - z) ^ 2 * (1 - z / 4)‖ < 1}) 0) := by
  have h := heunLocal_eqOn_ordinaryHypergeometric_comp (a := 4) (q := α * β) (α := α) (β := β)
    (γ := 1 / 2) (δ := 2 * (α + β) / 3) (A := α / 3) (B := β / 3)
    (ψ := fun z ↦ 1 - (1 - z) ^ 2 * (1 - z / 4)) (by fun_prop)
    (eventually_of_mem (ball_mem_nhds 0 (by norm_num)) fun z hz ↦
      heunLocal_four_eq_ordinaryHypergeometric (mem_ball_zero_iff.1 hz))
  rwa [min_eq_left (by norm_num : (1 : ℝ) ≤ ‖(4 : ℂ)‖)] at h

/-- **The cubic reduction at a primitive sixth root of unity on the connected component of `0`.**
Let `ω² - ω + 1 = 0` and `(α + β + 1)/3 ∉ {0, -1, -2, …}`. Then
`Hl(ω, αβ(1 + ω)/3; α, β, (α + β + 1)/3, (α + β + 1)/3; z)` equals
`₂F₁(α/3, β/3; (α + β + 1)/3; 1 - (1 - (2 - ω)z)³)` for every `z` in the connected component of
`0` in `{z | ‖z‖ < 1, ‖1 - (1 - (2 - ω)z)³‖ < 1}`. For `ω = 1/2 + i√3/2` this extends
DLMF 31.7.4. -/
theorem heunLocal_eqOn_ordinaryHypergeometric_of_sq_sub_add_eq_zero {ω α β : ℂ}
    (hω : ω ^ 2 - ω + 1 = 0) (hγ : ∀ n : ℕ, (α + β + 1) / 3 ≠ -n) :
    Set.EqOn (heunLocal ω (α * β * (1 + ω) / 3) α β ((α + β + 1) / 3) ((α + β + 1) / 3))
      (fun z ↦ ordinaryHypergeometric (α / 3) (β / 3) ((α + β + 1) / 3)
        (1 - (1 - (2 - ω) * z) ^ 3))
      (connectedComponentIn (ball 0 1 ∩ {z | ‖1 - (1 - (2 - ω) * z) ^ 3‖ < 1}) 0) := by
  have hω1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 6)
    (by linear_combination (ω + 1) * (ω ^ 3 - 1) * hω) (by norm_num)
  have h := heunLocal_eqOn_ordinaryHypergeometric_comp (a := ω) (q := α * β * (1 + ω) / 3)
    (α := α) (β := β) (γ := (α + β + 1) / 3) (δ := (α + β + 1) / 3) (A := α / 3) (B := β / 3)
    (ψ := fun z ↦ 1 - (1 - (2 - ω) * z) ^ 3) (by fun_prop)
    (eventually_of_mem (ball_mem_nhds 0 (by norm_num)) fun z hz ↦
      heunLocal_eq_ordinaryHypergeometric_of_sq_sub_add_eq_zero hω hγ (mem_ball_zero_iff.1 hz))
  rwa [min_eq_left hω1.ge] at h

end Reductions

end TauCeti
