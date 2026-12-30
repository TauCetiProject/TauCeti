/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Summable
import TauCeti.Analysis.SpecialFunctions.Heun.Equivalent
import TauCeti.Order.Filter.AtTopBot

/-!
# The local Heun series on its circle of convergence

The series `Hl(a, q; α, β, γ, δ; z) = ∑ cⱼ zʲ` converges for `‖z‖ < min 1 ‖a‖`. This file treats
the boundary circle for `‖a‖ ≠ 1`. The circle passes through one singular point of Heun's
equation: through `1`, with exponents `0` and `1 - δ`, when `‖a‖ > 1`, and through `a`, with
exponents `0` and `1 - ε`, when `‖a‖ < 1`; here `ε = α + β + 1 - γ - δ`. The series converges
absolutely on the closed disc if `re δ < 1` in the first case and if `re ε < 1` in the second.

The results are statements on the coefficients `cⱼ = heunLocalCoeff a q α β γ δ j` and hold for
all remaining parameters. For `γ ∈ {0, -1, -2, …}`, or for `a = 0`, the coefficients are those that
the recurrence gives with Lean's `x / 0 = 0`.

## Main results

* `TauCeti.summable_norm_heunLocalCoeff`: for `‖a‖ > 1` and `re δ < 1`, `∑ ‖cⱼ‖` converges.
* `TauCeti.summable_norm_heunLocalCoeff_mul_norm_pow`: for `‖a‖ < 1` and `re ε < 1`,
  `∑ ‖cⱼ‖ ‖a‖ʲ` converges.
* `TauCeti.tendstoUniformlyOn_heunLocal_closedBall_one` and
  `TauCeti.tendstoUniformlyOn_heunLocal_closedBall_norm`: in these two cases the series converges
  uniformly on the closed disc of radius `1`, respectively `‖a‖`.
* `TauCeti.continuousOn_heunLocal_closedBall_one` and
  `TauCeti.continuousOn_heunLocal_closedBall_norm`: its sum is continuous on this closed disc.

## References

* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Theorem 8.1, p. 145.

The first result is also in `DLMF/Heun/SeriesBoundary.lean`
(`summable_heunLocalCoeff_of_norm_le_one`) in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), from which the first-order terms of the recurrence are
taken; the summability is proved here by a different argument.
-/

public section

open Filter Metric Topology

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-- `Rⱼ₊₁ = a (j + 2) (j + 1 + γ)`. -/
private theorem heunR_add_one (a γ : ℂ) (j : ℕ) :
    heunR a γ (j + 1) = a * ((2 + j) * ((1 + γ) + j)) := by
  rw [heunR_def]
  push_cast
  ring

/-- `j (b + c j) / Rⱼ₊₁` tends to `c / a`. -/
private theorem tendsto_natCast_mul_div_heunR (a b c γ : ℂ) :
    Tendsto (fun j : ℕ ↦ (j : ℂ) * ((b + c * j) / heunR a γ (j + 1))) atTop (𝓝 (c / a)) := by
  have h₁ := tendsto_add_mul_div_add_mul_atTop_nhds 0 2 1 (one_ne_zero (α := ℂ))
  have h₂ := tendsto_add_mul_div_add_mul_atTop_nhds b (1 + γ) c (one_ne_zero (α := ℂ))
  have h := (h₁.mul h₂).const_mul a⁻¹
  rw [div_one, div_one, one_mul, ← div_eq_inv_mul] at h
  refine h.congr fun j ↦ ?_
  rw [heunR_add_one, div_mul_div_comm, ← div_eq_inv_mul, div_div, mul_div_assoc']
  congr 1 <;> ring

/-- For every `γ`, the factors `j + 2` and `j + 1 + γ` of `Rⱼ₊₁` are nonzero for large `j`. -/
private theorem eventually_heunR_factors_ne_zero (γ : ℂ) :
    ∀ᶠ j : ℕ in atTop, 2 + (j : ℂ) ≠ 0 ∧ (1 + γ) + (j : ℂ) ≠ 0 := by
  filter_upwards [eventually_add_mul_eq_zero_iff (2 : ℂ) 1,
    eventually_add_mul_eq_zero_iff (1 + γ) 1] with j h₂ hγ
  simpa using And.intro h₂ hγ

/-- **Absolute convergence on the unit circle** (Kristensson, Theorem 8.1). For `‖a‖ > 1` and
`re δ < 1` the coefficients of `Hl(a, q; α, β, γ, δ; ·)` are absolutely summable. -/
theorem summable_norm_heunLocalCoeff (ha : 1 < ‖a‖) (hδ : δ.re < 1) :
    Summable fun j ↦ ‖heunLocalCoeff a q α β γ δ j‖ := by
  have ha₀ : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  have ha₁ : a - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at ha
  let c := -(a * δ + heunEps α β γ δ - 2 * (1 + a))
  refine summable_norm_of_recurrence (𝕜 := ℂ) (ρ := a⁻¹) (φ := c / a) (ψ := (α + β - 3 - γ) / a)
    (f := fun j ↦ -((heunQ a α β γ δ (j + 1) + q) / heunR a γ (j + 1)))
    (g := fun j ↦ heunP α β (j + 1) / heunR a γ (j + 1))
    (by simpa using inv_lt_one_of_one_lt₀ ha) ?_ ?_ (.of_forall fun j ↦ ?_) ?_
  · refine (tendsto_natCast_mul_div_heunR a (c - q + (1 + a) * γ) c γ).congr' ?_
    filter_upwards [eventually_heunR_factors_ne_zero γ] with j ⟨hj₂, hj⟩
    rw [heunR_add_one, heunQ_def]
    push_cast
    field_simp
    simp only [c]
    ring
  · refine (tendsto_natCast_mul_div_heunR a (α * β - 2 * (1 + γ)) (α + β - 3 - γ) γ).congr' ?_
    filter_upwards [eventually_heunR_factors_ne_zero γ] with j ⟨hj₂, hj⟩
    rw [heunR_add_one, heunP_add_one]
    field_simp
    ring
  · rw [heunLocalCoeff_add_two]
    ring
  · have h : (c / a + (α + β - 3 - γ) / a) / (1 - a⁻¹) = 2 - δ := by
      simp only [c, heunEps]
      field_simp
      ring
    rw [h]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.re_ofNat]
    linarith

/-- **Absolute convergence on the circle `‖z‖ = ‖a‖`.** For `‖a‖ < 1` and `re ε < 1`, with
`ε = α + β + 1 - γ - δ`, the series of `Hl(a, q; α, β, γ, δ; ·)` converges absolutely at every
point of norm `‖a‖`. -/
theorem summable_norm_heunLocalCoeff_mul_norm_pow (ha : ‖a‖ < 1)
    (hε : (heunEps α β γ δ).re < 1) :
    Summable fun j ↦ ‖heunLocalCoeff a q α β γ δ j‖ * ‖a‖ ^ j := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    simp [zero_pow (Finset.notMem_singleton.1 hj)]
  · have h := summable_norm_heunLocalCoeff (q := q / a) (α := α) (β := β) (γ := γ)
      (a := a⁻¹) (by simpa using (one_lt_inv₀ (norm_pos_iff.2 ha₀)).2 ha) hε
    simpa only [heunLocalCoeff_inv, norm_mul, norm_pow, mul_comm] using h

/-- A closed disc on which the coefficients give a summable majorant is one of uniform
convergence. -/
private theorem tendstoUniformlyOn_heunLocal {r : ℝ}
    (h : Summable fun j ↦ ‖heunLocalCoeff a q α β γ δ j‖ * r ^ j) :
    TendstoUniformlyOn (fun n z ↦ ∑ j ∈ Finset.range n, heunLocalCoeff a q α β γ δ j * z ^ j)
      (heunLocal a q α β γ δ) atTop (closedBall 0 r) := by
  refine (tendstoUniformlyOn_tsum_nat h fun j z hz ↦ ?_).congr_right fun z _ ↦
    (heunLocal_def a q α β γ δ z).symm
  rw [norm_mul, norm_pow]
  gcongr
  exact mem_closedBall_zero_iff.1 hz

/-- For `‖a‖ > 1` and `re δ < 1` the series of `Hl(a, q; α, β, γ, δ; ·)` converges uniformly on the
closed unit disc. -/
theorem tendstoUniformlyOn_heunLocal_closedBall_one (ha : 1 < ‖a‖) (hδ : δ.re < 1) :
    TendstoUniformlyOn (fun n z ↦ ∑ j ∈ Finset.range n, heunLocalCoeff a q α β γ δ j * z ^ j)
      (heunLocal a q α β γ δ) atTop (closedBall 0 1) :=
  tendstoUniformlyOn_heunLocal (by simpa using summable_norm_heunLocalCoeff ha hδ)

/-- For `‖a‖ < 1` and `re ε < 1`, with `ε = α + β + 1 - γ - δ`, the series of
`Hl(a, q; α, β, γ, δ; ·)` converges uniformly on the closed disc of radius `‖a‖`. -/
theorem tendstoUniformlyOn_heunLocal_closedBall_norm (ha : ‖a‖ < 1)
    (hε : (heunEps α β γ δ).re < 1) :
    TendstoUniformlyOn (fun n z ↦ ∑ j ∈ Finset.range n, heunLocalCoeff a q α β γ δ j * z ^ j)
      (heunLocal a q α β γ δ) atTop (closedBall 0 ‖a‖) :=
  tendstoUniformlyOn_heunLocal (summable_norm_heunLocalCoeff_mul_norm_pow ha hε)

/-- For `‖a‖ > 1` and `re δ < 1` the function `Hl(a, q; α, β, γ, δ; ·)` is continuous on the closed
unit disc. -/
theorem continuousOn_heunLocal_closedBall_one (ha : 1 < ‖a‖) (hδ : δ.re < 1) :
    ContinuousOn (heunLocal a q α β γ δ) (closedBall 0 1) :=
  (tendstoUniformlyOn_heunLocal_closedBall_one ha hδ).continuousOn
    (.of_forall fun n ↦ by fun_prop)

/-- For `‖a‖ < 1` and `re ε < 1`, with `ε = α + β + 1 - γ - δ`, the function
`Hl(a, q; α, β, γ, δ; ·)` is continuous on the closed disc of radius `‖a‖`. -/
theorem continuousOn_heunLocal_closedBall_norm (ha : ‖a‖ < 1) (hε : (heunEps α β γ δ).re < 1) :
    ContinuousOn (heunLocal a q α β γ δ) (closedBall 0 ‖a‖) :=
  (tendstoUniformlyOn_heunLocal_closedBall_norm ha hε).continuousOn
    (.of_forall fun n ↦ by fun_prop)

end TauCeti
