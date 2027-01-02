/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.SingularRank
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The singular points of the four confluent Heun equations

This file finds the singular points of the four confluent forms of Heun's equation, with their
ranks (`TauCeti.HasSingularRankAt`; rank `0` means a regular singular point, a positive rank an
irregular one), and the exponents at the regular ones. The equations, in the form
`w'' + f(z) w' + g(z) w = 0`, are

* the confluent equation (DLMF 31.12.1): `f = γ/z + δ/(z - 1) + ε`, `g = (αz - q)/(z(z - 1))`;
* the doubly confluent equation (DLMF 31.12.2): `f = δ/z² + γ/z + 1`, `g = (αz - q)/z²`;
* the biconfluent equation (DLMF 31.12.3): `f = -(γ/z + δ + z)`, `g = (αz - q)/z`;
* the triconfluent equation (DLMF 31.12.4): `f = (γ + z) z`, `g = αz - q`.

For generic parameters the confluent equation has regular singular points at `0`, `1` and one of
rank one at `∞`; the doubly confluent equation has singular points of rank one at `0` and `∞`; the
biconfluent equation has a regular singular point at `0` and one of rank two at `∞`; and the
triconfluent equation has only the singular point `∞`, of rank three. The statements give the
exact conditions on the parameters. For the confluent equation the point `∞` has rank one also when
`ε = 0`, as long as `α ≠ 0`; it is regular or ordinary only for `ε = α = 0`, when the equation is
hypergeometric.

The exponents at a regular singular point `c` are the numbers `ρ`, `σ` with
`(z - c) f(z) → 1 - ρ - σ` and `(z - c)² g(z) → ρ σ` as `z → c`, that is the roots of the indicial
equation. This is the form of `MeromorphicAt.exists_fuchsian_exponents`.

## Main results

* Confluent equation: `TauCeti.confluentHeun_hasSingularRankAt_zero_iff`,
  `TauCeti.confluentHeun_hasSingularRankAt_one_iff`,
  `TauCeti.confluentHeun_hasSingularRankAtInfinity_one_iff`,
  `TauCeti.confluentHeun_hasSingularRankAtInfinity_zero_iff`,
  `TauCeti.confluentHeun_exponents_zero`, `TauCeti.confluentHeun_exponents_one`,
  `TauCeti.confluentHeun_analyticAt`.
* Doubly confluent equation: `TauCeti.doublyConfluentHeun_hasSingularRankAt_zero_iff`,
  `TauCeti.doublyConfluentHeun_hasSingularRankAtInfinity`,
  `TauCeti.doublyConfluentHeun_analyticAt`.
* Biconfluent equation: `TauCeti.biconfluentHeun_hasSingularRankAt_zero_iff`,
  `TauCeti.biconfluentHeun_hasSingularRankAtInfinity`, `TauCeti.biconfluentHeun_exponents_zero`,
  `TauCeti.biconfluentHeun_analyticAt`.
* Triconfluent equation: `TauCeti.triconfluentHeun_hasSingularRankAtInfinity`,
  `TauCeti.triconfluentHeun_analyticAt`.

## References

* *NIST Digital Library of Mathematical Functions*, §31.12, equations 31.12.1–31.12.4.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §2.7, (2.7.1)–(2.7.9), pp. 27–29, and Part B, §1.1, pp. 89–93.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.5, pp. 158–159.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 5, §4.1, p. 148.

The classification is also in B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Heun/Confluent.lean`, for nonzero leading coefficients and with a definition of the rank by
growth; the proofs here are different.
-/

public section

open Filter Topology

namespace TauCeti

variable (ε α q γ δ : ℂ)

/-! ### The confluent equation -/

/-- The coefficients of the confluent Heun equation are analytic at every `z ≠ 0, 1`. -/
theorem confluentHeun_analyticAt {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    AnalyticAt ℂ (fun z ↦ γ / z + δ / (z - 1) + ε) z ∧
      AnalyticAt ℂ (fun z ↦ (α * z - q) / (z * (z - 1))) z := by
  have h₁' := sub_ne_zero.2 h₁
  constructor <;> fun_prop (disch := simp [h₀, h₁'])

/-- The confluent Heun equation has a regular singular point at `0` unless `γ = q = 0`, when `0` is
an ordinary point. -/
theorem confluentHeun_hasSingularRankAt_zero_iff :
    HasSingularRankAt (fun z ↦ γ / z + δ / (z - 1) + ε) (fun z ↦ (α * z - q) / (z * (z - 1))) 0 0 ↔
      γ ≠ 0 ∨ q ≠ 0 := by
  rw [hasSingularRankAt_iff_of_eventuallyEq' (F := fun z ↦ γ + z * (δ / (z - 1) + ε))
    (G := fun z ↦ (α * z - q) / (z - 1)) (by fun_prop (disch := simp))
    (by fun_prop (disch := simp)) ?_ ?_]
  · simp
  all_goals
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin zero_ne_one]
      with z (h₀ : z ≠ 0) h₁
    have : z - 1 ≠ 0 := sub_ne_zero.2 h₁
    field_simp
    ring

/-- The confluent Heun equation has a regular singular point at `1` unless `δ = 0` and `α = q`,
when `1` is an ordinary point. -/
theorem confluentHeun_hasSingularRankAt_one_iff :
    HasSingularRankAt (fun z ↦ γ / z + δ / (z - 1) + ε) (fun z ↦ (α * z - q) / (z * (z - 1))) 1 0 ↔
      δ ≠ 0 ∨ α ≠ q := by
  rw [hasSingularRankAt_iff_of_eventuallyEq' (F := fun z ↦ δ + (z - 1) * (γ / z + ε))
    (G := fun z ↦ (α * z - q) / z) (by fun_prop (disch := simp))
    (by fun_prop (disch := simp)) ?_ ?_]
  · simp [sub_eq_zero]
  all_goals
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)]
      with z h₁ h₀
    have : z - 1 ≠ 0 := sub_ne_zero.2 h₁
    field_simp
    ring

/-- The exponents of the confluent Heun equation at `0` are `0` and `1 - γ`. -/
theorem confluentHeun_exponents_zero :
    Tendsto (fun z ↦ z * (γ / z + δ / (z - 1) + ε)) (𝓝[≠] 0) (𝓝 (1 - 0 - (1 - γ))) ∧
      Tendsto (fun z ↦ z ^ 2 * ((α * z - q) / (z * (z - 1)))) (𝓝[≠] 0)
        (𝓝 (0 * (1 - γ))) := by
  have hF : ContinuousAt (fun z : ℂ ↦ γ + z * (δ / (z - 1) + ε)) 0 := by
    fun_prop (disch := simp)
  have hG : ContinuousAt (fun z : ℂ ↦ z * ((α * z - q) / (z - 1))) 0 := by
    fun_prop (disch := simp)
  constructor
  · refine (by simpa using hF.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (h₀ : z ≠ 0)
    field_simp
    ring
  · refine (by simpa using hG.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (h₀ : z ≠ 0)
    field_simp

/-- The exponents of the confluent Heun equation at `1` are `0` and `1 - δ`. -/
theorem confluentHeun_exponents_one :
    Tendsto (fun z ↦ (z - 1) * (γ / z + δ / (z - 1) + ε)) (𝓝[≠] 1) (𝓝 (1 - 0 - (1 - δ))) ∧
      Tendsto (fun z ↦ (z - 1) ^ 2 * ((α * z - q) / (z * (z - 1)))) (𝓝[≠] 1)
        (𝓝 (0 * (1 - δ))) := by
  have hF : ContinuousAt (fun z : ℂ ↦ δ + (z - 1) * (γ / z + ε)) 1 := by
    fun_prop (disch := simp)
  have hG : ContinuousAt (fun z : ℂ ↦ (z - 1) * ((α * z - q) / z)) 1 := by
    fun_prop (disch := simp)
  constructor
  · refine (by simpa using hF.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (h₁ : z ≠ 1)
    have : z - 1 ≠ 0 := sub_ne_zero.2 h₁
    field_simp
    ring
  · refine (by simpa using hG.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (h₁ : z ≠ 1)
    have : z - 1 ≠ 0 := sub_ne_zero.2 h₁
    field_simp

/-- The confluent Heun equation has an irregular singular point of rank one at `∞` if and only if
`ε ≠ 0` or `α ≠ 0`. -/
theorem confluentHeun_hasSingularRankAtInfinity_one_iff :
    HasSingularRankAtInfinity (fun z ↦ γ / z + δ / (z - 1) + ε)
      (fun z ↦ (α * z - q) / (z * (z - 1))) 1 ↔ ε ≠ 0 ∨ α ≠ 0 := by
  rw [hasSingularRankAtInfinity_iff, hasSingularRankAt_iff_of_eventuallyEq'
    (F := fun t ↦ t * (2 - γ - δ / (1 - t)) - ε) (G := fun t ↦ (α - q * t) / (1 - t))
    (by fun_prop (disch := simp)) (by fun_prop (disch := simp)) ?_ ?_]
  · simp
  all_goals
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin zero_ne_one]
      with t (h₀ : t ≠ 0) h₁
    have : 1 - t ≠ 0 := sub_ne_zero.2 h₁.symm
    have : t⁻¹ - 1 ≠ 0 := sub_ne_zero.2 (inv_ne_one.2 h₁)
    field_simp
    ring

/-- The confluent Heun equation has a regular singular point at `∞` if and only if `ε = α = 0` and
`γ + δ ≠ 2` or `q ≠ 0`; for `ε = α = q = 0` and `γ + δ = 2` the point `∞` is ordinary. -/
theorem confluentHeun_hasSingularRankAtInfinity_zero_iff :
    HasSingularRankAtInfinity (fun z ↦ γ / z + δ / (z - 1) + ε)
      (fun z ↦ (α * z - q) / (z * (z - 1))) 0 ↔ ε = 0 ∧ α = 0 ∧ (γ + δ ≠ 2 ∨ q ≠ 0) := by
  by_cases h : ε = 0 ∧ α = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hG : HasDerivAt (fun t : ℂ ↦ -q / (1 - t)) (-q) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (-q)).fun_div ((hasDerivAt_id' (0 : ℂ)).const_sub 1)
        (by simp)
    rw [hasSingularRankAtInfinity_iff_of_eventuallyEq (F := fun t ↦ 2 - γ - δ / (1 - t))
      (G := fun t ↦ -q / (1 - t)) (by fun_prop (disch := simp)) (by fun_prop (disch := simp))
      ?_ ?_, hG.deriv]
    · simp [sub_sub, sub_eq_zero, eq_comm (a := (2 : ℂ))]
    all_goals
      filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin zero_ne_one]
        with t (h₀ : t ≠ 0) h₁
      have : 1 - t ≠ 0 := sub_ne_zero.2 h₁.symm
      have : t⁻¹ - 1 ≠ 0 := sub_ne_zero.2 (inv_ne_one.2 h₁)
      field_simp
      ring
  · refine ⟨fun h₀ ↦ ?_, fun h' ↦ (h ⟨h'.1, h'.2.1⟩).elim⟩
    exact absurd (h₀.unique ((confluentHeun_hasSingularRankAtInfinity_one_iff ε α q γ δ).2
      (not_and_or.1 h))) zero_ne_one

/-! ### The doubly confluent equation -/

/-- The coefficients of the doubly confluent Heun equation are analytic at every `z ≠ 0`. -/
theorem doublyConfluentHeun_analyticAt {z : ℂ} (h₀ : z ≠ 0) :
    AnalyticAt ℂ (fun z ↦ δ / z ^ 2 + γ / z + 1) z ∧
      AnalyticAt ℂ (fun z ↦ (α * z - q) / z ^ 2) z := by
  constructor <;> fun_prop (disch := simp [h₀])

/-- The doubly confluent Heun equation has an irregular singular point of rank one at `0` if and
only if `δ ≠ 0`. -/
theorem doublyConfluentHeun_hasSingularRankAt_zero_iff :
    HasSingularRankAt (fun z ↦ δ / z ^ 2 + γ / z + 1) (fun z ↦ (α * z - q) / z ^ 2) 0 1 ↔
      δ ≠ 0 := by
  rw [hasSingularRankAt_iff_of_eventuallyEq' (F := fun z ↦ δ + γ * z + z ^ 2)
    (G := fun z ↦ z * (α * z - q)) (by fun_prop) (by fun_prop) ?_ ?_]
  · simp
  all_goals
    filter_upwards [self_mem_nhdsWithin] with z (h₀ : z ≠ 0)
    field_simp
    ring

/-- The doubly confluent Heun equation has an irregular singular point of rank one at `∞`. -/
theorem doublyConfluentHeun_hasSingularRankAtInfinity :
    HasSingularRankAtInfinity (fun z ↦ δ / z ^ 2 + γ / z + 1) (fun z ↦ (α * z - q) / z ^ 2) 1 := by
  refine (hasSingularRankAtInfinity_iff_of_eventuallyEq
    (F := fun t ↦ 2 * t - (δ * t ^ 2 + γ * t + 1)) (G := fun t ↦ α * t - q * t ^ 2)
    (by fun_prop) (by fun_prop) ?_ ?_).2 (.inl (by simp))
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t (h₀ : t ≠ 0)
    field_simp

/-! ### The biconfluent equation -/

/-- The coefficients of the biconfluent Heun equation are analytic at every `z ≠ 0`. -/
theorem biconfluentHeun_analyticAt {z : ℂ} (h₀ : z ≠ 0) :
    AnalyticAt ℂ (fun z ↦ -(γ / z + δ + z)) z ∧ AnalyticAt ℂ (fun z ↦ (α * z - q) / z) z := by
  constructor <;> fun_prop (disch := simp [h₀])

/-- The biconfluent Heun equation has a regular singular point at `0` unless `γ = q = 0`, when `0`
is an ordinary point. -/
theorem biconfluentHeun_hasSingularRankAt_zero_iff :
    HasSingularRankAt (fun z ↦ -(γ / z + δ + z)) (fun z ↦ (α * z - q) / z) 0 0 ↔
      γ ≠ 0 ∨ q ≠ 0 := by
  rw [hasSingularRankAt_iff_of_eventuallyEq' (F := fun z ↦ -(γ + δ * z + z ^ 2))
    (G := fun z ↦ α * z - q) (by fun_prop) (by fun_prop) ?_ ?_]
  · simp
  all_goals
    filter_upwards [self_mem_nhdsWithin] with z (h₀ : z ≠ 0)
    field_simp
    ring

/-- The exponents of the biconfluent Heun equation at `0` are `0` and `1 + γ`. -/
theorem biconfluentHeun_exponents_zero :
    Tendsto (fun z ↦ z * -(γ / z + δ + z)) (𝓝[≠] 0) (𝓝 (1 - 0 - (1 + γ))) ∧
      Tendsto (fun z ↦ z ^ 2 * ((α * z - q) / z)) (𝓝[≠] 0) (𝓝 (0 * (1 + γ))) := by
  have hF : ContinuousAt (fun z : ℂ ↦ -(γ + δ * z + z ^ 2)) 0 := by fun_prop
  have hG : ContinuousAt (fun z : ℂ ↦ z * (α * z - q)) 0 := by fun_prop
  constructor
  · refine (by simpa using hF.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (h₀ : z ≠ 0)
    field_simp
    ring
  · refine (by simpa using hG.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ _ _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (h₀ : z ≠ 0)
    field_simp

/-- The biconfluent Heun equation has an irregular singular point of rank two at `∞`. -/
theorem biconfluentHeun_hasSingularRankAtInfinity :
    HasSingularRankAtInfinity (fun z ↦ -(γ / z + δ + z)) (fun z ↦ (α * z - q) / z) 2 := by
  refine (hasSingularRankAtInfinity_iff_of_eventuallyEq
    (F := fun t ↦ 2 * t ^ 2 + γ * t ^ 2 + δ * t + 1) (G := fun t ↦ t ^ 2 * (α - q * t))
    (by fun_prop) (by fun_prop) ?_ ?_).2 (.inl (by simp))
  · filter_upwards [self_mem_nhdsWithin] with t (h₀ : t ≠ 0)
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin] with t (h₀ : t ≠ 0)
    field_simp

/-! ### The triconfluent equation -/

/-- The coefficients of the triconfluent Heun equation are entire: it has no finite singular
point. -/
theorem triconfluentHeun_analyticAt (z : ℂ) :
    AnalyticAt ℂ (fun z ↦ (γ + z) * z) z ∧ AnalyticAt ℂ (fun z ↦ α * z - q) z := by
  constructor <;> fun_prop

/-- The triconfluent Heun equation has an irregular singular point of rank three at `∞`. -/
theorem triconfluentHeun_hasSingularRankAtInfinity :
    HasSingularRankAtInfinity (fun z ↦ (γ + z) * z) (fun z ↦ α * z - q) 3 := by
  refine (hasSingularRankAtInfinity_iff_of_eventuallyEq
    (F := fun t ↦ 2 * t ^ 3 - (γ * t + 1)) (G := fun t ↦ t ^ 3 * (α - q * t))
    (by fun_prop) (by fun_prop) ?_ ?_).2 (.inl (by simp))
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t (h₀ : t ≠ 0)
    field_simp

end TauCeti
