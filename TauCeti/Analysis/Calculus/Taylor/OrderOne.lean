/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor's formula of order one with integral remainder

For a function `a` on `ℝ` with values in a real Banach space, whose derivative `b` is
differentiable with derivative `c` continuous on `[t₀, t]`, Taylor's formula of order one with
integral remainder reads

`a t = a t₀ + (t - t₀) b t₀ + ∫_{t₀}^t (t - r) c r dr`

(`TauCeti.intervalIntegral.eq_add_sub_smul_add_integral_sub_smul`). Derivatives within `[t₀, t]`
suffice, one-sided at the endpoints
(`TauCeti.intervalIntegral.eq_add_sub_smul_add_integral_sub_smul_of_hasDerivWithinAt`): the
difference of the two sides has zero derivative within `[t₀, t]`, so it is constant there by the
mean value inequality.

Conversely, the remainder term `σ ↦ ∫_{t₀}^σ (σ - r) A r dr` of a function `A` continuous on a
compact interval `[a, b]` containing `t₀` has derivative `∫_{t₀}^τ A r dr` within `[a, b]` at
every `τ ∈ [a, b]` (`TauCeti.intervalIntegral.hasDerivWithinAt_integral_sub_smul`), and that
primitive in turn has derivative `A τ` within `[a, b]`
(`TauCeti.intervalIntegral.hasDerivWithinAt_integral`, in
`TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`). So the remainder term is twice
differentiable within `[a, b]` with second derivative `A`.

## Main declarations

* `TauCeti.intervalIntegral.eq_add_sub_smul_add_integral_sub_smul`: Taylor's formula of order one
  with integral remainder, and
  `TauCeti.intervalIntegral.eq_add_sub_smul_add_integral_sub_smul_of_hasDerivWithinAt`, its form
  with derivatives within `[t₀, t]`.
* `TauCeti.intervalIntegral.intervalIntegrable_sub_smul`: the integrand of the remainder term is
  interval integrable.
* `TauCeti.intervalIntegral.hasDerivWithinAt_integral_sub_smul`: the derivative of the remainder
  term `σ ↦ ∫_{t₀}^σ (σ - r) A r dr`.
* `ContDiff.contDiff_integral_sub_smul` and `Continuous.deriv_integral_sub_smul`: the second
  primitive `t ↦ ∫ s in t..T, (s - t) • g s` of a `Cⁿ` function `g` is `Cⁿ⁺²`, with derivative
  `t ↦ ∫ s in T..t, g s`, so it vanishes with its derivative at `T` and has second derivative `g`.
-/

public section

open MeasureTheory Set

namespace TauCeti

namespace intervalIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The weighted function `r ↦ (t - r) v r` is interval integrable on `[t₀, t]` when `v` is
continuous there. -/
theorem intervalIntegrable_sub_smul {v : ℝ → X} {t₀ t : ℝ} (hv : ContinuousOn v (uIcc t₀ t)) :
    IntervalIntegrable (fun r ↦ (t - r) • v r) volume t₀ t :=
  ((continuous_const.sub continuous_id).continuousOn.smul hv).intervalIntegrable

variable [CompleteSpace X]

/-- Within a compact interval `[a, b]` containing the base point `t₀`, the remainder term
`σ ↦ ∫_{t₀}^σ (σ - r) A r dr` of a continuous `A` has derivative `∫_{t₀}^τ A r dr` at `τ`. -/
theorem hasDerivWithinAt_integral_sub_smul {A : ℝ → X} {a b t₀ τ : ℝ}
    (hA : ContinuousOn A (Icc a b)) (ht₀ : t₀ ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    HasDerivWithinAt (fun σ ↦ ∫ r in t₀..σ, (σ - r) • A r) (∫ r in t₀..τ, A r) (Icc a b) τ := by
  have hrA : ContinuousOn (fun r ↦ r • A r) (Icc a b) := continuousOn_id.smul hA
  -- On `[a, b]`, `∫_{t₀}^σ (σ - r) A r dr = σ ∫_{t₀}^σ A r dr - ∫_{t₀}^σ r A r dr`.
  have hsplit (σ : ℝ) (hσ : σ ∈ Icc a b) : ∫ r in t₀..σ, (σ - r) • A r =
      σ • (∫ r in t₀..σ, A r) - ∫ r in t₀..σ, r • A r := by
    have h₁ : IntervalIntegrable (fun r ↦ σ • A r) volume t₀ σ :=
      (continuousOn_const.smul (hA.mono (uIcc_subset_Icc ht₀ hσ))).intervalIntegrable
    simp_rw [sub_smul]
    rw [_root_.intervalIntegral.integral_sub h₁
      (hrA.mono (uIcc_subset_Icc ht₀ hσ)).intervalIntegrable,
      _root_.intervalIntegral.integral_smul]
  have h := ((hasDerivWithinAt_id τ (Icc a b)).smul (hasDerivWithinAt_integral hA ht₀ hτ)).sub
    (hasDerivWithinAt_integral hrA ht₀ hτ)
  refine (h.congr hsplit (hsplit τ hτ)).congr_deriv ?_
  simp

/-- **Taylor's formula of order one with one-sided derivatives**: if `a' = b` and `b' = c` within
`[t₀, t]`, with `c` continuous there, then
`a t = a t₀ + (t - t₀) b t₀ + ∫_{t₀}^t (t - r) c r dr`. Only derivatives within `[t₀, t]` are
assumed, so at the endpoints they may be one-sided. -/
theorem eq_add_sub_smul_add_integral_sub_smul_of_hasDerivWithinAt {a b c : ℝ → X} {t₀ t : ℝ}
    (ha : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt a (b τ) (uIcc t₀ t) τ)
    (hb : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt b (c τ) (uIcc t₀ t) τ)
    (hc : ContinuousOn c (uIcc t₀ t)) :
    a t = a t₀ + (t - t₀) • b t₀ + ∫ r in t₀..t, (t - r) • c r := by
  have ht₀ : t₀ ∈ uIcc t₀ t := left_mem_uIcc
  -- A function with zero derivative within `[t₀, t]` is constant there.
  have hconst {f : ℝ → X} (hf : ∀ τ ∈ uIcc t₀ t, HasDerivWithinAt f 0 (uIcc t₀ t) τ) {τ : ℝ}
      (hτ : τ ∈ uIcc t₀ t) : f τ = f t₀ := by
    simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
      (fun _ _ ↦ norm_zero.le) (convex_uIcc t₀ t) ht₀ hτ
  -- So `b` is the primitive `σ ↦ b t₀ + ∫_{t₀}^σ c r dr` of `c` on `[t₀, t]`.
  have hbc (σ : ℝ) (hσ : σ ∈ uIcc t₀ t) : b σ = b t₀ + ∫ r in t₀..σ, c r := by
    have h := hconst (f := fun σ ↦ b σ - ∫ r in t₀..σ, c r) (fun τ hτ ↦ by
      have hd := (hb τ hτ).sub (hasDerivWithinAt_integral hc ht₀ hτ)
      rwa [sub_self] at hd) hσ
    rw [_root_.intervalIntegral.integral_same, sub_zero, sub_eq_iff_eq_add'] at h
    rw [h, add_comm]
  -- And the difference of the two sides of the formula has zero derivative on `[t₀, t]`.
  have h := hconst (f := fun σ ↦ a σ - ((σ - t₀) • b t₀ + ∫ r in t₀..σ, (σ - r) • c r))
    (fun σ hσ ↦ ?_) right_mem_uIcc
  · rw [sub_self, zero_smul, _root_.intervalIntegral.integral_same, add_zero, sub_zero,
      sub_eq_iff_eq_add'] at h
    rw [h]
    abel
  have hd := (ha σ hσ).sub ((((hasDerivWithinAt_id σ _).sub_const t₀).smul_const (b t₀)).add
    (hasDerivWithinAt_integral_sub_smul hc ht₀ hσ))
  rwa [one_smul, ← hbc σ hσ, sub_self] at hd

/-- **Taylor's formula of order one with integral remainder**: if `a' = b` and `b' = c` on
`[t₀, t]`, with `c` continuous there, then
`a t = a t₀ + (t - t₀) b t₀ + ∫_{t₀}^t (t - r) c r dr`. -/
theorem eq_add_sub_smul_add_integral_sub_smul {a b c : ℝ → X} {t₀ t : ℝ}
    (ha : ∀ τ ∈ uIcc t₀ t, HasDerivAt a (b τ) τ) (hb : ∀ τ ∈ uIcc t₀ t, HasDerivAt b (c τ) τ)
    (hc : ContinuousOn c (uIcc t₀ t)) :
    a t = a t₀ + (t - t₀) • b t₀ + ∫ r in t₀..t, (t - r) • c r :=
  eq_add_sub_smul_add_integral_sub_smul_of_hasDerivWithinAt
    (fun τ hτ ↦ (ha τ hτ).hasDerivWithinAt) (fun τ hτ ↦ (hb τ hτ).hasDerivWithinAt) hc

end intervalIntegral

end TauCeti

section SecondPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E}

/-- The second primitive `t ↦ ∫ s in t..T, (s - t) • g s` of a continuous `g`, which vanishes with
its derivative at `T`, has derivative `∫ s in T..t, g s`. -/
theorem Continuous.hasDerivAt_integral_sub_smul (hg : Continuous g) (T t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in t..T, (s - t) • g s) (∫ s in T..t, g s) t := by
  -- It is the Taylor remainder `t ↦ ∫ s in T..t, (t - s) • g s` based at `T`.
  have heq : (fun t ↦ ∫ s in t..T, (s - t) • g s) = fun t ↦ ∫ s in T..t, (t - s) • g s := by
    funext t
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp_rw [← neg_smul, neg_sub]
  rw [heq]
  exact (TauCeti.intervalIntegral.hasDerivWithinAt_integral_sub_smul (a := min T t - 1)
    (b := max T t + 1) hg.continuousOn ⟨by linarith [min_le_left T t], by
      linarith [le_max_left T t]⟩ ⟨by linarith [min_le_right T t], by
      linarith [le_max_right T t]⟩).hasDerivAt
    (Icc_mem_nhds (by linarith [min_le_right T t]) (by linarith [le_max_right T t]))

/-- The derivative of the second primitive `t ↦ ∫ s in t..T, (s - t) • g s` of a continuous `g`
is the primitive `t ↦ ∫ s in T..t, g s`. -/
theorem Continuous.deriv_integral_sub_smul (hg : Continuous g) (T : ℝ) :
    deriv (fun t ↦ ∫ s in t..T, (s - t) • g s) = fun t ↦ ∫ s in T..t, g s :=
  funext fun t ↦ (hg.hasDerivAt_integral_sub_smul T t).deriv

/-- The second primitive `t ↦ ∫ s in t..T, (s - t) • g s` of a `Cⁿ` function `g` is `Cⁿ⁺²`. -/
theorem ContDiff.contDiff_integral_sub_smul {n : ℕ∞} (hg : ContDiff ℝ n g) (T : ℝ) :
    ContDiff ℝ (n + 2) fun t ↦ ∫ s in t..T, (s - t) • g s := by
  have hn : (n : WithTop ℕ∞) + 2 = ((n + 1 : ℕ∞) : WithTop ℕ∞) + 1 := by
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  rw [hn]
  exact contDiff_succ_iff_deriv.2
    ⟨fun t ↦ (hg.continuous.hasDerivAt_integral_sub_smul T t).differentiableAt, by simp,
      hg.continuous.deriv_integral_sub_smul T ▸
        intervalIntegral.contDiff_primitive_of_contDiff hg T⟩

end SecondPrimitive
