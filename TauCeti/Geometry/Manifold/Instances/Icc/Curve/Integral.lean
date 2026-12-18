/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc.Curve.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integrals weighted by the speed of a curve in a closed interval

Let `β : ℝ → [a, b]` be a curve in the manifold with boundary `[a, b]`, such as a cutoff that
reparametrizes the time of a diffeotopy. Integrands of the form `β' s * g s`, with the speed `β'`
read in `ℝ`, arise as the boundary terms of continuation strips in Floer theory.

* If `β` sits at `a` for `s ≤ s₀` and at `b` for `s ≥ s₁`, then `β' = 0` outside `(s₀, s₁)`, so the
  integral of `β' s * g s` over `ℝ` is its integral over `[s₀, s₁]`
  (`TauCeti.integral_deriv_coe_mul_eq_intervalIntegral`).
* If `β` is monotone and `C¹` and `g ≤ B ∘ β` on `[s₀, s₁]`, then substituting `t = β s` bounds the
  integral of `β' s * g s` over `[s₀, s₁]` by the integral of `B` from `β s₀` to `β s₁`
  (`TauCeti.intervalIntegral_deriv_coe_mul_le_intervalIntegral`), by
  `TauCeti.intervalIntegral.integral_mul_deriv_le_integral_of_le_comp`.
* Combining the two, if `β` is a monotone `C¹` curve sitting at `a` for `s ≤ s₀` and at `b` for
  `s ≥ s₁`, and `g ≤ B ∘ β` on `[s₀, s₁]`, then the integral of `β' s * g s` over `ℝ` is at most
  `∫ₐᵇ B` (`TauCeti.integral_deriv_coe_mul_le_intervalIntegral`).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold

namespace TauCeti

variable {a b : ℝ}

/-- For a curve `β` in `[a, b]` that sits at `a` for `s ≤ s₀` and at `b` for `s ≥ s₁`, an integrand
`β' s * g s` vanishes outside `[s₀, s₁]`, so its integral over `ℝ` is its integral over
`[s₀, s₁]`. -/
theorem integral_deriv_coe_mul_eq_intervalIntegral {β : ℝ → Icc a b} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hβ₀ : ∀ s ≤ s₀, (β s : ℝ) = a) (hβ₁ : ∀ s ≥ s₁, (β s : ℝ) = b) (g : ℝ → ℝ) :
    ∫ s, deriv (fun σ ↦ (β σ : ℝ)) s * g s =
      ∫ s in s₀..s₁, deriv (fun σ ↦ (β σ : ℝ)) s * g s := by
  rw [intervalIntegral.integral_of_le hs,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
  rw [deriv_coe_eq_zero_of_notMem_Ioo hβ₀ hβ₁ fun h ↦ hs (Ioo_subset_Ioc_self h), zero_mul]

/-- **Bounding the integral weighted by the speed of a monotone curve.** For a monotone `C¹` curve
`β` in `[a, b]`, if `g ≤ B ∘ β` on `[s₀, s₁]`, with `g` continuous and `B` integrable between
`β s₀` and `β s₁`, then the integral of `β' s * g s` over `[s₀, s₁]` is at most the integral of
`B` from `β s₀` to `β s₁`. -/
theorem intervalIntegral_deriv_coe_mul_le_intervalIntegral [Fact (a < b)] {β : ℝ → Icc a b}
    (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {g B : ℝ → ℝ} (hg : Continuous g)
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hB : IntervalIntegrable B volume (β s₀) (β s₁))
    (hgB : ∀ s ∈ Icc s₀ s₁, g s ≤ B (β s)) :
    ∫ s in s₀..s₁, deriv (fun σ ↦ (β σ : ℝ)) s * g s ≤ ∫ t in (β s₀ : ℝ)..(β s₁), B t := by
  have hβc : ContDiff ℝ 1 fun σ ↦ (β σ : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtypeVal_Icc.comp hβ)
  simp only [mul_comm (deriv _ _)]
  exact TauCeti.intervalIntegral.integral_mul_deriv_le_integral_of_le_comp hs
    hβc.continuous.continuousOn (fun x _ ↦ (hβc.differentiable one_ne_zero x).hasDerivAt)
    (fun _ _ ↦ ((Subtype.val_monotone _).comp hβm).deriv_nonneg)
    ((hg.mul (hβc.continuous_deriv le_rfl)).intervalIntegrable s₀ s₁) hB
    fun s hs ↦ hgB s (Ioo_subset_Icc_self hs)

/-- For a monotone `C¹` curve `β` in `[a, b]` that sits at `a` for `s ≤ s₀` and at `b` for
`s ≥ s₁`, if `g ≤ B ∘ β` on `[s₀, s₁]`, with `g` continuous and `B` integrable on `[a, b]`, then the
integral of `β' s * g s` over `ℝ` is at most `∫ₐᵇ B`. -/
theorem integral_deriv_coe_mul_le_intervalIntegral [Fact (a < b)] {β : ℝ → Icc a b}
    (hβ : ContMDiff 𝓘(ℝ) (𝓡∂ 1) 1 β) (hβm : Monotone β) {s₀ s₁ : ℝ}
    (hβ₀ : ∀ s ≤ s₀, (β s : ℝ) = a) (hβ₁ : ∀ s ≥ s₁, (β s : ℝ) = b) {g B : ℝ → ℝ}
    (hg : Continuous g) (hB : IntervalIntegrable B volume a b)
    (hgB : ∀ s ∈ Icc s₀ s₁, g s ≤ B (β s)) :
    ∫ s, deriv (fun σ ↦ (β σ : ℝ)) s * g s ≤ ∫ t in a..b, B t := by
  -- `β` cannot sit at both `a` and `b`, so the two cutoff times are ordered.
  have hs : s₀ ≤ s₁ := by
    by_contra hs
    exact (Fact.out : a < b).ne ((hβ₀ s₀ le_rfl).symm.trans (hβ₁ s₀ (le_of_not_ge hs)))
  have h := intervalIntegral_deriv_coe_mul_le_intervalIntegral hβ hβm hg hs
    (by rwa [hβ₀ s₀ le_rfl, hβ₁ s₁ le_rfl]) hgB
  rwa [hβ₀ s₀ le_rfl, hβ₁ s₁ le_rfl,
    ← integral_deriv_coe_mul_eq_intervalIntegral hs hβ₀ hβ₁] at h

end TauCeti
