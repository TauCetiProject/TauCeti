/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Integrals of derivatives along right translations

Let `μ` be an s-finite right-invariant measure on a group `G` and `γ : ℝ → G` a measurable map.
If `F` and `F'` are integrable and, at every `g`, the function `t ↦ F (g * γ t)` has derivative
`F' (g * γ t)`, then `∫ F' dμ = 0`: by the fundamental theorem of calculus and Fubini's theorem,
`∫ F' dμ = ∫ (F (g * γ 1) - F (g * γ 0)) dμ(g)`, which vanishes by right invariance. For
`γ t = exp (t Y)` on a Lie group this says that the integral of a right derivative `R_Y F`
vanishes.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_right`: `∫ F' dμ = 0` for a derivative `F'`
  of `F` along the right translations by `γ t`.

## Provenance

Adapted from `New.integral_eq_zero_of_hasDerivAt_expU` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states it for the one-parameter subgroups `t ↦ exp (t Y)` of `U(diag ε)` and its Haar measure,
with `F'` continuous along them; here `G` is any group with a measurable multiplication, `γ` any
measurable map, and `F'` interval integrable along the curves.
-/

public section

open Set

namespace MeasureTheory

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure G} [SFinite μ] [μ.IsMulRightInvariant]

/-- The integral of a derivative along right translations vanishes: let `γ : ℝ → G` be
measurable, and let `F` and `F'` be integrable for a right-invariant s-finite measure `μ`. If, at
every `g`, the function `t ↦ F (g * γ t)` has derivative `F' (g * γ t)` at every `t` and
`t ↦ F' (g * γ t)` is interval integrable on `[0, 1]`, then `∫ F' dμ = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_mul_right {γ : ℝ → G} (hγ : Measurable γ) {F F' : G → E}
    (hF : Integrable F μ) (hF' : Integrable F' μ)
    (h_deriv : ∀ g t, HasDerivAt (fun s ↦ F (g * γ s)) (F' (g * γ t)) t)
    (h_int : ∀ g, IntervalIntegrable (fun t ↦ F' (g * γ t)) volume 0 1) :
    ∫ g, F' g ∂μ = 0 := by
  -- the fundamental theorem of calculus along each curve `t ↦ g * γ t`
  have h_ftc (g : G) :
      ∫ t in Ioc (0 : ℝ) 1, F' (g * γ t) = F (g * γ 1) - F (g * γ 0) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h_deriv g t) (h_int g)
  -- Fubini's theorem, with `(t, g) ↦ (t, g * γ t)` preserving `volume.restrict (Ioc 0 1) × μ`
  have h_fubini : ∫ g, (∫ t in Ioc (0 : ℝ) 1, F' (g * γ t)) ∂μ =
      ∫ _ in Ioc (0 : ℝ) 1, ∫ g, F' g ∂μ :=
    integral_integral_skew_product (Z := G) (W := ℝ) (μ := μ) (ν := volume.restrict (Ioc 0 1))
      (S := id) (T := fun t g ↦ g * γ t) (MeasurePreserving.id _)
      (.of_forall fun t ↦ map_mul_right_eq_self μ (γ t)) (hF'.comp_snd _)
      (measurable_snd.mul (hγ.comp measurable_fst))
  calc ∫ g, F' g ∂μ = ∫ _ in Ioc (0 : ℝ) 1, ∫ g, F' g ∂μ := by simp
    _ = ∫ g, (F (g * γ 1) - F (g * γ 0)) ∂μ := by simp only [← h_fubini, h_ftc]
    _ = 0 := by
      rw [integral_sub (hF.comp_mul_right _) (hF.comp_mul_right _), integral_mul_right_eq_self,
        integral_mul_right_eq_self, sub_self]

end MeasureTheory
