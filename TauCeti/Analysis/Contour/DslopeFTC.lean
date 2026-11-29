/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Integrating `(z - c)⁻¹ • g z` through a primitive of `dslope g c`

Let `g : ℂ → E` be continuous on a set `U`, valued in a complete complex normed space. Off `c`,
the integrand `(z - c)⁻¹ • g z` splits as `dslope g c z + (z - c)⁻¹ • g c`: the
removable-singularity quotient `dslope g c` is continuous on `U \ {c}`, and the polar part
`(z - c)⁻¹ • g c` carries the whole singularity. So along a path `γ` in `U`
avoiding `c`, a primitive `H` of `dslope g c` on `U` evaluates the first part as an endpoint
difference, and the integral of `(z - c)⁻¹ • g z` reduces to the integral of `dz / (z - c)`
times `g c`. When `g` is holomorphic on an open star-convex set containing `c`, such a
primitive exists, since `dslope g c` is then holomorphic there too (Mathlib's
`Complex.differentiableOn_dslope`).

Along an arc of `circleMap c R` the integral of `dz / (z - c)` is elementary, the integrand
being constantly `i`, so the integral of `(z - c)⁻¹ • g z` over the arc on `[a, b]` is
`H (circleMap c R b) - H (circleMap c R a) + ((b - a) i) • g c`.

## Main results

* `TauCeti.Contour.integral_smul_inv_sub_smul_eq_of_hasDerivAt_dslope`: along a path `γ` in `U`
  avoiding `c`, differentiable off a countable set with integrable velocity, the integral of
  `(z - c)⁻¹ • g z` is `H (γ b) - H (γ a) + (∫ dz / (z - c)) • g c`.
* `TauCeti.Contour.integral_circleMap_smul_inv_sub_smul_eq_of_hasDerivAt_dslope`: its
  specialization to an arc of `circleMap c R`.
-/

public section

open Complex MeasureTheory Set
open scoped Interval

namespace TauCeti.Contour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {U : Set ℂ} {g H : ℂ → E} {c : ℂ} {a b : ℝ}

/-- **The integral of `(z - c)⁻¹ • g z` through a primitive of `dslope g c`.** Let `g` be
continuous on a set `U` and `H` a primitive of `dslope g c` on `U`. Along a path `γ` in `U`
avoiding `c`, continuous on `[a, b]`, with derivative `γ'` off a countable set and `γ'` interval
integrable, the integral of `(z - c)⁻¹ • g z` is the endpoint difference of `H` plus the integral
of `dz / (z - c)` times `g c`. -/
theorem integral_smul_inv_sub_smul_eq_of_hasDerivAt_dslope {γ γ' : ℝ → ℂ} {P : Set ℝ}
    (hP : P.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hγd : ∀ s ∈ Ioo (min a b) (max a b) \ P, HasDerivAt γ (γ' s) s)
    (hγ' : IntervalIntegrable γ' volume a b) (hg : ContinuousOn g U)
    (hH : ∀ z ∈ U, HasDerivAt H (dslope g c z) z)
    (hγU : ∀ s ∈ [[a, b]], γ s ∈ U) (hγc : ∀ s ∈ [[a, b]], γ s ≠ c) :
    ∫ s in a..b, γ' s • (γ s - c)⁻¹ • g (γ s) =
      H (γ b) - H (γ a) + (∫ s in a..b, γ' s / (γ s - c)) • g c := by
  have hinv : ContinuousOn (fun s ↦ (γ s - c)⁻¹) [[a, b]] :=
    (hγ.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.2 (hγc s hs)
  -- Off `c`, `dslope g c` is continuous wherever `g` is.
  have hd' : ContinuousOn (dslope g c) (U \ {c}) := fun z hz ↦
    (continuousWithinAt_dslope_of_ne hz.2).2 ((hg z hz.1).mono sdiff_subset)
  have hd : ContinuousOn (fun s ↦ dslope g c (γ s)) [[a, b]] :=
    hd'.comp hγ fun s hs ↦ ⟨hγU s hs, hγc s hs⟩
  have hsplit : EqOn (fun s ↦ γ' s • (γ s - c)⁻¹ • g (γ s))
      (fun s ↦ γ' s • dslope g c (γ s) + (γ' s / (γ s - c)) • g c) [[a, b]] := fun s hs ↦ by
    dsimp only
    rw [dslope_of_ne _ (hγc s hs), slope_def_module, div_eq_mul_inv, mul_smul, ← smul_add,
      smul_sub, sub_add_cancel]
  have hi : IntervalIntegrable (fun s ↦ γ' s • dslope g c (γ s)) volume a b :=
    hγ'.smul_continuousOn hd
  have hq : IntervalIntegrable (fun s ↦ γ' s / (γ s - c)) volume a b := by
    simpa only [div_eq_mul_inv] using hγ'.mul_continuousOn hinv
  rw [intervalIntegral.integral_congr hsplit,
    intervalIntegral.integral_add hi (hq.smul_continuousOn continuousOn_const),
    intervalIntegral.integral_smul_const,
    integral_eq_of_hasDerivAt_off_countable (H ∘ γ) _ hP
      (fun s hs ↦ (hH _ (hγU s hs)).continuousAt.comp_continuousWithinAt (hγ s hs))
      (fun s hs ↦ (hH _ (hγU s (Ioo_subset_Icc_self hs.1))).scomp s (hγd s hs)) hi]
  rfl

/-- **The integral of `(z - c)⁻¹ • g z` over an arc of a circle about `c`.** Let `g` be
continuous on a set `U` and `H` a primitive of `dslope g c` on `U`. If `R ≠ 0` and the arc of
`circleMap c R` on `[a, b]` lies in `U`, then the integral of `(z - c)⁻¹ • g z` over the arc,
with the velocity `circleMap 0 R θ * I` of the parametrization, is
`H (circleMap c R b) - H (circleMap c R a) + ((b - a) i) • g c`. -/
theorem integral_circleMap_smul_inv_sub_smul_eq_of_hasDerivAt_dslope {R : ℝ} (hR : R ≠ 0)
    (hg : ContinuousOn g U) (hH : ∀ z ∈ U, HasDerivAt H (dslope g c z) z)
    (hcirc : ∀ θ ∈ [[a, b]], circleMap c R θ ∈ U) :
    ∫ θ in a..b, (circleMap 0 R θ * I) • (circleMap c R θ - c)⁻¹ • g (circleMap c R θ) =
      H (circleMap c R b) - H (circleMap c R a) + ((b - a : ℂ) * I) • g c := by
  have h : EqOn (fun θ ↦ circleMap 0 R θ * I / (circleMap c R θ - c)) (fun _ ↦ I) [[a, b]] :=
    fun θ _ ↦ by simp only [circleMap_sub_center, mul_div_cancel_left₀ _ (circleMap_ne_center hR)]
  have hv : Continuous fun θ ↦ circleMap 0 R θ * I := by fun_prop
  rw [integral_smul_inv_sub_smul_eq_of_hasDerivAt_dslope countable_empty
    (continuous_circleMap c R).continuousOn (fun θ _ ↦ hasDerivAt_circleMap c R θ)
    (hv.intervalIntegrable a b) hg hH hcirc (fun θ _ ↦ circleMap_ne_center hR),
    intervalIntegral.integral_congr h, intervalIntegral.integral_const, real_smul, ofReal_sub]

end TauCeti.Contour
