/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Weak
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.OffBall
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Complex.Wirtinger.Green
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weak `\bar∂` of functions glued across a circle

A function on the plane that is `C¹` on a closed disc and `C¹` off it, with the two pieces
agreeing on the boundary circle, is continuous but in general not differentiable on the circle.
Its distributional `\bar∂`-derivative is nevertheless the piecewise classical one: the jump of a
function across a curve is what produces a measure on the curve in the distributional derivative,
and a continuous function has no jump. This is how explicit piecewise solutions of `\bar∂u = ν`
are recognized as weak solutions, for instance `\bar z` on the unit disc glued to `1 / z` off it,
which solves `\bar∂u = 1` on the disc and `\bar∂u = 0` off it.

The proof is Green's formula on the disc,
`∫_{|z - c| < r} \bar∂(φ h) dA = (2 i)⁻¹ ∮_{|z - c| = r} φ h dz`
(`TauCeti.integral_ball_conjWirtingerDeriv_eq_circleIntegral`), applied to a test function `φ`.
For a piece `h` vanishing on the circle the boundary term is zero, which gives the extension of `h`
by zero (`TauCeti.hasWeakConjWirtingerDerivOn_indicator_closedBall`). The general case reduces to
this one: a bump function turns the outer piece into a function `G` that is `C¹` on the whole
plane, and the glued function is `G` plus the extension by zero of the inner piece minus `G`.

## Main results

* `TauCeti.hasWeakConjWirtingerDerivOn_indicator_closedBall`: the extension by zero of a function
  `C¹` near a closed disc and vanishing on its boundary circle has, as weak `\bar∂`-derivative,
  the extension by zero of its classical one.
* `TauCeti.hasWeakConjWirtingerDerivOn_piecewise_closedBall`: a function equal to `g₁` on a closed
  disc and to `g₂` off it, where `g₁` is `C¹` on the closed disc, `g₂` is `C¹` off the open disc
  and `g₁ = g₂` on the boundary circle, has the piecewise classical weak `\bar∂`-derivative.
-/

public section

open Complex Metric MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Extension by zero across a circle.** Let `h` be real `C¹` near the closed disc
`|z - c| ≤ r` and vanish on its boundary circle. Then the extension of `h` by zero outside the
closed disc solves `\bar∂u = \bar∂h` on the disc and `\bar∂u = 0` off it weakly, on every open
subset of the plane. -/
theorem hasWeakConjWirtingerDerivOn_indicator_closedBall {h : ℂ → E} {c : ℂ} {r : ℝ}
    (hh : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 h z) (h0 : ∀ z ∈ sphere c r, h z = 0)
    (Ω : Opens ℂ) :
    HasWeakConjWirtingerDerivOn volume Ω ((closedBall c r).indicator h)
      ((closedBall c r).indicator fun z ↦ conjWirtingerDeriv h z 1) := by
  -- extensions by zero of functions continuous on the closed disc are locally integrable
  have hloc {f : ℂ → E} (hf : ∀ z ∈ closedBall c r, ContinuousAt f z) :
      LocallyIntegrableOn ((closedBall c r).indicator f) Ω :=
    (((continuousOn_of_forall_continuousAt hf).integrableOn_compact (isCompact_closedBall c r)
      ).integrable_indicator measurableSet_closedBall).locallyIntegrable.locallyIntegrableOn _
  have hu := hloc fun z hz ↦ (hh z hz).continuousAt
  have hg := hloc fun z hz ↦ ((hh z hz).conjWirtingerDeriv_apply (m := 0) (by simp) 1).continuousAt
  refine hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hu, hg, fun φ ↦ ?_⟩
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  set ψ : ℂ → ℂ := fun z ↦ ((φ : ℂ → ℝ) z : ℂ)
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hψ : ContDiff ℝ 1 ψ := ofRealCLM.contDiff.comp hφ
  -- the product rule `\bar∂(φ h) = φ \bar∂h + 2⁻¹ (∂ₛφ + i ∂ₜφ) h` on the closed disc
  have hprod : (closedBall c r).indicator (fun z ↦ conjWirtingerDeriv (fun y ↦ ψ y • h y) z 1) =
      fun z ↦ (φ : ℂ → ℝ) z • (closedBall c r).indicator (fun z ↦ conjWirtingerDeriv h z 1) z +
        (2 : ℂ)⁻¹ • (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (closedBall c r).indicator h z +
          I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • (closedBall c r).indicator h z)) := by
    funext z
    by_cases hz : z ∈ closedBall c r
    · simp only [indicator_of_mem hz, ← Complex.coe_smul]
      rw [conjWirtingerDeriv_smul_apply (hψ.differentiable one_ne_zero z)
        ((hh z hz).differentiableAt one_ne_zero),
        conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv (hφ.differentiable one_ne_zero z)]
      simp only [smul_eq_mul, mul_one, ψ]
      module
    · simp [indicator_of_notMem hz]
  -- Green's formula: the boundary term vanishes because `h` does on the circle
  have hstokes : ∫ z, (closedBall c r).indicator
      (fun z ↦ conjWirtingerDeriv (fun y ↦ ψ y • h y) z 1) z = 0 := by
    rw [integral_indicator measurableSet_closedBall,
      setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball c r),
      integral_ball_conjWirtingerDeriv_eq_circleIntegral (h := fun y ↦ ψ y • h y) hr fun z hz ↦
        hψ.contDiffAt.smul (hh z hz),
      circleIntegral.integral_congr hr (g := fun _ ↦ (0 : E)) fun z hz ↦ by simp [h0 z hz]]
    simp [circleIntegral]
  have h1 : Integrable fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (closedBall c r).indicator h z :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ 1
  have hI : Integrable fun z ↦
      I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • (closedBall c r).indicator h z) :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn hu φ I).smul I
  have h12 : Integrable fun z ↦ (2 : ℂ)⁻¹ • (lineDeriv ℝ (φ : ℂ → ℝ) z 1 •
      (closedBall c r).indicator h z +
        I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • (closedBall c r).indicator h z)) :=
    (h1.add hI).smul _
  have hφg := φ.integrable_smul hg
  rw [hprod, integral_add hφg h12, integral_smul, integral_add h1 hI, integral_smul] at hstokes
  linear_combination (norm := module) (2 : ℂ) • hstokes

/-- **Gluing across a circle.** Let `g₁` be real `C¹` at every point of the closed disc
`|z - c| ≤ r`, let `g₂` be real `C¹` at every point off the open disc `|z - c| < r`, and let
`g₁ = g₂` on the circle `|z - c| = r`. Then the function equal to `g₁` on the closed disc and to
`g₂` off it solves, weakly on every open subset of the plane, `\bar∂u = \bar∂g₁` on the disc and
`\bar∂u = \bar∂g₂` off it. -/
theorem hasWeakConjWirtingerDerivOn_piecewise_closedBall {g₁ g₂ : ℂ → E} {c : ℂ} {r : ℝ}
    [∀ z, Decidable (z ∈ closedBall c r)] (h₁ : ∀ z ∈ closedBall c r, ContDiffAt ℝ 1 g₁ z)
    (h₂ : ∀ z ∉ ball c r, ContDiffAt ℝ 1 g₂ z) (heq : ∀ z ∈ sphere c r, g₁ z = g₂ z)
    (Ω : Opens ℂ) :
    HasWeakConjWirtingerDerivOn volume Ω ((closedBall c r).piecewise g₁ g₂)
      ((closedBall c r).piecewise (fun z ↦ conjWirtingerDeriv g₁ z 1)
        fun z ↦ conjWirtingerDeriv g₂ z 1) := by
  -- the points where `g₂` is not `C¹` form a closed subset of the open disc, so they lie in a
  -- smaller open disc
  have hclosed : IsClosed {z | ¬ContDiffAt ℝ 1 g₂ z} :=
    isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun z hz ↦
      ((not_not.1 hz).eventually (by simp)).mono fun y hy ↦ not_not.2 hy
  obtain ⟨r', hr', hr'B⟩ := exists_lt_subset_ball hclosed fun z hz ↦ by_contra fun h ↦ hz (h₂ z h)
  -- `G` is `C¹` on the whole plane and equal to `g₂` off the open disc of radius `r`
  obtain ⟨G, hG, hGg₂⟩ := exists_contDiff_eqOn_compl_ball (n := 1) hr' fun z hz ↦
    not_not.1 fun h ↦ hz (ball_subset_closedBall (hr'B h))
  -- the glued function is `G` plus the extension by zero of `g₁ - G`
  have hsplit : (closedBall c r).piecewise g₁ g₂ = G + (closedBall c r).indicator (g₁ - G) := by
    funext z
    by_cases hz : z ∈ closedBall c r
    · simp [piecewise_eq_of_mem _ _ _ hz, indicator_of_mem hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz, Pi.add_apply, indicator_of_notMem hz, add_zero,
        hGg₂ fun h ↦ hz (ball_subset_closedBall h)]
  have hind := hasWeakConjWirtingerDerivOn_indicator_closedBall (h := g₁ - G)
    (fun z hz ↦ (h₁ z hz).sub hG.contDiffAt)
    (fun z hz ↦ by
      rw [Pi.sub_apply, hGg₂ (by simpa [mem_sphere] using (mem_sphere.1 hz).ge), heq z hz,
        sub_self]) Ω
  have hsum := (hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) (Ω := Ω)
    hG.contDiffOn).add hind
  rw [← hsplit] at hsum
  refine hsum.congr_ae_deriv (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ closedBall c r
  · rw [Pi.add_apply, indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz,
      conjWirtingerDeriv_sub ((h₁ z hz).differentiableAt one_ne_zero)
        (hG.differentiable one_ne_zero z)]
    simp
  · rw [Pi.add_apply, indicator_of_notMem hz, add_zero, piecewise_eq_of_notMem _ _ _ hz]
    -- off the closed disc, `G` agrees with `g₂` near `z`
    have hev : G =ᶠ[nhds z] g₂ := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      exact hGg₂ fun h ↦ hy (ball_subset_closedBall h)
    rw [hev.conjWirtingerDeriv_eq]

end TauCeti
