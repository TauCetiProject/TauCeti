/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import TauCeti.Analysis.Complex.Radial.Poisson
import TauCeti.Analysis.Complex.VerticalStrip.BoundaryLimit
import TauCeti.Analysis.Complex.VerticalStrip.Inverse
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.CircleAverage

/-!
# The Poisson representation of bounded holomorphic functions on the strip

Let `f` be a function on the closed strip `0 ≤ re z ≤ 1` with values in a complex Banach space,
bounded, continuous, and holomorphic on the open strip. Its value at a point `z = u + v i` of the
open strip is recovered from its values on the two boundary lines:

`f z = ∫ P(u, t - v) f (t i) dt + ∫ P(1 - u, t - v) f (1 + t i) dt`,

where `P = TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`
(`TauCeti.Complex.HadamardThreeLines.eq_stripPoisson_integrals`). The two densities are those of
the harmonic measure of the strip seen from `z`, of masses `1 - u` and `u`, so this is the strip
form of the Poisson integral formula. It writes values of strip functions, such as those defining
the complex interpolation method, as averages of their boundary values.

## The argument

For a point `θ` of the real segment, the coordinate
`TauCeti.Complex.HadamardThreeLines.diskToStrip θ` identifies the open unit disc with the open
strip, sending `0` to `θ`, and pulls `f` back to a bounded holomorphic function on the disc. At
every point of the unit circle other than the two images of the ends of the strip, the pullback
is continuous from inside the disc
(`UpperHalfPlane.tendsto_log_discCoordinateHomeomorph_symm_div_pi_mul_I`), so the mean value
property holds for it despite the two exceptional points
(`TauCeti.circleAverage_of_continuousWithinAt_off_countable`). The circle average is a sum of
strip Poisson integrals of the boundary values
(`TauCeti.Complex.HadamardThreeLines.circleAverage_eq_stripPoisson_integrals`). A vertical
translation moves `θ` to an arbitrary point of the open strip.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3, pp. 93–94.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.9, p. 544.
-/

public section

open Bornology Complex Complex.HadamardThreeLines Filter Metric MeasureTheory Set Topology
open scoped ComplexConjugate Real

namespace TauCeti.Complex.HadamardThreeLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- The pullback of a function continuous on the closed strip under `diskToStrip θ` is continuous
from inside the unit disc at every point of the unit circle other than `1` and
`exp (2 π i θ)`, the images of the two ends of the strip. -/
private theorem continuousWithinAt_comp_diskToStrip {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hf : ContinuousOn f (verticalClosedStrip 0 1)) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (hw₁ : w ≠ 1) (hw₀ : w ≠ exp (π * I * θ) / conj (exp (π * I * θ))) :
    ContinuousWithinAt (f ∘ diskToStrip θ) (ball 0 1) w := by
  let a : UpperHalfPlane := ⟨exp (π * I * θ), exp_pi_mul_I_mul_ofReal_im_pos hθ⟩
  have ha : (a : ℂ) = exp (π * I * θ) := UpperHalfPlane.coe_mk _ _
  have hcoord : diskToStrip θ = fun v ↦ log (((a : ℂ) - conj (a : ℂ) * v) / (1 - v)) / (π * I) :=
    funext fun v ↦ by rw [ha, diskToStrip_def]
  rw [← ha] at hw₀
  have hlim := a.tendsto_log_discCoordinateHomeomorph_symm_div_pi_mul_I hw₁ hw₀
  rw [← hcoord, ← congrFun hcoord w] at hlim
  -- The boundary value `diskToStrip θ w` is a limit of points of the open strip.
  have hmem : diskToStrip θ w ∈ verticalClosedStrip 0 1 := by
    have : (𝓝[ball (0 : ℂ) 1] w).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball 0 one_ne_zero]
      exact sphere_subset_closedBall hw
    exact closure_verticalStrip_subset 0 1
      (mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 hlim).1 (tendsto_nhdsWithin_iff.1 hlim).2)
  have h := a.continuousWithinAt_comp_log_discCoordinateHomeomorph_symm_div_pi_mul_I
    (f := f) (w := w) ?_ hw₁ hw₀
  · rw [hcoord]
    exact h
  · rw [← congrFun hcoord w]
    exact (hf.continuousWithinAt hmem).mono (verticalStrip_subset_verticalClosedStrip 0 1)

/-- The Poisson representation at a point `θ` of the real segment. -/
private theorem eq_stripPoisson_integrals_ofReal
    (hf : DiffContOnCl ℂ f (verticalStrip 0 1)) {S : ℝ}
    (hS : ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ S) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    f θ = (∫ t : ℝ, stripPoissonKernel θ t • f (t * I)) +
      ∫ t : ℝ, stripPoissonKernel (1 - θ) t • f (1 + t * I) := by
  have hcl : ContinuousOn f (verticalClosedStrip 0 1) :=
    closure_verticalStrip zero_lt_one ▸ hf.continuousOn
  have hmaps : MapsTo (diskToStrip θ) (ball 0 1) (verticalStrip 0 1) :=
    fun w hw ↦ diskToStrip_mem_verticalStrip hθ hw
  have hd : DifferentiableOn ℂ (f ∘ diskToStrip θ) (ball 0 1) :=
    hf.differentiableOn.comp (differentiableOn_diskToStrip hθ) hmaps
  have hb : ∀ w ∈ ball (0 : ℂ) 1, ‖(f ∘ diskToStrip θ) w‖ ≤ S :=
    fun w hw ↦ hS _ (verticalStrip_subset_verticalClosedStrip 0 1 (hmaps hw))
  have hs : ({1, exp (π * I * θ) / conj (exp (π * I * θ))} : Set ℂ).Countable :=
    (toFinite _).countable
  have hcont : ∀ w ∈ sphere (0 : ℂ) 1 \ {1, exp (π * I * θ) / conj (exp (π * I * θ))},
      ContinuousWithinAt (f ∘ diskToStrip θ) (ball 0 1) w := by
    rintro w ⟨hw, hw'⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw'
    exact continuousWithinAt_comp_diskToStrip hθ hcl hw hw'.1 hw'.2
  have hint : CircleIntegrable (f ∘ diskToStrip θ) 0 1 :=
    circleIntegrable_of_tendsto_circleMap one_pos hd.continuousOn hb
      (ae_tendsto_circleMap_of_continuousWithinAt_off_countable one_pos hs hcont)
  have hmean := circleAverage_of_continuousWithinAt_off_countable zero_le_one hd hb hs hcont
  rw [Function.comp_apply, diskToStrip_zero hθ] at hmean
  rw [← hmean, circleAverage_eq_stripPoisson_integrals hθ hint]
  congr 1 <;> refine integral_congr_ae (.of_forall fun t ↦ ?_) <;> dsimp only <;>
    rw [Function.comp_apply, diskToStrip_stripToDisk hθ (by simp)]

/-- **Poisson representation on the strip.** Let `f` be bounded on the closed strip
`0 ≤ re z ≤ 1`, holomorphic on the open strip and continuous on its closure. At a point `z` of the
open strip, `f z` is the sum of the integrals of the boundary values `f (t i)` and `f (1 + t i)`
against the harmonic measure densities `P(re z, t - im z)` and `P(1 - re z, t - im z)`, where
`P` is `stripPoissonKernel`. -/
theorem eq_stripPoisson_integrals (hf : DiffContOnCl ℂ f (verticalStrip 0 1))
    (hb : IsBounded (f '' verticalClosedStrip 0 1)) {z : ℂ} (hz : z.re ∈ Ioo 0 1) :
    f z = (∫ t : ℝ, stripPoissonKernel z.re (t - z.im) • f (t * I)) +
      ∫ t : ℝ, stripPoissonKernel (1 - z.re) (t - z.im) • f (1 + t * I) := by
  obtain ⟨S, hS⟩ := isBounded_iff_forall_norm_le.1 hb
  -- Translate `z` vertically to the real point `re z`.
  set g : ℂ → E := fun w ↦ f (w + z.im * I) with hg
  have hmaps : MapsTo (fun w : ℂ ↦ w + z.im * I) (verticalStrip 0 1) (verticalStrip 0 1) :=
    fun w hw ↦ by simpa using hw
  have hgd : DiffContOnCl ℂ g (verticalStrip 0 1) :=
    hf.comp (Differentiable.diffContOnCl (by fun_prop)) hmaps
  have hgS : ∀ w ∈ verticalClosedStrip 0 1, ‖g w‖ ≤ S :=
    fun w hw ↦ hS _ (mem_image_of_mem f (by simpa using hw))
  have h := eq_stripPoisson_integrals_ofReal hgd hgS hz
  simp only [hg, re_add_im] at h
  rw [h, ← integral_sub_right_eq_self (fun t ↦ stripPoissonKernel z.re t • f (t * I + z.im * I))
    z.im, ← integral_sub_right_eq_self
      (fun t ↦ stripPoissonKernel (1 - z.re) t • f (1 + t * I + z.im * I)) z.im]
  congr 1 <;> refine integral_congr_ae (.of_forall fun t ↦ ?_) <;> dsimp only <;>
    congr 2 <;> push_cast <;> ring

end TauCeti.Complex.HadamardThreeLines
