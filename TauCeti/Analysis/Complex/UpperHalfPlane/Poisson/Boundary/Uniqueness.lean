/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.Radial.Uniqueness
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Cayley

/-!
# Uniqueness for boundary functions of bounded holomorphic functions on the half-plane

If the boundary function `F*` of a bounded holomorphic function `F` on the upper half-plane `ℂ₊`
vanishes on a set of positive measure, then `F` vanishes on `ℂ₊`
(`TauCeti.eqOn_zero_of_upperHalfPlaneBoundaryFun_eq_zero`); more generally, if `F* = c` on a set of
positive measure then `F = c` (`TauCeti.eqOn_const_of_upperHalfPlaneBoundaryFun_eq`).

The proof transports the F. and M. Riesz uniqueness theorem on the disc,
`TauCeti.eqOn_const_ball_of_tendsto_circleMap`, through the Cayley transform. The inverse Cayley
transform `w ↦ i (1 + w) / (1 - w)` maps the radius of the unit disc ending at
`ζ = (x - i) / (x + i)` to an arc ending at `x`, inside every cone at `x` near `x`
(`TauCeti.tendsto_I_mul_one_add_div_one_sub_nontangentialFilter`): along it
`|Re z - x| = |x| (1 - r) / (1 + r) · Im z`. So the radial limits of `F` transported to the disc
are the nontangential limits of `F`. The point `ζ` is `e^{iθ}` for the Cayley angle
`θ = π + 2 arctan x` (`TauCeti.exp_cayleyAngle_mul_I`), and `θ ↦ tan ((θ - π) / 2)` is
differentiable on `(0, 2π)`, so these angles form a set of positive measure when the points `x` do.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II.
* F. Riesz and M. Riesz, *Über die Randwerte einer analytischen Funktion*, Quatrième Congrès des
  Mathématiciens Scandinaves, Stockholm (1916), 27–44.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Metric Set Topology
open scoped Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- **Uniqueness for boundary functions.** If `F` is holomorphic and bounded on `ℂ₊` and its
boundary function `F*` equals `c` almost everywhere on a set `A` of positive measure, then `F` is
the constant `c` on `ℂ₊`. -/
theorem eqOn_const_of_upperHalfPlaneBoundaryFun_eq {F : ℂ → ℂ} {S : ℝ} {A : Set ℝ} {c : ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    (hA : volume A ≠ 0) (hFA : ∀ᵐ x, x ∈ A → upperHalfPlaneBoundaryFun F x = c) :
    EqOn F (fun _ ↦ c) upperHalfPlaneSet := by
  -- the good boundary points of `A`
  set A' := {x ∈ A | ∀ α : ℝ, Tendsto F (nontangentialFilter α x) (𝓝 c)}
  have hA' : volume A' ≠ 0 := by
    have hgood : ∀ᵐ x, x ∈ A → x ∈ A' := by
      filter_upwards [hFA, ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hF hS]
        with x hx hlim hxA
      exact ⟨hxA, fun α ↦ hx hxA ▸ hlim α⟩
    exact fun h0 ↦ hA (measure_mono_null_ae hgood h0)
  -- the corresponding angles
  have hE : volume (cayleyAngle '' A') ≠ 0 := by
    intro h0
    have hsub : A' ⊆ (fun t ↦ Real.tan ((t - π) / 2)) '' (cayleyAngle '' A') :=
      fun x hx ↦ ⟨cayleyAngle x, mem_image_of_mem cayleyAngle hx, by simp [cayleyAngle_def]⟩
    have hdiff : DifferentiableOn ℝ (fun t ↦ Real.tan ((t - π) / 2)) (cayleyAngle '' A') := by
      rintro _ ⟨y, -, rfl⟩
      refine (Real.differentiableAt_tan.2 ?_).comp _ (by fun_prop) |>.differentiableWithinAt
      simpa [cayleyAngle_def] using (Real.cos_arctan_pos y).ne'
    exact hA' (measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff h0))
  -- the transported function on the disc
  set g : ℂ → ℂ := fun w ↦ F (I * (1 + w) / (1 - w))
  have hgS : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ S :=
    fun w hw ↦ hS _ (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)
  have hlim : ∀ t ∈ cayleyAngle '' A', Tendsto (fun r ↦ g (circleMap 0 r t)) (𝓝[<] 1) (𝓝 c) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [g, circleMap_zero, exp_cayleyAngle_mul_I]
    exact (hx.2 1).comp (tendsto_I_mul_one_add_div_one_sub_nontangentialFilter x one_pos)
  have hgc := eqOn_const_ball_of_tendsto_circleMap hF.comp_I_mul_one_add_div_one_sub hgS hE hlim
  intro z hz
  have hzI : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have := hgc (bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)
  simpa [g, I_mul_one_add_sub_I_div_add_I_div_one_sub hzI] using this

/-- **Uniqueness for boundary functions**, the case `c = 0`. If `F` is holomorphic and bounded on
`ℂ₊` and its boundary function `F*` vanishes almost everywhere on a set of positive measure, then
`F ≡ 0` on `ℂ₊`. -/
theorem eqOn_zero_of_upperHalfPlaneBoundaryFun_eq_zero {F : ℂ → ℂ} {S : ℝ} {A : Set ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    (hA : volume A ≠ 0) (hFA : ∀ᵐ x, x ∈ A → upperHalfPlaneBoundaryFun F x = 0) :
    EqOn F 0 upperHalfPlaneSet :=
  eqOn_const_of_upperHalfPlaneBoundaryFun_eq hF hS hA hFA

/-- The boundary function of a bounded holomorphic function that is nonzero somewhere on the
upper half-plane is nonzero almost everywhere. -/
theorem ae_upperHalfPlaneBoundaryFun_ne_zero {F : ℂ → ℂ} {S : ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    (h₀ : ∃ z ∈ upperHalfPlaneSet, F z ≠ 0) : ∀ᵐ x : ℝ, upperHalfPlaneBoundaryFun F x ≠ 0 := by
  rw [ae_iff]
  by_contra h
  have he := eqOn_zero_of_upperHalfPlaneBoundaryFun_eq_zero hF hS h
    (Eventually.of_forall fun x hx ↦ by simpa only [mem_ofPred_eq, not_not] using hx)
  obtain ⟨z, hz, hn⟩ := h₀
  exact hn (he hz)

end TauCeti
