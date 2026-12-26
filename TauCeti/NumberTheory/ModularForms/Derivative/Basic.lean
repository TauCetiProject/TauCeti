/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
import TauCeti.Analysis.Complex.Periodic.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate

/-!
# The normalized derivative in a cusp coordinate

At any positive width, the Euler derivative of the canonical cusp function is the width
times the normalized complex derivative. The file also shows that the normalized and Serre
derivatives preserve analytic germs at positive lifts. Local holomorphy also propagates to
every changing-weight Serre iterate. The file gives the chain-rule derivative
of the canonical cusp function, and the additivity of the normalized derivative over finite sums
of holomorphic functions.
-/

public section
noncomputable section
open UpperHalfPlane ModularForm Derivative Complex Filter
open scoped Manifold Topology
namespace TauCeti.SerreDerivative

/-- At a positive lift, the normalized derivative preserves an analytic germ. -/
theorem analyticAt_normalizedDerivOfComplex_comp_ofComplex {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ ofComplex) z) :
    AnalyticAt ℂ (normalizedDerivOfComplex F ∘ ofComplex) z := by
  have hD : AnalyticAt ℂ (fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
      deriv (F ∘ ofComplex) w) z := analyticAt_const.mul hF.deriv
  apply hD.congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp only [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]

/-- At a positive lift, a Serre derivative of any complex weight preserves an analytic germ. -/
theorem analyticAt_serreDerivative_comp_ofComplex (k : ℂ) {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ ofComplex) z) :
    AnalyticAt ℂ (serreDerivative k F ∘ ofComplex) z := by
  have hD := analyticAt_normalizedDerivOfComplex_comp_ofComplex hz hF
  have hE := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex E2_mdifferentiable hz
  have hA : AnalyticAt ℂ (fun w ↦ (normalizedDerivOfComplex F ∘ ofComplex) w -
      (k * 12⁻¹) * (EisensteinSeries.E2 ∘ ofComplex) w * (F ∘ ofComplex) w) z :=
    hD.sub ((analyticAt_const.mul hE).mul hF)
  convert hA using 1
  ext w
  simp only [Function.comp_apply, serreDerivative_apply]

/-- Local holomorphy of `f ∘ ofComplex` propagates to every Serre iterate
`serreIter k j f`, each on a possibly smaller neighbourhood. -/
theorem eventually_differentiableAt_serreIter_comp_ofComplex
    (k : ℤ) {f : ℍ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (h0 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (f ∘ ofComplex) w) :
    ∀ j, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (serreIter k j f ∘ ofComplex) w := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
      rw [TauCeti.serreIter_succ]
      exact Complex.analyticAt_iff_eventually_differentiableAt.mp
        (TauCeti.SerreDerivative.analyticAt_serreDerivative_comp_ofComplex _ hz
          (Complex.analyticAt_iff_eventually_differentiableAt.mpr ih))

end TauCeti.SerreDerivative

namespace TauCeti.UpperHalfPlane

/-- Differentiate a holomorphic function along a positive-width logarithmic cusp coordinate. -/
theorem hasDerivAt_cuspFunction (w : ℝ) (hw : 0 < w) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam w q)))
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    HasDerivAt (_root_.UpperHalfPlane.cuspFunction w F)
      (deriv (F ∘ _root_.UpperHalfPlane.ofComplex) (Function.Periodic.invQParam w q) *
        ((w : ℂ) / (2 * Real.pi * Complex.I) * q⁻¹)) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hw hq1 hq0
  have hdiff := _root_.UpperHalfPlane.mdifferentiableAt_iff.mp
    hF
  rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos him] at hdiff
  apply (hdiff.hasDerivAt.comp q (hasDerivAt_invQParam w hq)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq0] with z hz0
  exact TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz0 F



/-- The Euler derivative at positive width is the width times the normalized derivative. -/
theorem mul_deriv_cuspFunction_eq_width_mul_normalizedDerivOfComplex
    (w : ℝ) (hw : 0 < w) {F : ℍ → ℂ}
    {q : ℂ} (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam w q)))
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    q * deriv (_root_.UpperHalfPlane.cuspFunction w F) q =
      (w : ℂ) * Derivative.normalizedDerivOfComplex F
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam w q)) := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hw hq1 hq0
  rw [(hasDerivAt_cuspFunction w hw hF hq hq1).deriv,
    Derivative.normalizedDerivOfComplex,
    _root_.UpperHalfPlane.ofComplex_apply_of_im_pos him]
  field_simp [hq0, Complex.two_pi_I_ne_zero]

/-- The normalized derivative of a finite sum of holomorphic functions is the sum of their
normalized derivatives. -/
@[simp]
theorem normalizedDerivOfComplex_sum {ι : Type*} (s : Finset ι) {G : ι → ℍ → ℂ}
    (hG : ∀ i ∈ s, MDiff (G i)) :
    Derivative.normalizedDerivOfComplex (∑ i ∈ s, G i) =
      ∑ i ∈ s, Derivative.normalizedDerivOfComplex (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Derivative.normalizedDerivOfComplex_const 0
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hG
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Derivative.normalizedDerivOfComplex_add _ _ hG.1 (MDifferentiable.sum hG.2), ih hG.2]

end TauCeti.UpperHalfPlane

namespace TauCeti

open Complex Filter Topology UpperHalfPlane

/-- The canonical logarithmic covering coordinate of the upper half-plane. -/
def cuspLogCoordinate (τ : ℍ) : ℂ := 2 * Real.pi * I * (τ : ℂ)

/-- Evaluation of the width-one logarithmic cusp coordinate. -/
theorem cuspLogCoordinate_apply (τ : ℍ) :
    cuspLogCoordinate τ = 2 * Real.pi * I * (τ : ℂ) := by
  simp only [cuspLogCoordinate]

@[simp]
theorem exp_cuspLogCoordinate (τ : ℍ) :
    Complex.exp (cuspLogCoordinate τ) = Function.Periodic.qParam 1 τ := by
  simp [cuspLogCoordinate, Function.Periodic.qParam]

end TauCeti

namespace DifferentiableAt

/-- Mathlib's normalized derivative becomes the Euler derivative after the width-one cusp
coordinate change. -/
theorem normalizedDerivOfComplex_comp_qParam {f : ℂ → ℂ} {τ : ℍ}
    (hf : DifferentiableAt ℂ f (Function.Periodic.qParam 1 τ)) :
    Derivative.normalizedDerivOfComplex
        (fun z : ℍ ↦ f (Function.Periodic.qParam 1 z)) τ =
      Function.Periodic.qParam 1 τ * deriv f (Function.Periodic.qParam 1 τ) := by
  have hlocal :
      ((fun z : ℍ ↦ f (Function.Periodic.qParam 1 z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        f ∘ Function.Periodic.qParam 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [Function.Periodic.qParam, ofComplex_apply_of_im_pos hz]
  have hq := TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
  rw [Derivative.normalizedDerivOfComplex, hlocal.deriv_eq,
    (hf.hasDerivAt.comp (τ : ℂ) hq).deriv]
  field_simp
  simp

/-- In the canonical logarithmic coordinate, Mathlib's normalized derivative is the ordinary
complex derivative. -/
theorem normalizedDerivOfComplex_comp_cuspLogCoordinate {g : ℂ → ℂ} {τ : ℍ}
    (hg : DifferentiableAt ℂ g (TauCeti.cuspLogCoordinate τ)) :
    Derivative.normalizedDerivOfComplex (fun z : ℍ ↦ g (TauCeti.cuspLogCoordinate z)) τ =
      deriv g (TauCeti.cuspLogCoordinate τ) := by
  have hlocal : ((fun z : ℍ ↦ g (TauCeti.cuspLogCoordinate z)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      g ∘ fun z : ℂ ↦ 2 * Real.pi * I * z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [TauCeti.cuspLogCoordinate_apply, ofComplex_apply_of_im_pos hz]
  have hc : HasDerivAt (fun z : ℂ ↦ 2 * Real.pi * I * z) (2 * Real.pi * I) τ := by
    convert (hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi * I) using 1 <;> simp
  rw [Derivative.normalizedDerivOfComplex, hlocal.deriv_eq,
    (hg.hasDerivAt.comp (τ : ℂ) hc).deriv]
  field_simp

end DifferentiableAt


end
