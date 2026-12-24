/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.Calculus.EulerDeriv.Second
public import Mathlib.NumberTheory.ModularForms.Derivative
import TauCeti.Analysis.Calculus.Deriv.Second
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.HeatEquation

/-!
# Normalized derivatives of raw cusp functions

At nonnegative cusp width, the Euler derivative agrees with the native normalized
upper-half-plane derivative multiplied by the width. The basic cusp-function API
remains independent of the normalized derivative and its modular-form notation.

The first and iterated Euler formulas at `q = 𝕢 h τ` describe the cusp-coordinate
chain rule. At width two, `eulerDeriv_cuspFunction_qParam_two` identifies the
Euler derivative with `nomeDeriv` on any differentiable representative of the germ.

The first-order Serre cusp formulas `TauCeti.serreEuler`, `TauCeti.serreEuler_apply`,
`TauCeti.UpperHalfPlane.cuspFunction_serreDerivative`, and
`TauCeti.serreEuler_eventuallyEq_cuspFunction_serreDerivative` express the native
Serre step and its analytic germ in this same cusp coordinate.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti

open Complex Filter Function Real

variable {h : ℝ}

/-- **The Euler operator on a cusp function.** If `f` is `h`-periodic and agrees near `τ` with a
function `g` differentiable at `τ`, then `q d/dq` applied to the cusp function of `f` at
`q = 𝕢 h τ` is `h / (2 π i)` times `g′(τ)`. -/
theorem UpperHalfPlane.eulerDeriv_cuspFunction_qParam (hh : h ≠ 0) (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) (hg : DifferentiableAt ℂ g τ) :
    eulerDeriv (cuspFunction h f) (Function.Periodic.qParam h τ) =
      h / (2 * Real.pi * Complex.I) * deriv g τ := by
  simp only [eulerDeriv_def, smul_eq_mul]
  have hc : HasDerivAt (cuspFunction h f) (deriv (cuspFunction h f) (Function.Periodic.qParam h τ))
      (Function.Periodic.qParam h τ) :=
    (Function.Periodic.differentiableAt_cuspFunction hh hfper
      (hg.congr_of_eventuallyEq hfg)).hasDerivAt
  have heq : cuspFunction h f ∘ Function.Periodic.qParam h = f ∘ ofComplex := by
    funext z
    exact Function.Periodic.eq_cuspFunction hh hfper z
  -- the chain rule through `q = 𝕢 h τ`, whose derivative is `(2 π i / h) q`
  have hd := (hc.comp τ (Periodic.hasDerivAt_qParam h τ)).deriv
  rw [heq, hfg.deriv_eq] at hd
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hd]
  field_simp

/-- **The iterated Euler operator in the local parameter.** If `G` is analytic at `q = 𝕢 h τ`
and `G ∘ 𝕢 h` agrees near `τ` with `g`, then `(q d/dq)²` applied to `G` at `q` is
`(h / (2 π i)) ²` times `g′′(τ)`. -/
theorem Periodic.eulerDeriv_eulerDeriv_of_comp_qParam_eventuallyEq (hh : h ≠ 0) {G g : ℂ → ℂ}
    {τ : ℂ} (hG : AnalyticAt ℂ G (Function.Periodic.qParam h τ))
    (heq : G ∘ Function.Periodic.qParam h =ᶠ[𝓝 τ] g) :
    eulerDeriv (eulerDeriv G) (Function.Periodic.qParam h τ) =
      (h / (2 * Real.pi * Complex.I)) ^ 2 * deriv (deriv g) τ := by
  simp only [eulerDeriv_def, smul_eq_mul]
  -- `Q = 𝕢 h` satisfies `Q′ = c Q` with `c = 2 π i / h`
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = 2 * Real.pi * Complex.I / h := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ → ℂ, Q = Function.Periodic.qParam h := ⟨_, rfl⟩
  rw [← hQdef] at hG heq ⊢
  have hQ (z : ℂ) : HasDerivAt Q (c * Q z) z := by
    rw [hQdef, hc]
    exact (Periodic.hasDerivAt_qParam h z).congr_deriv (mul_comm _ _)
  have hGan : ∀ᶠ z in 𝓝 τ, AnalyticAt ℂ G (Q z) :=
    (hQ τ).continuousAt.eventually hG.eventually_analyticAt
  have hderivQ : deriv Q = fun z ↦ c * Q z := funext fun z ↦ (hQ z).deriv
  have hQ' : DifferentiableAt ℂ (deriv Q) τ := by
    rw [hderivQ]
    exact (hQ τ).differentiableAt.const_mul c
  have hQsecond : deriv (deriv Q) τ = c * (c * Q τ) := by
    rw [hderivQ]
    exact ((hQ τ).const_mul c).deriv
  have hsecond : deriv (deriv g) τ =
      (c * Q τ) ^ 2 * deriv (deriv G) (Q τ) + c * (c * Q τ) * deriv G (Q τ) := by
    rw [← heq.deriv.deriv_eq]
    change deriv (deriv fun w ↦ G (Q w)) τ = _
    have hchain := hasDerivAt_deriv_comp
      (F := G) (z := τ) (.of_forall fun z ↦ (hQ z).differentiableAt)
      (hGan.mono fun _ hz ↦ hz.differentiableAt) hQ' hG.deriv.differentiableAt
    simpa only [Function.comp_apply, (hQ τ).deriv, hQsecond, one_smul, mul_smul,
      smul_eq_mul, mul_assoc] using hchain.deriv
  -- the Euler operator `z d/dz` applied to `G′`
  have hθ := deriv_eulerDeriv hG.deriv.differentiableAt
  simp only [eulerDeriv_def, smul_eq_mul] at hθ
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hθ, hsecond, hc]
  field_simp
  ring

end TauCeti

namespace TauCeti.UpperHalfPlane

open Complex Filter Function Real

open Derivative in
/-- At nonnegative width, the Euler derivative of a cusp pullback is the native
normalized derivative at the logarithmic lift, multiplied by the cusp width. -/
theorem eulerDeriv_cuspFunction {h : ℝ} (hh : 0 ≤ h) {F : ℍ → ℂ} {q : ℂ}
    (hF : 0 < h → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    TauCeti.eulerDeriv ((UpperHalfPlane.cuspFunction h) F) q =
      (h : ℂ) * D F (UpperHalfPlane.ofComplex
      ((Function.Periodic.invQParam h) q)) := by
  rcases hh.eq_or_lt with rfl | hpos
  · have hcusp := TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane hF hq hq1
    have hd := hcusp.deriv
    simp only [Complex.ofReal_zero, zero_div, zero_mul, mul_zero] at hd
    rw [TauCeti.eulerDeriv_apply, smul_eq_mul, hd, mul_zero, Complex.ofReal_zero, zero_mul]
  · have hF := hF hpos
    have hq0 : q ≠ 0 := slitPlane_ne_zero hq
    have him : 0 < ((Function.Periodic.invQParam h) q).im := by
      exact Function.Periodic.im_invQParam_pos_of_norm_lt_one hpos hq1 hq0
    have hcusp := TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane
      (fun _ ↦ hF) hq hq1
    rw [TauCeti.eulerDeriv_apply, smul_eq_mul, hcusp.deriv, normalizedDerivOfComplex]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    field_simp [hq0, Complex.two_pi_I_ne_zero]


/-- At width two, the Euler derivative of a periodic cusp function is the nome derivative
of any differentiable function representing its local germ. -/
theorem eulerDeriv_cuspFunction_qParam_two (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 2) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) (hg : DifferentiableAt ℂ g τ) :
    TauCeti.eulerDeriv (cuspFunction 2 f) (Function.Periodic.qParam 2 τ) = nomeDeriv g τ := by
  rw [eulerDeriv_cuspFunction_qParam (h := (2 : ℝ)) (by norm_num) f hfper hfg hg, nomeDeriv_def]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  norm_num
  field_simp
  simp [Complex.I_sq]


end TauCeti.UpperHalfPlane

/-! ## Serre derivatives in a cusp coordinate -/

open Complex Filter Function Real UpperHalfPlane Derivative
open scoped Topology Manifold

namespace TauCeti

/-- The Serre derivative written in a cusp coordinate with Eisenstein series `e`. -/
def serreEuler (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  TauCeti.eulerDeriv y q - k / 12 * e q * y q


/-- The Serre derivative in the Euler coordinate evaluated at a point. -/
theorem serreEuler_apply (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler k e y q = TauCeti.eulerDeriv y q - k / 12 * e q * y q := (rfl)


namespace UpperHalfPlane

/-- A native Serre derivative pulls back to its Euler-coordinate expression. -/
theorem cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q = serreEuler k
      (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction 1) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0, serreEuler,
    TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction one_pos.le (fun _ ↦ hF) hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0]
  simp only [serreDerivative, div_eq_mul_inv, Complex.ofReal_one, one_mul]

end UpperHalfPlane

/-- Near a point of the slit unit disc, `serreEuler k` applied to the width-one cusp function
of `F` agrees as a germ with the width-one cusp function of `serreDerivative k F`. -/
theorem serreEuler_eventuallyEq_cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction
      1) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) := by
  have hinv := TauCeti.Periodic.analyticAt_invQParam (h := 1) hq
  filter_upwards [hinv.differentiableAt.continuousAt.tendsto.eventually
      hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hq,
    continuous_norm.continuousAt.eventually_lt continuousAt_const hq1]
    with z hFz hz hz1
  exact (TauCeti.UpperHalfPlane.cuspFunction_serreDerivative k
    ((TauCeti.UpperHalfPlane.mdifferentiableAt_ofComplex_invQParam_iff one_pos
      (slitPlane_ne_zero hz) (by simpa using hz1)).mpr hFz.differentiableAt)
    hz (by simpa using hz1)).symm

end TauCeti
