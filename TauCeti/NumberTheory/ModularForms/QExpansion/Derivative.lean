/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.Calculus.EulerDeriv.Second
public import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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

private theorem UpperHalfPlane.eulerDeriv_cuspFunction_qParam_of_ne (hh : h ≠ 0) (f : ℍ → ℂ) {g : ℂ → ℂ}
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

/-- The Euler operator on a periodic cusp function agrees with its normalized derivative.
This holds at every width and needs only the local germ identity, not differentiability of `g`:
at width zero the cusp function is locally constant, and undefined derivatives totalize to zero. -/
theorem UpperHalfPlane.eulerDeriv_cuspFunction_qParam (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) :
    eulerDeriv (cuspFunction h f) (Function.Periodic.qParam h τ) =
      h / (2 * Real.pi * Complex.I) * deriv g τ := by
  by_cases hh : h = 0
  · subst h
    have heq : cuspFunction 0 f =ᶠ[𝓝 (Function.Periodic.qParam 0 τ)]
        fun _ ↦ f (ofComplex 0) := by
      filter_upwards [eventually_ne_nhds (Function.Periodic.qParam_ne_zero τ)] with z hz
      rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz]
      simp [Function.Periodic.invQParam]
    rw [eulerDeriv_apply, smul_eq_mul, heq.deriv_eq, deriv_const]
    simp
  · by_cases hg : DifferentiableAt ℂ g τ
    · exact UpperHalfPlane.eulerDeriv_cuspFunction_qParam_of_ne hh f hfper hfg hg
    · have hn : ¬ DifferentiableAt ℂ (cuspFunction h f) (Function.Periodic.qParam h τ) := by
        intro hc
        apply hg
        have hd := hc.comp τ (Periodic.hasDerivAt_qParam h τ).differentiableAt
        have heq : cuspFunction h f ∘ Function.Periodic.qParam h = f ∘ ofComplex := by
          funext z
          exact Function.Periodic.eq_cuspFunction hh hfper z
        rw [heq] at hd
        exact hd.congr_of_eventuallyEq hfg.symm
      simp [eulerDeriv_apply, deriv_zero_of_not_differentiableAt hn,
        deriv_zero_of_not_differentiableAt hg]

private theorem differentiableAt_comp_strict_iff {F Q : ℂ → ℂ} {a q' : ℂ}
    (hQ : HasStrictDerivAt Q q' a) (hq' : q' ≠ 0) :
    DifferentiableAt ℂ (F ∘ Q) a ↔ DifferentiableAt ℂ F (Q a) := by
  refine ⟨fun hc ↦ ?_, fun hF ↦ hF.comp a hQ.hasDerivAt.differentiableAt⟩
  let R := hQ.localInverse Q q' a hq'
  have hR : HasStrictDerivAt R q'⁻¹ (Q a) := hQ.to_localInverse hq'
  have hRa : R (Q a) = a := (hQ.eventually_left_inverse hq').self_of_nhds
  have hcomp : (F ∘ Q) ∘ R =ᶠ[𝓝 (Q a)] F := by
    filter_upwards [hQ.eventually_right_inverse hq'] with z hz
    exact congrArg F hz
  have hc' : DifferentiableAt ℂ (F ∘ Q) (R (Q a)) := hRa.symm ▸ hc
  exact (hc'.comp (Q a) hR.hasDerivAt.differentiableAt).congr_of_eventuallyEq hcomp.symm

private theorem deriv_comp_strict {F Q : ℂ → ℂ} {a q' : ℂ}
    (hQ : HasStrictDerivAt Q q' a) (hq' : q' ≠ 0) :
    deriv (F ∘ Q) a = deriv F (Q a) * q' := by
  by_cases hF : DifferentiableAt ℂ F (Q a)
  · exact (hF.hasDerivAt.comp a hQ.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hF, zero_mul,
      deriv_zero_of_not_differentiableAt (mt (differentiableAt_comp_strict_iff hQ hq').mp hF)]

private theorem strict_qParam (h : ℝ) (z : ℂ) :
    HasStrictDerivAt (Function.Periodic.qParam h)
      (Function.Periodic.qParam h z * (2 * Real.pi * Complex.I / h)) z := by
  have hQ : ContDiffAt ℂ 1 (Function.Periodic.qParam h) z := by
    unfold Function.Periodic.qParam
    fun_prop
  apply hQ.hasStrictDerivAt _ one_ne_zero
  simpa only [Function.Periodic.qParam, id_eq, mul_one] using!
    (((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)).div_const h).cexp

private theorem not_differentiableAt_eulerDeriv {G : ℂ → ℂ} {q : ℂ}
    (hq : q ≠ 0) (hG : ¬ DifferentiableAt ℂ (deriv G) q) :
    ¬ DifferentiableAt ℂ (eulerDeriv G) q := by
  intro ht
  apply hG
  apply (ht.div differentiableAt_id hq).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq] with z hz
  simp [eulerDeriv_def, smul_eq_mul, hz]

/-- The iterated Euler operator in the local parameter. A germ identity
`G ∘ 𝕢 h = g` gives `(q d/dq)² G = (h / (2 π i))² g′′` at `q = 𝕢 h a`.
No regularity of `G` is required: the nonzero strict derivative of `𝕢 h` transfers
both differentiability and the totalized zero values of undefined derivatives. -/
theorem Periodic.eulerDeriv_eulerDeriv_of_comp_qParam_eventuallyEq
    (hh : h ≠ 0) {G g : ℂ → ℂ} {a : ℂ}
    (heq : G ∘ Function.Periodic.qParam h =ᶠ[𝓝 a] g) :
    eulerDeriv (eulerDeriv G) (Function.Periodic.qParam h a) =
      (h / (2 * Real.pi * Complex.I)) ^ 2 * deriv (deriv g) a := by
  let Q := Function.Periodic.qParam h
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr hh)
  have hq (z : ℂ) : Q z ≠ 0 := Function.Periodic.qParam_ne_zero z
  have hQ (z : ℂ) : HasStrictDerivAt Q (Q z * c) z := strict_qParam h z
  have hder : deriv (G ∘ Q) = fun z ↦ deriv G (Q z) * (Q z * c) :=
    funext fun z ↦ deriv_comp_strict (hQ z) (mul_ne_zero (hq z) hc)
  have hdg : deriv g =ᶠ[𝓝 a] fun z ↦ deriv G (Q z) * (Q z * c) := by
    exact heq.deriv.symm.trans (hder ▸ EventuallyEq.rfl)
  by_cases hG : DifferentiableAt ℂ (deriv G) (Q a)
  · have hsecond : deriv (deriv g) a =
        deriv (deriv G) (Q a) * (Q a * c) * (Q a * c) +
          deriv G (Q a) * (Q a * c * c) := by
      rw [hdg.deriv_eq]
      exact ((hG.hasDerivAt.comp a (hQ a).hasDerivAt).mul
        ((hQ a).hasDerivAt.mul_const c)).deriv
    have hθ : deriv (eulerDeriv G) (Q a) = deriv G (Q a) + Q a * deriv (deriv G) (Q a) := by
      exact deriv_eulerDeriv hG
    rw [eulerDeriv_apply, smul_eq_mul]
    change Q a * deriv (eulerDeriv G) (Q a) = _
    rw [hθ, hsecond]
    dsimp [c]
    field_simp
    ring
  · have hθ := not_differentiableAt_eulerDeriv (hq a) hG
    have hgg : ¬ DifferentiableAt ℂ (deriv g) a := by
      intro ht
      have hp : DifferentiableAt ℂ (fun z ↦ deriv G (Q z) * (Q z * c)) a :=
        ht.congr_of_eventuallyEq hdg.symm
      have hr := hp.div ((hQ a).hasDerivAt.differentiableAt.mul_const c)
        (mul_ne_zero (hq a) hc)
      have hcomp : DifferentiableAt ℂ (deriv G ∘ Q) a := by
        apply hr.congr_of_eventuallyEq
        filter_upwards [(hQ a).hasDerivAt.continuousAt.eventually_ne (hq a)] with z hz
        simp [Function.comp_apply, hz, hc]
      exact hG ((differentiableAt_comp_strict_iff (hQ a) (mul_ne_zero (hq a) hc)).mp hcomp)
    rw [eulerDeriv_apply, smul_eq_mul]
    change Q a * deriv (eulerDeriv G) (Q a) = _
    rw [deriv_zero_of_not_differentiableAt hθ, deriv_zero_of_not_differentiableAt hgg,
      mul_zero, mul_zero]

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
of any function representing its local germ. -/
theorem eulerDeriv_cuspFunction_qParam_two (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 2) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) :
    TauCeti.eulerDeriv (cuspFunction 2 f) (Function.Periodic.qParam 2 τ) = nomeDeriv g τ := by
  rw [eulerDeriv_cuspFunction_qParam (h := (2 : ℝ)) f hfper hfg, nomeDeriv_def]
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
