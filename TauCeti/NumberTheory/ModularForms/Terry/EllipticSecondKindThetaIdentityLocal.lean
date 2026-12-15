/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EllipticSecondKindThetaIdentity
public import TauCeti.NumberTheory.ModularForms.Terry.EllipticSecondKindThetaIdentityHeat
public import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The cusp-local hypergeometric identity for the elliptic integral of the second kind

This file proves the missing local input relating the native hypergeometric first-kind series to
the theta constant.  The assertion is deliberately local at the cusp: it would be false on the
whole inverse image of the unit disc under the modular lambda function.
-/

public section

open Complex
open Topology
open scoped Manifold MatrixGroups Real UpperHalfPlane

namespace TauCeti.ModularForm

open Filter
open PowerSeries

private noncomputable def lambdaCusp : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 2 (fun τ : UpperHalfPlane ↦ modularLambda τ / 16)

private theorem taylorSeries_lambdaCusp :
    TauCeti.taylorSeries lambdaCusp 0 =
      modularLambdaCoordinate.toPowerSeries.map (Int.castRingHom ℂ) := by
  simpa only [lambdaCusp] using
    (modularLambdaCoordinate_map_eq_qExpansion.trans
      (TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries
        analyticAt_cuspFunction_modularLambda_div_sixteen)).symm

private theorem lambdaCusp_zero : lambdaCusp 0 = 0 := by
  have ha : AnalyticAt ℂ lambdaCusp 0 :=
    analyticAt_cuspFunction_modularLambda_div_sixteen
  have hc := congrArg (PowerSeries.coeff 0) taylorSeries_lambdaCusp
  rw [ha.coeff_taylorSeries_eq_iteratedDeriv_div,
    PowerSeries.coeff_map, modularLambdaCoordinate_toPowerSeries] at hc
  simpa [PowerSeries.coeff_mul] using hc

private theorem deriv_lambdaCusp_zero : deriv lambdaCusp 0 = 1 := by
  have ha : AnalyticAt ℂ lambdaCusp 0 :=
    analyticAt_cuspFunction_modularLambda_div_sixteen
  have hc := congrArg (PowerSeries.coeff 1) taylorSeries_lambdaCusp
  rw [ha.coeff_taylorSeries_eq_iteratedDeriv_div] at hc
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hc
  rw [PowerSeries.coeff_map, modularLambdaCoordinate_toPowerSeries] at hc
  simpa using hc

private noncomputable def lambdaCuspInverse : ℂ → ℂ :=
  analyticAt_cuspFunction_modularLambda_div_sixteen.hasStrictDerivAt.localInverse
    lambdaCusp (deriv lambdaCusp 0) 0 (deriv_lambdaCusp_zero ▸ one_ne_zero)

private theorem analyticAt_lambdaCuspInverse : AnalyticAt ℂ lambdaCuspInverse 0 := by
  rw [show (0 : ℂ) = lambdaCusp 0 by exact lambdaCusp_zero.symm]
  exact analyticAt_cuspFunction_modularLambda_div_sixteen.analyticAt_localInverse
    (deriv_lambdaCusp_zero ▸ one_ne_zero)

private theorem lambdaCusp_comp_inverse :
    lambdaCusp ∘ lambdaCuspInverse =ᶠ[𝓝 0] id := by
  rw [show (0 : ℂ) = lambdaCusp 0 by exact lambdaCusp_zero.symm]
  exact analyticAt_cuspFunction_modularLambda_div_sixteen.hasStrictDerivAt.eventually_right_inverse
    (deriv_lambdaCusp_zero ▸ one_ne_zero)

private theorem lambdaCusp_inverse_comp :
    lambdaCuspInverse ∘ lambdaCusp =ᶠ[𝓝 0] id := by
  exact analyticAt_cuspFunction_modularLambda_div_sixteen.hasStrictDerivAt.eventually_left_inverse
    (deriv_lambdaCusp_zero ▸ one_ne_zero)

private theorem lambdaCuspInverse_zero : lambdaCuspInverse 0 = 0 := by
  have h := lambdaCusp_inverse_comp.self_of_nhds
  simpa only [Function.comp_apply, lambdaCusp_zero, id_eq] using h

private noncomputable def thetaThreeCusp : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 2 (fun τ : UpperHalfPlane ↦ jacobiThetaThree 0 τ)

private noncomputable def thetaSquareCusp : ℂ → ℂ :=
  fun q ↦ thetaThreeCusp q ^ 2

private theorem analyticAt_thetaThreeCusp : AnalyticAt ℂ thetaThreeCusp 0 := by
  exact analyticAt_cuspFunction_jacobiThetaThree

private theorem analyticAt_thetaSquareCusp : AnalyticAt ℂ thetaSquareCusp 0 := by
  exact analyticAt_thetaThreeCusp.pow 2

private theorem thetaThreeCusp_zero : thetaThreeCusp 0 = 1 := by
  have h := qExpansion_jacobiThetaThree_coeff_zero_one_two_three.1
  rw [UpperHalfPlane.qExpansion_coeff] at h
  norm_num [thetaThreeCusp] at h ⊢
  exact h

private theorem thetaSquareCusp_zero : thetaSquareCusp 0 = 1 := by
  simp [thetaSquareCusp, thetaThreeCusp_zero]

private theorem hasDerivAt_qParam_two (τ : ℂ) :
    HasDerivAt (Function.Periodic.qParam 2)
      ((Real.pi : ℂ) * I * Function.Periodic.qParam 2 τ) τ := by
  have h := (((hasDerivAt_id τ).const_mul ((Real.pi : ℂ) * I)).cexp)
  convert h using 1
  · funext z
    unfold Function.Periodic.qParam
    congr 1
    push_cast
    simp only [id_eq]
    ring
  · simp only [id_eq]
    unfold Function.Periodic.qParam
    norm_num
    ring_nf

private theorem cuspEuler_eq (f : UpperHalfPlane → ℂ) (g : ℂ → ℂ)
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 2) {τ : ℂ}
    (hfg : f ∘ UpperHalfPlane.ofComplex =ᶠ[𝓝 τ] g)
    (hg : DifferentiableAt ℂ g τ) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv (UpperHalfPlane.cuspFunction 2 f) q =
      ((Real.pi : ℂ) * I)⁻¹ * deriv g τ := by
  dsimp only
  let p : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex
  let q := Function.Periodic.qParam 2 τ
  have hp : DifferentiableAt ℂ p τ := by
    apply hg.congr_of_eventuallyEq
    simpa only [p] using hfg
  have hc : HasDerivAt (UpperHalfPlane.cuspFunction 2 f)
      (deriv (UpperHalfPlane.cuspFunction 2 f) q) q := by
    exact (Function.Periodic.differentiableAt_cuspFunction two_ne_zero hfper hp).hasDerivAt
  have hq : HasDerivAt (Function.Periodic.qParam 2) ((Real.pi : ℂ) * I * q) τ := by
    simpa only [q] using hasDerivAt_qParam_two τ
  have hcomp := hc.comp τ hq
  have heq : UpperHalfPlane.cuspFunction 2 f ∘ Function.Periodic.qParam 2 = p := by
    funext z
    exact Function.Periodic.eq_cuspFunction two_ne_zero hfper z
  rw [heq] at hcomp
  have hpderiv : deriv p τ = deriv g τ := hfg.deriv_eq
  have hd := hcomp.deriv
  change deriv p τ =
    deriv (UpperHalfPlane.cuspFunction 2 f) q * ((Real.pi : ℂ) * I * q) at hd
  rw [hpderiv] at hd
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    q * deriv (UpperHalfPlane.cuspFunction 2 f) q =
        ((Real.pi : ℂ) * I)⁻¹ *
          (deriv (UpperHalfPlane.cuspFunction 2 f) q * ((Real.pi : ℂ) * I * q)) := by
            field_simp [hpi, I_ne_zero]
    _ = ((Real.pi : ℂ) * I)⁻¹ * deriv g τ := by rw [← hd]

private theorem cuspEulerSq_eq (G g : ℂ → ℂ) {τ : ℂ}
    (hG : AnalyticAt ℂ G (Function.Periodic.qParam 2 τ))
    (heq : G ∘ Function.Periodic.qParam 2 =ᶠ[𝓝 τ] g) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv (fun z ↦ z * deriv G z) q =
      ((Real.pi : ℂ) * I)⁻¹ ^ 2 * deriv (deriv g) τ := by
  dsimp only
  let c : ℂ := (Real.pi : ℂ) * I; let Q : ℂ → ℂ := Function.Periodic.qParam 2
  let q := Q τ
  have hQ (z : ℂ) : HasDerivAt Q (c * Q z) z := by
    simpa only [Q, c] using hasDerivAt_qParam_two z
  have hGan : ∀ᶠ z in 𝓝 τ, AnalyticAt ℂ G (Q z) :=
    (hQ τ).continuousAt.eventually hG.eventually_analyticAt
  have hfirst : deriv (G ∘ Q) =ᶠ[𝓝 τ] fun z ↦ deriv G (Q z) * (c * Q z) := by
    filter_upwards [hGan] with z hz
    exact (hz.differentiableAt.hasDerivAt.comp z (hQ z)).deriv
  have hsecond := hfirst.deriv_eq
  have hdG : HasDerivAt (fun z ↦ deriv G (Q z)) (deriv (deriv G) q * (c * q)) τ :=
    hG.deriv.differentiableAt.hasDerivAt.comp τ (hQ τ)
  have hcQ : HasDerivAt (fun z ↦ c * Q z) (c * (c * q)) τ :=
    (hQ τ).const_mul c
  have hrhs := (hdG.mul hcQ).deriv
  have hcomp2 : deriv (deriv (G ∘ Q)) τ = deriv (deriv g) τ := heq.deriv.deriv_eq
  have hrhs' : deriv (fun z ↦ deriv G (Q z) * (c * Q z)) τ =
      deriv (deriv G) q * (c * q) * (c * q) + deriv G q * (c * (c * q)) := by
    change deriv (fun z ↦ deriv G (Q z) * (c * Q z)) τ = _ at hrhs
    simpa only [q] using hrhs
  rw [hcomp2, hrhs'] at hsecond
  change deriv (deriv g) τ =
    deriv (deriv G) q * (c * q) * (c * q) + deriv G q * (c * (c * q)) at hsecond
  have heuler : deriv (fun z ↦ z * deriv G z) q =
      deriv G q + q * deriv (deriv G) q := by
    have hm := (hasDerivAt_id q).mul hG.deriv.differentiableAt.hasDerivAt
    change HasDerivAt (fun z ↦ z * deriv G z)
      (1 * deriv G q + q * deriv (deriv G) q) q at hm
    simpa only [one_mul] using hm.deriv
  rw [heuler]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [c] at hsecond
  have hs : c ^ 2 * (q * deriv G q + q ^ 2 * deriv (deriv G) q) =
      deriv (deriv g) τ := by
    dsimp only [c]
    ring_nf at hsecond ⊢
    rw [hsecond]
  calc
    q * (deriv G q + q * deriv (deriv G) q) =
        c⁻¹ ^ 2 * (c ^ 2 * (q * deriv G q + q ^ 2 * deriv (deriv G) q)) := by
      dsimp only [c]
      field_simp [hpi, I_ne_zero]
    _ = c⁻¹ ^ 2 * deriv (deriv g) τ := by rw [hs]

private theorem squareEulerSq (T : ℂ → ℂ) {q : ℂ} (hT : AnalyticAt ℂ T q) :
    q * deriv (fun z ↦ z * deriv (fun w ↦ T w ^ 2) z) q =
      2 * (q * deriv T q) ^ 2 +
        2 * T q * (q * deriv (fun z ↦ z * deriv T z) q) := by
  let A : ℂ → ℂ := fun z ↦ T z ^ 2
  have hTA : ∀ᶠ z in 𝓝 q, AnalyticAt ℂ T z := hT.eventually_analyticAt
  have hdA : deriv A =ᶠ[𝓝 q] fun z ↦ 2 * T z * deriv T z := by
    filter_upwards [hTA] with z hz
    have h := (hz.differentiableAt.hasDerivAt.pow 2).deriv
    change deriv A z = 2 * T z ^ (2 - 1) * deriv T z at h
    norm_num at h
    exact h
  have hddA := hdA.deriv_eq
  have hrhs : HasDerivAt (fun z ↦ 2 * T z * deriv T z)
      (2 * deriv T q ^ 2 + 2 * T q * deriv (deriv T) q) q := by
    convert ((hT.differentiableAt.hasDerivAt.const_mul 2).mul
      hT.deriv.differentiableAt.hasDerivAt) using 1
    ring
  rw [hrhs.deriv] at hddA
  have heA : deriv (fun z ↦ z * deriv A z) q =
      deriv A q + q * deriv (deriv A) q := by
    have h := (hasDerivAt_id q).mul (hT.pow 2).deriv.differentiableAt.hasDerivAt
    change HasDerivAt (fun z ↦ z * deriv A z)
      (1 * deriv A q + q * deriv (deriv A) q) q at h
    simpa only [one_mul] using h.deriv
  have heT : deriv (fun z ↦ z * deriv T z) q =
      deriv T q + q * deriv (deriv T) q := by
    have h := (hasDerivAt_id q).mul hT.deriv.differentiableAt.hasDerivAt
    change HasDerivAt (fun z ↦ z * deriv T z)
      (1 * deriv T q + q * deriv (deriv T) q) q at h
    simpa only [one_mul] using h.deriv
  have hdAq := hdA.self_of_nhds
  dsimp only [A] at hdAq hddA heA ⊢
  rw [heA, heT, hdAq, hddA]
  ring

private theorem second_deriv_comp (F X : ℂ → ℂ) {q : ℂ}
    (hF : AnalyticAt ℂ F (X q)) (hX : AnalyticAt ℂ X q) :
    deriv (deriv (F ∘ X)) q =
      deriv (deriv F) (X q) * deriv X q ^ 2 + deriv F (X q) * deriv (deriv X) q := by
  have hFan : ∀ᶠ z in 𝓝 q, AnalyticAt ℂ F (X z) :=
    hX.continuousAt.eventually hF.eventually_analyticAt
  have hfirst : deriv (F ∘ X) =ᶠ[𝓝 q] fun z ↦ deriv F (X z) * deriv X z := by
    filter_upwards [hFan, hX.eventually_analyticAt] with z hFz hXz
    exact (hFz.differentiableAt.hasDerivAt.comp z hXz.differentiableAt.hasDerivAt).deriv
  rw [hfirst.deriv_eq]
  have hleft : HasDerivAt (fun z ↦ deriv F (X z))
      (deriv (deriv F) (X q) * deriv X q) q :=
    hF.deriv.differentiableAt.hasDerivAt.comp q hX.differentiableAt.hasDerivAt
  convert (hleft.mul hX.deriv.differentiableAt.hasDerivAt).deriv using 1
  ring

private theorem comp_ofComplex_eventuallyEq (g : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (fun z : UpperHalfPlane ↦ g z) ∘ UpperHalfPlane.ofComplex =ᶠ[𝓝 τ] g := by
  have hu : ∀ᶠ z : ℂ in 𝓝 τ, 0 < z.im :=
    continuousAt_const.eventually_lt continuous_im.continuousAt hτ
  filter_upwards [hu] with z hz
  simp only [Function.comp_apply]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private theorem thetaThreeCusp_comp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    thetaThreeCusp ∘ Function.Periodic.qParam 2 =ᶠ[𝓝 τ]
      fun z ↦ jacobiThetaThree 0 z := by
  have heq : thetaThreeCusp ∘ Function.Periodic.qParam 2 =
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) ∘ UpperHalfPlane.ofComplex := by
    funext z
    exact Function.Periodic.eq_cuspFunction two_ne_zero
      periodic_comp_ofComplex_jacobiThetaThree z
  rw [heq]
  exact comp_ofComplex_eventuallyEq (fun z ↦ jacobiThetaThree 0 z) hτ

private theorem thetaThreeCusp_euler {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv thetaThreeCusp q =
      -iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / 4 := by
  dsimp only
  unfold thetaThreeCusp
  have h := cuspEuler_eq (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)
    (fun z ↦ jacobiThetaThree 0 z) periodic_comp_ofComplex_jacobiThetaThree
    (comp_ofComplex_eventuallyEq (fun z ↦ jacobiThetaThree 0 z) hτ)
    (TauCeti.hasDerivAt_jacobiThetaThree_snd 0 hτ.ne').differentiableAt
  rw [(TauCeti.hasDerivAt_jacobiThetaThree_snd 0 hτ.ne').deriv] at h
  simp only [iteratedDeriv_eq_iterate] at h ⊢
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, I_ne_zero] at h ⊢
  linear_combination h

private theorem thetaThreeCusp_euler_sq {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv (fun z ↦ z * deriv thetaThreeCusp z) q =
      iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 / 16 := by
  dsimp only
  have h := cuspEulerSq_eq thetaThreeCusp (fun z ↦ jacobiThetaThree 0 z) ha
    (thetaThreeCusp_comp_qParam hτ)
  have hj : (fun z ↦ jacobiThetaThree 0 z) = jacobiTheta := by
    funext z
    exact TauCeti.jacobiThetaThree_zero z
  rw [hj] at h
  rw [deriv_deriv_jacobiTheta_eq_fourth hτ] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  convert h using 1
  field_simp [hpi, I_ne_zero]

private theorem thetaSquareCusp_euler_sq {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q =
      iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 ^ 2 / 8 +
        jacobiThetaThree 0 τ *
          iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 / 8 := by
  dsimp only
  have h := squareEulerSq thetaThreeCusp ha
  have h1 := thetaThreeCusp_euler hτ
  have h2 := thetaThreeCusp_euler_sq hτ ha
  have hqT := (thetaThreeCusp_comp_qParam hτ).self_of_nhds
  change thetaThreeCusp (Function.Periodic.qParam 2 τ) = jacobiThetaThree 0 τ at hqT
  unfold thetaSquareCusp
  rw [h, h1, h2, hqT]
  ring

private theorem thetaSquareCusp_euler {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv thetaSquareCusp q =
      -jacobiThetaThree 0 τ *
        iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / 2 := by
  dsimp only
  let q := Function.Periodic.qParam 2 τ
  have hd : deriv thetaSquareCusp q =
      2 * thetaThreeCusp q * deriv thetaThreeCusp q := by
    unfold thetaSquareCusp
    have h := (ha.differentiableAt.hasDerivAt.pow 2).deriv
    change deriv (fun z ↦ thetaThreeCusp z ^ 2) q =
      2 * thetaThreeCusp q ^ (2 - 1) * deriv thetaThreeCusp q at h
    norm_num at h
    exact h
  have h1 := thetaThreeCusp_euler hτ
  have hqT := (thetaThreeCusp_comp_qParam hτ).self_of_nhds
  change thetaThreeCusp q = jacobiThetaThree 0 τ at hqT
  dsimp only [q] at hd hqT ⊢
  rw [hd, hqT]
  linear_combination 2 * jacobiThetaThree 0 τ * h1

private theorem periodic_comp_ofComplex_modularLambda_div_sixteen :
    Function.Periodic
      ((fun z : UpperHalfPlane ↦ modularLambda z / 16) ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
    simp [UpperHalfPlane.coe_vadd, add_comm]

private theorem lambdaCusp_comp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    lambdaCusp ∘ Function.Periodic.qParam 2 =ᶠ[𝓝 τ]
      fun z ↦ modularLambda z / 16 := by
  have heq : lambdaCusp ∘ Function.Periodic.qParam 2 =
      (fun z : UpperHalfPlane ↦ modularLambda z / 16) ∘ UpperHalfPlane.ofComplex := by
    funext z
    exact Function.Periodic.eq_cuspFunction two_ne_zero
      periodic_comp_ofComplex_modularLambda_div_sixteen z
  rw [heq]
  exact comp_ofComplex_eventuallyEq (fun z ↦ modularLambda z / 16) hτ

private theorem lambdaCusp_euler {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Function.Periodic.qParam 2 τ
    q * deriv lambdaCusp q =
      lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 2 := by
  dsimp only
  let q := Function.Periodic.qParam 2 τ
  have hg : DifferentiableAt ℂ (fun z ↦ modularLambda z / 16) τ :=
    (differentiableAt_modularLambda hτ).div_const 16
  have h := cuspEuler_eq (fun z : UpperHalfPlane ↦ modularLambda z / 16)
    (fun z ↦ modularLambda z / 16) periodic_comp_ofComplex_modularLambda_div_sixteen
    (comp_ofComplex_eventuallyEq (fun z ↦ modularLambda z / 16) hτ) hg
  have hder : deriv (fun z ↦ modularLambda z / 16) τ = deriv modularLambda τ / 16 :=
    ((differentiableAt_modularLambda hτ).hasDerivAt.div_const 16).deriv
  rw [hder] at h
  have hL := nomeDeriv_modularLambda hτ
  have hqL : lambdaCusp q = modularLambda τ / 16 :=
    (lambdaCusp_comp_qParam hτ).self_of_nhds
  have hqT : thetaThreeCusp q = jacobiThetaThree 0 τ :=
    (thetaThreeCusp_comp_qParam hτ).self_of_nhds
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ
  dsimp only [q] at hqL hqT ⊢
  rw [hqL]
  unfold thetaSquareCusp
  rw [hqT]
  field_simp [h3] at h4
  have hx : Function.Periodic.qParam 2 τ *
      deriv (UpperHalfPlane.cuspFunction 2
        (fun z : UpperHalfPlane ↦ modularLambda z / 16))
        (Function.Periodic.qParam 2 τ) =
      modularLambda τ * jacobiThetaFour 0 τ ^ 4 / 16 := by
    calc
      Function.Periodic.qParam 2 τ *
          deriv (UpperHalfPlane.cuspFunction 2
            (fun z : UpperHalfPlane ↦ modularLambda z / 16))
            (Function.Periodic.qParam 2 τ) =
          ((Real.pi : ℂ) * I)⁻¹ * (deriv modularLambda τ / 16) := h
      _ = (((Real.pi : ℂ) * I)⁻¹ * deriv modularLambda τ) / 16 := by ring
      _ = modularLambda τ * jacobiThetaFour 0 τ ^ 4 / 16 := by rw [hL]
  unfold lambdaCusp
  rw [hx]
  rw [← h4]
  ring

private theorem thetaSquareCusp_differential_identity {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    let q := Function.Periodic.qParam 2 τ
    thetaSquareCusp q *
        (q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q) =
      2 * (q * deriv thetaSquareCusp q) ^ 2 +
        4 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 6 := by
  dsimp only
  let q := Function.Periodic.qParam 2 τ
  let t := jacobiThetaThree 0 τ
  let u := iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0
  let v := iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0
  let L := modularLambda τ
  have hD1 := thetaSquareCusp_euler hτ ha
  have hD2 := thetaSquareCusp_euler_sq hτ ha
  have hqT := (thetaThreeCusp_comp_qParam hτ).self_of_nhds
  have hqL := (lambdaCusp_comp_qParam hτ).self_of_nhds
  change thetaThreeCusp q = t at hqT
  change lambdaCusp q = L / 16 at hqL
  have hqA : thetaSquareCusp q = t ^ 2 := by
    unfold thetaSquareCusp
    rw [hqT]
  have hfourth := thetaThree_fourth_derivative_identity hτ
  change t * v - 3 * u ^ 2 =
    2 * t ^ 2 * jacobiThetaTwo 0 τ ^ 4 * jacobiThetaFour 0 τ ^ 4 at hfourth
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have hLtwo := modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four hτ
  have hLfour := one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ
  change L = (jacobiThetaTwo 0 τ / t) ^ 4 at hLtwo
  change 1 - L = (jacobiThetaFour 0 τ / t) ^ 4 at hLfour
  have hprod : L * (1 - L) * t ^ 10 =
      t ^ 2 * jacobiThetaTwo 0 τ ^ 4 * jacobiThetaFour 0 τ ^ 4 := by
    rw [hLfour, hLtwo]
    field_simp [h3]
  dsimp only [q, t, u, v, L] at hD1 hD2 hqA hqL hfourth hprod ⊢
  rw [hqA, hqL, hD1, hD2]
  linear_combination jacobiThetaThree 0 τ ^ 2 / 8 * hfourth -
    jacobiThetaThree 0 τ ^ 2 / 4 * hprod

private theorem cuspDifferential_eventually :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      q * deriv lambdaCusp q =
          lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 2 ∧
        thetaSquareCusp q *
            (q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q) =
          2 * (q * deriv thetaSquareCusp q) ^ 2 +
            4 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 6 := by
  have hsmall : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 :=
    nhdsWithin_le_nhds (by
      rw [show {q : ℂ | ‖q‖ < 1} = Metric.ball 0 1 by
        ext q
        simp [Metric.mem_ball]]
      exact Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  have han : ∀ᶠ q : ℂ in 𝓝[≠] 0, AnalyticAt ℂ thetaThreeCusp q :=
    nhdsWithin_le_nhds analyticAt_thetaThreeCusp.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin, hsmall, han] with q hq hq1 hqa
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  let τ := Function.Periodic.invQParam 2 q
  have hτ : 0 < τ.im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one two_pos hq1 hq0
  have hright : Function.Periodic.qParam 2 τ = q :=
    Function.Periodic.qParam_right_inv two_ne_zero hq0
  have hX := lambdaCusp_euler hτ
  have hA := thetaSquareCusp_differential_identity hτ (hright ▸ hqa)
  simpa only [hright] using And.intro hX hA

private noncomputable def gaussHalfOperator (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  x * (1 - 16 * x) * deriv (deriv f) x + (1 - 32 * x) * deriv f x - 4 * f x

private noncomputable def thetaSquareInLambda : ℂ → ℂ :=
  thetaSquareCusp ∘ lambdaCuspInverse

private theorem analyticAt_thetaSquareInLambda : AnalyticAt ℂ thetaSquareInLambda 0 := by
  have hout : AnalyticAt ℂ thetaSquareCusp (lambdaCuspInverse 0) := by
    rw [lambdaCuspInverse_zero]
    exact analyticAt_thetaSquareCusp
  exact hout.comp analyticAt_lambdaCuspInverse

private theorem thetaSquareInLambda_zero : thetaSquareInLambda 0 = 1 := by
  simp [thetaSquareInLambda, lambdaCuspInverse_zero, thetaSquareCusp_zero]

private theorem thetaSquareInLambda_comp_lambdaCusp :
    thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 0] thetaSquareCusp := by
  filter_upwards [lambdaCusp_inverse_comp] with q hq
  change lambdaCuspInverse (lambdaCusp q) = q at hq
  simp only [thetaSquareInLambda, Function.comp_apply]
  rw [hq]

private theorem deriv_euler (f : ℂ → ℂ) {q : ℂ} (hf : AnalyticAt ℂ f q) :
    deriv (fun z ↦ z * deriv f z) q = deriv f q + q * deriv (deriv f) q := by
  have h := (hasDerivAt_id q).mul hf.deriv.differentiableAt.hasDerivAt
  change HasDerivAt (fun z ↦ z * deriv f z)
    (1 * deriv f q + q * deriv (deriv f) q) q at h
  simpa only [one_mul] using h.deriv

private theorem euler_comp_transport (F X A : ℂ → ℂ) {q : ℂ}
    (hX : AnalyticAt ℂ X q) (hA : AnalyticAt ℂ A q) (hF : AnalyticAt ℂ F (X q))
    (hcomp : F ∘ X =ᶠ[𝓝 q] A) :
    q * deriv A q = deriv F (X q) * (q * deriv X q) ∧
      q * deriv (fun z ↦ z * deriv A z) q =
        deriv (deriv F) (X q) * (q * deriv X q) ^ 2 +
          deriv F (X q) * (q * deriv (fun z ↦ z * deriv X z) q) := by
  have hchain1 := hcomp.deriv_eq
  have hcomp1 := (hF.differentiableAt.hasDerivAt.comp q hX.differentiableAt.hasDerivAt).deriv
  have hs : q * deriv A q = deriv F (X q) * (q * deriv X q) := by
    rw [← hchain1, hcomp1]
    ring
  have hchain2 := hcomp.deriv.deriv_eq
  rw [second_deriv_comp F X hF hX] at hchain2
  have ht : q * deriv (fun z ↦ z * deriv A z) q =
      deriv (deriv F) (X q) * (q * deriv X q) ^ 2 +
        deriv F (X q) * (q * deriv (fun z ↦ z * deriv X z) q) := by
    rw [deriv_euler A hA, deriv_euler X hX, ← hchain1, ← hchain2, hcomp1]
    ring
  exact ⟨hs, ht⟩

private theorem deriv_lambdaCusp_gauss_factor {q : ℂ}
    (hX : AnalyticAt ℂ lambdaCusp q) (hA : AnalyticAt ℂ thetaSquareCusp q) :
    deriv (fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2) q =
      deriv lambdaCusp q * (1 - 32 * lambdaCusp q) * thetaSquareCusp q ^ 2 +
        2 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q *
          deriv thetaSquareCusp q := by
  have hXi := hX.differentiableAt.hasDerivAt
  have hAi := hA.differentiableAt.hasDerivAt
  convert ((hXi.mul ((hasDerivAt_const (x := q) (c := (1 : ℂ))).sub
    (hXi.const_mul 16))).mul (hAi.pow 2)).deriv using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  ring

private theorem gaussHalfOperator_eq_zero_of_cusp_data (q : ℂ)
    (hX : AnalyticAt ℂ lambdaCusp q) (hA : AnalyticAt ℂ thetaSquareCusp q)
    (hF : AnalyticAt ℂ thetaSquareInLambda (lambdaCusp q))
    (hcomp : thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 q] thetaSquareCusp)
    (hXe : (fun z ↦ z * deriv lambdaCusp z) =ᶠ[𝓝 q]
      fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2)
    (hAe : thetaSquareCusp q *
        (q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q) =
      2 * (q * deriv thetaSquareCusp q) ^ 2 +
        4 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 6)
    (hx0 : lambdaCusp q ≠ 0) (hx1 : 1 - 16 * lambdaCusp q ≠ 0)
    (ha0 : thetaSquareCusp q ≠ 0) :
    gaussHalfOperator thetaSquareInLambda (lambdaCusp q) = 0 := by
  let x := lambdaCusp q
  let a := thetaSquareCusp q
  let p := q * deriv lambdaCusp q
  let s := q * deriv thetaSquareCusp q
  let r := q * deriv (fun z ↦ z * deriv lambdaCusp z) q
  let t := q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q
  have htransport := euler_comp_transport thetaSquareInLambda lambdaCusp thetaSquareCusp
    hX hA hF hcomp
  have hs : s = deriv thetaSquareInLambda x * p := by simpa [s, x, p] using htransport.1
  have ht : t = deriv (deriv thetaSquareInLambda) x * p ^ 2 +
      deriv thetaSquareInLambda x * r := by simpa [t, x, p, r] using htransport.2
  have hXder := hXe.deriv_eq
  have hright := deriv_lambdaCusp_gauss_factor hX hA
  change deriv
      (fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2) q =
    deriv lambdaCusp q * (1 - 32 * x) * a ^ 2 +
      2 * x * (1 - 16 * x) * a * deriv thetaSquareCusp q at hright
  rw [deriv_euler lambdaCusp hX, hright] at hXder
  have hr : r = p * (1 - 32 * x) * a ^ 2 +
      2 * x * (1 - 16 * x) * a * s := by
    dsimp only [r, p, s]
    rw [deriv_euler lambdaCusp hX]
    linear_combination q * hXder
  have hp : p = x * (1 - 16 * x) * a ^ 2 := by
    exact hXe.self_of_nhds
  change a * t = 2 * s ^ 2 + 4 * x * (1 - 16 * x) * a ^ 6 at hAe
  rw [ht, hr, hs, hp] at hAe
  have hvalue : thetaSquareInLambda x = a := by
    exact hcomp.self_of_nhds
  have hfactor : x * (1 - 16 * x) * a ^ 5 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hx0 hx1) (pow_ne_zero 5 ha0)
  apply mul_left_cancel₀ hfactor
  rw [mul_zero]
  change x * (1 - 16 * x) * a ^ 5 * gaussHalfOperator thetaSquareInLambda x = 0
  unfold gaussHalfOperator
  rw [hvalue]
  linear_combination hAe

private theorem eventually_analyticAt_thetaSquareInLambda_lambdaCusp :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ thetaSquareInLambda (lambdaCusp q) := by
  apply nhdsWithin_le_nhds
  have hc : ContinuousAt lambdaCusp 0 :=
    analyticAt_cuspFunction_modularLambda_div_sixteen.continuousAt
  have hc0 : Tendsto lambdaCusp (𝓝 0) (𝓝 0) := by
    simpa only [lambdaCusp_zero] using hc.tendsto
  exact hc0.eventually analyticAt_thetaSquareInLambda.eventually_analyticAt

private theorem eventually_one_sub_lambdaCusp_ne_zero :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 - 16 * lambdaCusp q ≠ 0 := by
  apply nhdsWithin_le_nhds
  have hc : ContinuousAt (fun q : ℂ ↦ 1 - 16 * lambdaCusp q) 0 :=
    continuousAt_const.sub
      (continuousAt_const.mul analyticAt_cuspFunction_modularLambda_div_sixteen.continuousAt)
  apply hc.eventually_ne
  rw [lambdaCusp_zero]
  norm_num

private theorem eventually_thetaSquareCusp_ne_zero :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), thetaSquareCusp q ≠ 0 := by
  apply nhdsWithin_le_nhds
  exact analyticAt_thetaSquareCusp.continuousAt.eventually_ne
    (thetaSquareCusp_zero ▸ one_ne_zero)

private theorem gaussHalfOperator_thetaSquareInLambda_nhdsNE :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      gaussHalfOperator thetaSquareInLambda (lambdaCusp q) = 0 := by
  have hXeGlobal : (fun z ↦ z * deriv lambdaCusp z) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2 :=
    cuspDifferential_eventually.mono fun _ h ↦ h.1
  have hAeGlobal : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      thetaSquareCusp q *
          (q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q) =
        2 * (q * deriv thetaSquareCusp q) ^ 2 +
          4 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 6 :=
    cuspDifferential_eventually.mono fun _ h ↦ h.2
  have hXeN : (fun z ↦ z * deriv lambdaCusp z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2 := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE hXeGlobal
    simp [lambdaCusp_zero]
  have hXeLocal : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      (fun z ↦ z * deriv lambdaCusp z) =ᶠ[𝓝 q]
        fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2 :=
    nhdsWithin_le_nhds hXeN.eventuallyEq_nhds
  have hcompLocal : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 q] thetaSquareCusp :=
    nhdsWithin_le_nhds thetaSquareInLambda_comp_lambdaCusp.eventuallyEq_nhds
  have hleftLocal : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      lambdaCuspInverse ∘ lambdaCusp =ᶠ[𝓝 q] id :=
    nhdsWithin_le_nhds lambdaCusp_inverse_comp.eventuallyEq_nhds
  have hXan : ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ lambdaCusp q :=
    nhdsWithin_le_nhds
      analyticAt_cuspFunction_modularLambda_div_sixteen.eventually_analyticAt
  have hAan : ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ thetaSquareCusp q :=
    nhdsWithin_le_nhds analyticAt_thetaSquareCusp.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin, hXeLocal, hAeGlobal, hcompLocal, hleftLocal,
    hXan, hAan, eventually_analyticAt_thetaSquareInLambda_lambdaCusp,
    eventually_one_sub_lambdaCusp_ne_zero, eventually_thetaSquareCusp_ne_zero]
    with q hq hXe hAe hcomp hleft hX hA hF hx1q ha0q
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have hx0 : lambdaCusp q ≠ 0 := by
    intro hx
    have h := hleft.self_of_nhds
    change lambdaCuspInverse (lambdaCusp q) = q at h
    rw [hx, lambdaCuspInverse_zero] at h
    exact hq0 h.symm
  exact gaussHalfOperator_eq_zero_of_cusp_data q hX hA hF hcomp hXe hAe hx0 hx1q ha0q

private theorem gaussHalfOperator_thetaSquareInLambda_nhds :
    gaussHalfOperator thetaSquareInLambda =ᶠ[𝓝 (0 : ℂ)] 0 := by
  have hbase : ∀ᶠ q in 𝓝 (0 : ℂ), q ≠ 0 →
      gaussHalfOperator thetaSquareInLambda (lambdaCusp q) = 0 :=
    eventually_nhdsWithin_iff.mp gaussHalfOperator_thetaSquareInLambda_nhdsNE
  have hY : Tendsto lambdaCuspInverse (𝓝 0) (𝓝 0) := by
    have hc := analyticAt_lambdaCuspInverse.continuousAt.tendsto
    simpa only [lambdaCuspInverse_zero] using hc
  have hpull : ∀ᶠ x in 𝓝 (0 : ℂ), lambdaCuspInverse x ≠ 0 →
      gaussHalfOperator thetaSquareInLambda (lambdaCusp (lambdaCuspInverse x)) = 0 :=
    hY.eventually hbase
  have hne : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ≠ 0 :=
    self_mem_nhdsWithin
  have hpull' : ∀ᶠ x in 𝓝[≠] (0 : ℂ),
      lambdaCuspInverse x ≠ 0 →
        gaussHalfOperator thetaSquareInLambda (lambdaCusp (lambdaCuspInverse x)) = 0 :=
    nhdsWithin_le_nhds hpull
  have hright : ∀ᶠ x in 𝓝[≠] (0 : ℂ),
      lambdaCusp (lambdaCuspInverse x) = x :=
    nhdsWithin_le_nhds lambdaCusp_comp_inverse
  have hodeNE : gaussHalfOperator thetaSquareInLambda =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
    filter_upwards [hne, hpull', hright] with x hx hp hr
    have hy : lambdaCuspInverse x ≠ 0 := by
      intro hy0
      rw [hy0, lambdaCusp_zero] at hr
      exact hx hr.symm
    simpa only [Pi.zero_apply, hr] using hp hy
  have hGan : AnalyticAt ℂ (gaussHalfOperator thetaSquareInLambda) 0 := by
    unfold gaussHalfOperator
    exact (((analyticAt_id.mul
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul
        analyticAt_thetaSquareInLambda.deriv.deriv).add
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
        analyticAt_thetaSquareInLambda.deriv)).sub
      (analyticAt_const.mul analyticAt_thetaSquareInLambda)
  have hzero : gaussHalfOperator thetaSquareInLambda 0 = 0 := by
    have ht : Tendsto (gaussHalfOperator thetaSquareInLambda) (𝓝[≠] (0 : ℂ))
        (𝓝 (gaussHalfOperator thetaSquareInLambda 0)) :=
      hGan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hz : Tendsto (gaussHalfOperator thetaSquareInLambda) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' hodeNE.symm
    exact tendsto_nhds_unique ht hz
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hodeNE hzero

private theorem gaussHalfOperator_ellipticFirstKindK0_of_norm_lt {x : ℂ}
    (hx : ‖16 * x‖ < 1) : gaussHalfOperator ellipticFirstKindK0 x = 0 := by
  let G : ℂ → ℂ := ₂F₁ (1 / 2 : ℂ) (1 / 2) 1
  let L : ℂ → ℂ := fun z ↦ 16 * z
  have hG : AnalyticAt ℂ G (L x) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
      (16 * x) (by simpa [G, L, Metric.mem_ball, dist_zero_right] using hx)
  have hL : AnalyticAt ℂ L x := by fun_prop
  have hfun : ellipticFirstKindK0 = G ∘ L := by
    funext z
    rfl
  have hdL : deriv L x = 16 := by
    exact (hasDerivAt_const_mul (x := x) 16).deriv
  have hddL : deriv (deriv L) x = 0 := by
    have heq : deriv L = fun _ ↦ 16 := by
      funext z
      exact (hasDerivAt_const_mul (x := z) 16).deriv
    rw [heq]
    exact (hasDerivAt_const (x := x) (c := (16 : ℂ))).deriv
  have hsecond : deriv (deriv ellipticFirstKindK0) x =
      256 * deriv (deriv G) (16 * x) := by
    rw [hfun, second_deriv_comp G L hG hL, hdL, hddL]
    dsimp only [L]
    ring
  have hfirst := (hasDerivAt_ellipticFirstKindK0 hx).deriv
  have hode := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one
    (1 / 2 : ℂ) (1 / 2) 1 (fun k h ↦ by
      have hk : (k : ℂ) + 1 = 0 := by linear_combination h
      exact Nat.cast_add_one_ne_zero k hk) hx
  change (16 * x) * (1 - 16 * x) * deriv (deriv G) (16 * x) +
      (1 - ((1 / 2 : ℂ) + 1 / 2 + 1) * (16 * x)) * deriv G (16 * x) -
        (1 / 2 : ℂ) * (1 / 2) * G (16 * x) = 0 at hode
  unfold gaussHalfOperator
  rw [hsecond, hfirst]
  change x * (1 - 16 * x) * (256 * deriv (deriv G) (16 * x)) +
      (1 - 32 * x) * (16 * deriv G (16 * x)) - 4 * G (16 * x) = 0
  linear_combination 16 * hode

private theorem gaussHalfOperator_ellipticFirstKindK0_nhds :
    gaussHalfOperator ellipticFirstKindK0 =ᶠ[𝓝 (0 : ℂ)] 0 := by
  have hc : ContinuousAt (fun x : ℂ ↦ ‖16 * x‖) 0 := by fun_prop
  have ht : Tendsto (fun x : ℂ ↦ ‖16 * x‖) (𝓝 0) (𝓝 0) := by
    convert hc.tendsto using 1
    norm_num
  have he : ∀ᶠ x : ℂ in 𝓝 0, ‖16 * x‖ < 1 :=
    ht.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [he] with x hx
  exact gaussHalfOperator_ellipticFirstKindK0_of_norm_lt hx

private theorem iteratedDeriv_gaussA_zero (i : ℕ) :
    iteratedDeriv i (fun x : ℂ ↦ x * (1 - 16 * x)) 0 =
      if i = 1 then 1 else if i = 2 then -32 else 0 := by
  rw [show (fun x : ℂ ↦ x * (1 - 16 * x)) = fun x ↦ x - 16 * x ^ 2 by
    funext x; ring]
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
  norm_num [Nat.factorial]
  split_ifs with h1 h2 <;> simp_all

private theorem iteratedDeriv_gaussB_zero (i : ℕ) :
    iteratedDeriv i (fun x : ℂ ↦ 1 - 32 * x) 0 =
      if i = 0 then 1 else if i = 1 then -32 else 0 := by
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_const, iteratedDeriv_fun_id_zero]
  split_ifs with h1 h2 <;> simp_all

private theorem iteratedDeriv_deriv_zero (f : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (deriv f) 0 = iteratedDeriv (k + 1) f 0 := by
  simp only [iteratedDeriv_eq_iterate]
  rw [← Function.iterate_succ_apply]

private theorem gaussB_leibniz_sum {h : ℂ → ℂ} {n : ℕ} (hnpos : 0 < n)
    (hdiff : ∀ k < n, iteratedDeriv k h 0 = 0) :
    (∑ i ∈ Finset.range (n - 1 + 1),
      (n - 1).choose i * iteratedDeriv i (fun x : ℂ ↦ 1 - 32 * x) 0 *
        iteratedDeriv (n - 1 - i) (deriv h) 0) = iteratedDeriv n h 0 := by
  rw [Finset.sum_eq_single 0]
  · simp [iteratedDeriv_gaussB_zero, iteratedDeriv_deriv_zero, Nat.sub_add_cancel hnpos]
  · intro i hi hi0
    by_cases hi1 : i = 1
    · subst i
      simp only [Finset.mem_range] at hi
      have hd : iteratedDeriv (n - 1 - 1 + 1) h 0 = 0 := hdiff _ (by omega)
      simp [iteratedDeriv_gaussB_zero, iteratedDeriv_deriv_zero, hd]
    · simp [iteratedDeriv_gaussB_zero, hi0, hi1]
  · simp

private theorem gaussA_leibniz_sum {h : ℂ → ℂ} {n : ℕ} (hn2 : 2 ≤ n)
    (hdiff : ∀ k < n, iteratedDeriv k h 0 = 0) :
    (∑ i ∈ Finset.range (n - 1 + 1),
      (n - 1).choose i * iteratedDeriv i (fun x : ℂ ↦ x * (1 - 16 * x)) 0 *
        iteratedDeriv (n - 1 - i) (deriv (deriv h)) 0) =
      ((n - 1 : ℕ) : ℂ) * iteratedDeriv n h 0 := by
  rw [Finset.sum_eq_single 1]
  · have hd : iteratedDeriv (n - 1 - 1) (deriv (deriv h)) 0 = iteratedDeriv n h 0 := by
      rw [iteratedDeriv_deriv_zero, iteratedDeriv_deriv_zero]
      congr 1
      omega
    simp [iteratedDeriv_gaussA_zero, Nat.choose_one_right, hd]
  · intro i hi hi1
    by_cases hi2 : i = 2
    · subst i
      have hiRange : 2 < n := by
        simp only [Finset.mem_range] at hi
        omega
      have hd : iteratedDeriv (n - 1 - 2) (deriv (deriv h)) 0 = 0 := by
        rw [iteratedDeriv_deriv_zero, iteratedDeriv_deriv_zero, hdiff]
        omega
      simp [iteratedDeriv_gaussA_zero, hd]
    · simp [iteratedDeriv_gaussA_zero, hi1, hi2]
  · simp
    omega

private theorem iteratedDeriv_gaussHalfOperator_eq {h : ℂ → ℂ} (ha : AnalyticAt ℂ h 0)
    (hode : gaussHalfOperator h =ᶠ[𝓝 0] 0) (n : ℕ) :
    (∑ i ∈ Finset.range (n - 1 + 1),
      (n - 1).choose i * iteratedDeriv i (fun x : ℂ ↦ x * (1 - 16 * x)) 0 *
        iteratedDeriv (n - 1 - i) (deriv (deriv h)) 0) +
      (∑ i ∈ Finset.range (n - 1 + 1),
        (n - 1).choose i * iteratedDeriv i (fun x : ℂ ↦ 1 - 32 * x) 0 *
          iteratedDeriv (n - 1 - i) (deriv h) 0) -
      4 * iteratedDeriv (n - 1) h 0 = iteratedDeriv (n - 1) (0 : ℂ → ℂ) 0 := by
  have heq := hode.iteratedDeriv_eq (n - 1)
  have ha1 : AnalyticAt ℂ (deriv h) 0 := ha.deriv
  have ha2 : AnalyticAt ℂ (deriv (deriv h)) 0 := ha1.deriv
  have cA : ContDiffAt ℂ ((n - 1 : ℕ) : ℕ∞)
      (fun x : ℂ ↦ x * (1 - 16 * x) * deriv (deriv h) x) 0 :=
    ((analyticAt_id.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul
      ha2).contDiffAt
  have cB : ContDiffAt ℂ ((n - 1 : ℕ) : ℕ∞)
      (fun x : ℂ ↦ (1 - 32 * x) * deriv h x) 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul ha1).contDiffAt
  have cC : ContDiffAt ℂ ((n - 1 : ℕ) : ℕ∞) (fun x : ℂ ↦ 4 * h x) 0 :=
    (analyticAt_const.mul ha).contDiffAt
  change iteratedDeriv (n - 1)
      (fun x : ℂ ↦ x * (1 - 16 * x) * deriv (deriv h) x +
        (1 - 32 * x) * deriv h x - 4 * h x) 0 = _ at heq
  rw [iteratedDeriv_fun_sub (cA.add cB) cC, iteratedDeriv_fun_add cA cB] at heq
  have hA := iteratedDeriv_mul (n := n - 1) (x := (0 : ℂ))
    (f := fun x : ℂ ↦ x * (1 - 16 * x)) (g := deriv (deriv h)) (by fun_prop)
    (ha2.contDiffAt (n := ((n - 1 : ℕ) : ℕ∞)))
  have hB := iteratedDeriv_mul (n := n - 1) (x := (0 : ℂ))
    (f := fun x : ℂ ↦ 1 - 32 * x) (g := deriv h) (by fun_prop)
    (ha1.contDiffAt (n := ((n - 1 : ℕ) : ℕ∞)))
  have hC := iteratedDeriv_const_mul_field (n := n - 1) (x := (0 : ℂ)) (4 : ℂ) h
  change iteratedDeriv (n - 1) (fun x : ℂ ↦ x * (1 - 16 * x) * deriv (deriv h) x) 0 = _
    at hA
  change iteratedDeriv (n - 1) (fun x : ℂ ↦ (1 - 32 * x) * deriv h x) 0 = _ at hB
  rw [hA, hB, hC] at heq
  exact heq

private theorem gaussHalfEquation_unique_germ {h : ℂ → ℂ} (ha : AnalyticAt ℂ h 0)
    (h0 : h 0 = 0) (hode : gaussHalfOperator h =ᶠ[𝓝 0] 0) : h =ᶠ[𝓝 0] 0 := by
  change ∀ᶠ z in 𝓝 0, h z = 0
  rw [← analyticOrderAt_eq_top]
  by_contra hfinite
  let n := analyticOrderNatAt h 0
  have hord : analyticOrderAt h 0 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hfinite).symm
  have hn0 : n ≠ 0 := by
    intro hn
    have : analyticOrderAt h 0 = 0 := by simpa [hn] using hord
    exact (ha.analyticOrderAt_eq_zero.mp this) h0
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hcoeff := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp hord
  have hdiff : ∀ k < n, iteratedDeriv k h 0 = 0 := hcoeff.1
  have hnz : iteratedDeriv n h 0 ≠ 0 := hcoeff.2
  have heq := iteratedDeriv_gaussHalfOperator_eq ha hode n
  by_cases hn1 : n = 1
  · have hnz1 : iteratedDeriv 1 h 0 ≠ 0 := by simpa [hn1] using hnz
    have heq0 := hode.self_of_nhds
    simp only [gaussHalfOperator, zero_mul, one_mul, h0, mul_zero, sub_zero,
      Pi.zero_apply, zero_add] at heq0
    apply hnz1
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using heq0
  have hn2 : 2 ≤ n := by omega
  have hBsum := gaussB_leibniz_sum hnpos hdiff
  have hAsum := gaussA_leibniz_sum hn2 hdiff
  rw [hAsum, hBsum] at heq
  have hlow : iteratedDeriv (n - 1) h 0 = 0 := hdiff _ (by omega)
  simp only [hlow, mul_zero, sub_zero] at heq
  have hzero : iteratedDeriv (n - 1) (0 : ℂ → ℂ) 0 = 0 := by
    exact iteratedDeriv_const_zero
  rw [hzero] at heq
  have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hcast] at heq
  have hmul : (n : ℂ) * iteratedDeriv n h 0 = 0 := by
    linear_combination heq
  exact hnz ((mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hn0))

private theorem thetaSquareInLambda_eq_ellipticFirstKindK0 :
    thetaSquareInLambda =ᶠ[𝓝 (0 : ℂ)] ellipticFirstKindK0 := by
  let h : ℂ → ℂ := fun x ↦ thetaSquareInLambda x - ellipticFirstKindK0 x
  have hK : AnalyticAt ℂ ellipticFirstKindK0 0 :=
    analyticAt_ellipticFirstKindK0 (by norm_num)
  have hh : AnalyticAt ℂ h 0 := analyticAt_thetaSquareInLambda.sub hK
  have h0 : h 0 = 0 := by
    simp [h, thetaSquareInLambda_zero]
  have hFan := analyticAt_thetaSquareInLambda.eventually_analyticAt
  have hKan := hK.eventually_analyticAt
  have hode : gaussHalfOperator h =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [gaussHalfOperator_thetaSquareInLambda_nhds,
      gaussHalfOperator_ellipticFirstKindK0_nhds, hFan, hKan] with x hFode hKode hFx hKx
    have hd : deriv h x =
        deriv thetaSquareInLambda x - deriv ellipticFirstKindK0 x := by
      exact (hFx.differentiableAt.hasDerivAt.sub hKx.differentiableAt.hasDerivAt).deriv
    have hdd : deriv (deriv h) x =
        deriv (deriv thetaSquareInLambda) x -
          deriv (deriv ellipticFirstKindK0) x := by
      have heq : deriv h =ᶠ[𝓝 x]
          fun z ↦ deriv thetaSquareInLambda z - deriv ellipticFirstKindK0 z := by
        filter_upwards [hFx.eventually_analyticAt, hKx.eventually_analyticAt] with z hFz hKz
        exact (hFz.differentiableAt.hasDerivAt.sub hKz.differentiableAt.hasDerivAt).deriv
      rw [heq.deriv_eq]
      exact (hFx.deriv.differentiableAt.hasDerivAt.sub
        hKx.deriv.differentiableAt.hasDerivAt).deriv
    unfold gaussHalfOperator at hFode hKode ⊢
    simp only [Pi.zero_apply] at hFode hKode ⊢
    dsimp only [h]
    rw [hd, hdd]
    linear_combination hFode - hKode
  have hz := gaussHalfEquation_unique_germ hh h0 hode
  filter_upwards [hz] with x hx
  dsimp only [h] at hx
  exact sub_eq_zero.mp hx

/-- The first-kind hypergeometric series is the theta-square on a genuine cusp neighbourhood. -/
theorem eventually_ellipticFirstKindK0_modularLambda_div_sixteen :
    ∀ᶠ τ : ℂ in comap im atTop,
      ellipticFirstKindK0 (modularLambda τ / 16) = jacobiThetaThree 0 τ ^ 2 := by
  have hq : Tendsto (Function.Periodic.qParam 2) (comap im atTop) (𝓝 (0 : ℂ)) :=
    (Function.Periodic.qParam_tendsto two_pos).mono_right nhdsWithin_le_nhds
  have hXq : Tendsto (lambdaCusp ∘ Function.Periodic.qParam 2)
      (comap im atTop) (𝓝 (0 : ℂ)) := by
    have hX0 : Tendsto lambdaCusp (𝓝 0) (𝓝 0) := by
      have hc := analyticAt_cuspFunction_modularLambda_div_sixteen.continuousAt.tendsto
      have hz : UpperHalfPlane.cuspFunction 2
          (fun τ : UpperHalfPlane ↦ modularLambda τ / 16) 0 = 0 := by
        simpa only [lambdaCusp] using lambdaCusp_zero
      simpa only [lambdaCusp, hz] using hc
    exact hX0.comp hq
  have hcomp := hq.eventually thetaSquareInLambda_comp_lambdaCusp
  have hK := hXq.eventually thetaSquareInLambda_eq_ellipticFirstKindK0
  have hu : ∀ᶠ τ : ℂ in comap im atTop, 0 < τ.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hcomp, hK, hu] with τ hcompτ hKτ hτ
  let z : UpperHalfPlane := ⟨τ, hτ⟩
  have hXL : lambdaCusp (Function.Periodic.qParam 2 τ) = modularLambda τ / 16 := by
    simpa only [lambdaCusp, z] using
      (UpperHalfPlane.eq_cuspFunction z two_ne_zero
        periodic_comp_ofComplex_modularLambda_div_sixteen)
  have hT : thetaThreeCusp (Function.Periodic.qParam 2 τ) = jacobiThetaThree 0 τ := by
    simpa only [thetaThreeCusp, z] using
      (UpperHalfPlane.eq_cuspFunction z two_ne_zero
        periodic_comp_ofComplex_jacobiThetaThree)
  have hKτ' : thetaSquareInLambda (modularLambda τ / 16) =
      ellipticFirstKindK0 (modularLambda τ / 16) := by
    simpa only [Function.comp_apply, hXL] using hKτ
  have hcompτ' : thetaSquareInLambda (modularLambda τ / 16) =
      thetaSquareCusp (Function.Periodic.qParam 2 τ) := by
    simpa only [Function.comp_apply, hXL] using hcompτ
  calc
    ellipticFirstKindK0 (modularLambda τ / 16) =
        thetaSquareInLambda (modularLambda τ / 16) := hKτ'.symm
    _ = thetaSquareCusp (Function.Periodic.qParam 2 τ) := hcompτ'
    _ = jacobiThetaThree 0 τ ^ 2 := by unfold thetaSquareCusp; rw [hT]

private theorem ellipticFirstKind_cusp_transport_data {τ : ℂ} (hτ : 0 < τ.im)
    (hK : thetaSquareInLambda =ᶠ[𝓝 (lambdaCusp (Function.Periodic.qParam 2 τ))]
      ellipticFirstKindK0)
    (hcomp : thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 (Function.Periodic.qParam 2 τ)]
      thetaSquareCusp)
    (hXanal : AnalyticAt ℂ lambdaCusp (Function.Periodic.qParam 2 τ))
    (hFanal : AnalyticAt ℂ thetaSquareInLambda
      (lambdaCusp (Function.Periodic.qParam 2 τ))) :
    let q := Function.Periodic.qParam 2 τ
    let x := lambdaCusp q
    x = modularLambda τ / 16 ∧
      thetaSquareCusp q = jacobiThetaThree 0 τ ^ 2 ∧
      ellipticFirstKindK0 x = thetaSquareCusp q ∧
      deriv thetaSquareCusp q = deriv ellipticFirstKindK0 x * deriv lambdaCusp q := by
  dsimp only
  let q := Function.Periodic.qParam 2 τ
  let x := lambdaCusp q
  have hXL : x = modularLambda τ / 16 := by
    dsimp only [x, q]
    exact (lambdaCusp_comp_qParam hτ).self_of_nhds
  have hT : thetaThreeCusp q = jacobiThetaThree 0 τ := by
    dsimp only [q]
    exact (thetaThreeCusp_comp_qParam hτ).self_of_nhds
  have hA : thetaSquareCusp q = jacobiThetaThree 0 τ ^ 2 := by
    unfold thetaSquareCusp
    rw [hT]
  have hKval : ellipticFirstKindK0 x = thetaSquareCusp q := by
    have h1 := hK.self_of_nhds
    have h2 := hcomp.self_of_nhds
    change thetaSquareInLambda x = ellipticFirstKindK0 x at h1
    change thetaSquareInLambda x = thetaSquareCusp q at h2
    rw [← h1, h2]
  have hKder : deriv ellipticFirstKindK0 x = deriv thetaSquareInLambda x := hK.deriv_eq.symm
  have hc := (hFanal.differentiableAt.hasDerivAt.comp q
    hXanal.differentiableAt.hasDerivAt).deriv
  have hc' : deriv (thetaSquareInLambda ∘ lambdaCusp) q =
      deriv thetaSquareInLambda x * deriv lambdaCusp q := by
    simpa only [Function.comp_apply] using hc
  have hchain : deriv thetaSquareCusp q =
      deriv ellipticFirstKindK0 x * deriv lambdaCusp q := by
    rw [← hcomp.deriv_eq, hc', ← hKder]
  exact ⟨hXL, hA, hKval, hchain⟩

private theorem ellipticSecondKindE0_eq_theta_of_cusp_data {τ : ℂ} (hτ : 0 < τ.im)
    (hsmall : ‖16 * lambdaCusp (Function.Periodic.qParam 2 τ)‖ < 1)
    (hTanal : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ))
    (hKval : ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) =
      thetaSquareCusp (Function.Periodic.qParam 2 τ))
    (hchain : deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) =
      deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) *
        deriv lambdaCusp (Function.Periodic.qParam 2 τ)) :
    ellipticSecondKindE0 (modularLambda τ / 16) = ellipticSecondKindTheta τ := by
  have hXL : lambdaCusp (Function.Periodic.qParam 2 τ) = modularLambda τ / 16 :=
    (lambdaCusp_comp_qParam hτ).self_of_nhds
  have hT : thetaThreeCusp (Function.Periodic.qParam 2 τ) = jacobiThetaThree 0 τ :=
    (thetaThreeCusp_comp_qParam hτ).self_of_nhds
  have hA : thetaSquareCusp (Function.Periodic.qParam 2 τ) =
      jacobiThetaThree 0 τ ^ 2 := by
    unfold thetaSquareCusp
    rw [hT]
  have hXe := lambdaCusp_euler hτ
  have hAe := thetaSquareCusp_euler hτ hTanal
  have hNome := nomeDeriv_jacobiThetaThree hτ
  have hAe' : Function.Periodic.qParam 2 τ *
      deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) =
        2 * jacobiThetaThree 0 τ * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ := by
    rw [hAe, hNome]
    ring
  have hT0 := jacobiThetaThree_zero_ne_zero hτ
  rw [← hXL, ellipticSecondKindE0_eq_one_sub_mul_add_deriv hsmall,
    ellipticSecondKindTheta_eq_one_sub_lambda hτ, hKval, hA]
  have hL : modularLambda τ = 16 * lambdaCusp (Function.Periodic.qParam 2 τ) := by
    linear_combination -16 * hXL
  have hcore :
      lambdaCusp (Function.Periodic.qParam 2 τ) *
          (1 - 16 * lambdaCusp (Function.Periodic.qParam 2 τ)) *
          jacobiThetaThree 0 τ ^ 4 *
          deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) =
        2 * jacobiThetaThree 0 τ * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ := by
    calc
      _ = deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) *
          (Function.Periodic.qParam 2 τ *
            deriv lambdaCusp (Function.Periodic.qParam 2 τ)) := by rw [hXe, hA]; ring
      _ = Function.Periodic.qParam 2 τ *
          deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) := by rw [hchain]; ring
      _ = _ := hAe'
  have hcore' :
      lambdaCusp (Function.Periodic.qParam 2 τ) *
          (1 - 16 * lambdaCusp (Function.Periodic.qParam 2 τ)) *
          jacobiThetaThree 0 τ ^ 3 *
          deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) =
        2 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ := by
    apply mul_left_cancel₀ hT0
    linear_combination hcore
  rw [hL]
  field_simp [hT0]
  linear_combination 2 * hcore'

/-- **The cusp-local second-kind theta identity.**  On a genuine neighbourhood of the cusp,
the native second-kind hypergeometric series is the corrected theta expression. -/
theorem eventually_ellipticSecondKindE0_modularLambda_div_sixteen :
    ∀ᶠ τ : ℂ in comap im atTop,
      ellipticSecondKindE0 (modularLambda τ / 16) = ellipticSecondKindTheta τ := by
  have hq : Tendsto (Function.Periodic.qParam 2) (comap im atTop) (𝓝 (0 : ℂ)) :=
    (Function.Periodic.qParam_tendsto two_pos).mono_right nhdsWithin_le_nhds
  have hX0 : Tendsto lambdaCusp (𝓝 0) (𝓝 0) := by
    have hc := analyticAt_cuspFunction_modularLambda_div_sixteen.continuousAt.tendsto
    have hz : UpperHalfPlane.cuspFunction 2
        (fun τ : UpperHalfPlane ↦ modularLambda τ / 16) 0 = 0 := by
      simpa only [lambdaCusp] using lambdaCusp_zero
    simpa only [lambdaCusp, hz] using hc
  have hXq : Tendsto (lambdaCusp ∘ Function.Periodic.qParam 2)
      (comap im atTop) (𝓝 (0 : ℂ)) := hX0.comp hq
  have hKlocal : ∀ᶠ x in 𝓝 (0 : ℂ),
      thetaSquareInLambda =ᶠ[𝓝 x] ellipticFirstKindK0 :=
    thetaSquareInLambda_eq_ellipticFirstKindK0.eventuallyEq_nhds
  have hcompLocal : ∀ᶠ q in 𝓝 (0 : ℂ),
      thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 q] thetaSquareCusp :=
    thetaSquareInLambda_comp_lambdaCusp.eventuallyEq_nhds
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℂ), ‖16 * x‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16)]
      with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simpa [norm_mul] using (mul_lt_mul_of_pos_left hx (by norm_num : (0 : ℝ) < 16))
  have hTan : ∀ᶠ q in 𝓝 (0 : ℂ), AnalyticAt ℂ thetaThreeCusp q :=
    analyticAt_thetaThreeCusp.eventually_analyticAt
  have hXan : ∀ᶠ q in 𝓝 (0 : ℂ), AnalyticAt ℂ lambdaCusp q :=
    analyticAt_cuspFunction_modularLambda_div_sixteen.eventually_analyticAt
  have hFan : ∀ᶠ x in 𝓝 (0 : ℂ), AnalyticAt ℂ thetaSquareInLambda x :=
    analyticAt_thetaSquareInLambda.eventually_analyticAt
  have hu : ∀ᶠ τ : ℂ in comap im atTop, 0 < τ.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  filter_upwards [hXq.eventually hKlocal, hq.eventually hcompLocal,
    hXq.eventually hsmall, hq.eventually hTan, hq.eventually hXan,
    hXq.eventually hFan, hu] with τ hK hcomp hsmallτ hTanal hXanal hFanal hτ
  have hdata := ellipticFirstKind_cusp_transport_data hτ hK hcomp hXanal hFanal
  rcases hdata with ⟨_, _, hKval, hchain⟩
  exact ellipticSecondKindE0_eq_theta_of_cusp_data hτ hsmallτ hTanal hKval hchain

end TauCeti.ModularForm
