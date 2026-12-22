/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativesAtZero
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.HeatEquation
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
public import TauCeti.Analysis.Calculus.Deriv.Parity
public import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.EtaQuotient
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Multiplier
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne

/-!
# The elliptic integral of the second kind as a theta expression

This file develops the corrected elliptic-second-kind identity from the native ordinary
hypergeometric function.  The local power-series functions are kept separate from their analytic
continuation to the upper half-plane, so values outside the disc of convergence are never inferred
from the junk-value convention of the native series.
-/

public section

open Complex
open scoped Manifold MatrixGroups Real UpperHalfPlane

namespace TauCeti.ModularForm

open Filter

/-- Pointwise form of Mathlib's native weight-two Eisenstein cocycle. -/
private theorem E2_smul_eq (γ : SL(2, ℤ)) (z : UpperHalfPlane) :
    EisensteinSeries.E2 (γ • z) =
      UpperHalfPlane.denom γ (z : ℂ) ^ 2 * EisensteinSeries.E2 z -
        (1 / (2 * riemannZeta 2)) *
          (2 * π * I * (γ 1 0 : ℂ)) * UpperHalfPlane.denom γ (z : ℂ) := by
  have h := congrFun (EisensteinSeries.E2_slash_action γ) z
  simp only [ModularForm.SL_slash_apply, EisensteinSeries.D2, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at h
  have hd := UpperHalfPlane.denom_ne_zero γ z
  rw [zpow_neg, zpow_ofNat] at h
  field_simp [hd] at h
  linear_combination h

private theorem conjInvScale_smul_inv_scaleGL_smul (γ : SL(2, ℤ)) (b : ℤ)
    (hb : γ 0 1 = 2 * b) (z : UpperHalfPlane) :
    TauCeti.conjInvScale 2 γ b hb • ((TauCeti.scaleGL 2)⁻¹ • z) =
      (TauCeti.scaleGL 2)⁻¹ • (γ • z) := by
  let δ := TauCeti.conjInvScale 2 γ b hb
  have hc : δ 1 0 = 2 * γ 1 0 := TauCeti.conjInvScale_apply_one_zero 2 γ b hb
  have h := TauCeti.conjScale_smul_scaleGL_smul δ (γ 1 0) hc
    ((TauCeti.scaleGL 2)⁻¹ • z)
  rw [TauCeti.conjScale_conjInvScale, smul_inv_smul] at h
  have h' := congrArg (fun w : UpperHalfPlane ↦ (TauCeti.scaleGL 2)⁻¹ • w) h
  simpa only [inv_smul_smul] using h'.symm

/-- On the principal subgroup `Γ(4)`, the square of theta-three has weight one with trivial
character. -/
theorem jacobiThetaThree_sq_smul_of_mem_Gamma_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 4) (z : UpperHalfPlane) :
    jacobiThetaThree 0 ((γ • z : UpperHalfPlane) : ℂ) ^ 2 =
      UpperHalfPlane.denom γ z * jacobiThetaThree 0 z ^ 2 := by
  have hγm := CongruenceSubgroup.Gamma_mem.mp hγ
  have hb4 : (4 : ℤ) ∣ γ 0 1 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 4).mp hγm.2.1
  have hb2 : (2 : ℤ) ∣ γ 0 1 := (by norm_num : (2 : ℤ) ∣ 4).trans hb4
  obtain ⟨b, hb⟩ := hb2
  let δ := TauCeti.conjInvScale 2 γ b hb
  let w : UpperHalfPlane := (TauCeti.scaleGL 2)⁻¹ • z
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [δ, TauCeti.conjInvScale_apply_one_zero, hγm.2.2.1]
  have hact : δ • w = (TauCeti.scaleGL 2)⁻¹ • (γ • z) :=
    conjInvScale_smul_inv_scaleGL_smul γ b hb z
  have hθ := TauCeti.jacobiTheta_two_mul_smul δ w
  have hj := TauCeti.thetaAutomorphy_sq_of_mem_Gamma0 hδ w
  have hlinear : (δ 1 0 : ℂ) * w + δ 1 1 = UpperHalfPlane.denom γ z := by
    simp only [δ, w, TauCeti.coe_inv_scaleGL_smul]
    simp [UpperHalfPlane.denom, TauCeti.conjInvScale_apply_one_zero]
    ring
  have hchar : (ZMod.χ₄ (δ 1 1 : ZMod 4) : ℂ) = 1 := by
    simp [δ, hγm.2.2.2]
  rw [hchar, one_mul, hlinear] at hj
  rw [hact, TauCeti.coe_inv_scaleGL_smul, TauCeti.coe_inv_scaleGL_smul] at hθ
  simp only [TauCeti.jacobiThetaThree_zero] at hθ ⊢
  have hθ' : jacobiTheta ((γ • z : UpperHalfPlane) : ℂ) =
      TauCeti.thetaAutomorphy δ w * jacobiTheta (z : ℂ) := by
    convert hθ using 1 <;> ring_nf
  rw [hθ', mul_pow, hj]

/-- The level-four combination of native weight-two Eisenstein series occurring in the
second-kind identity. -/
noncomputable def secondKindE2Polynomial (z : UpperHalfPlane) : ℂ :=
  5 * EisensteinSeries.E2 z -
    EisensteinSeries.E2 ((TauCeti.scaleGL 2)⁻¹ • z) -
    4 * EisensteinSeries.E2 (TauCeti.scaleGL 2 • z)

theorem secondKindE2Polynomial_apply (z : UpperHalfPlane) :
    secondKindE2Polynomial z =
      5 * EisensteinSeries.E2 z -
        EisensteinSeries.E2 ⟨(z : ℂ) / 2, by simpa using div_pos z.im_pos two_pos⟩ -
        4 * EisensteinSeries.E2 ⟨2 * (z : ℂ), by simpa using mul_pos two_pos z.im_pos⟩ := by
  unfold secondKindE2Polynomial
  congr 3
  · apply UpperHalfPlane.ext
    simp
  · apply UpperHalfPlane.ext
    simp

/-- The native E2 polynomial is holomorphic on the upper half-plane. -/
theorem mdifferentiable_secondKindE2Polynomial :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) secondKindE2Polynomial := by
  unfold secondKindE2Polynomial
  have hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : UpperHalfPlane ↦ TauCeti.scaleGL 2 • z) :=
    UpperHalfPlane.mdifferentiable_smul TauCeti.val_det_scaleGL_pos
  have hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : UpperHalfPlane ↦ (TauCeti.scaleGL 2)⁻¹ • z) :=
    UpperHalfPlane.mdifferentiable_smul (by simp)
  exact ((mdifferentiable_const.mul E2_mdifferentiable).sub
    (E2_mdifferentiable.comp hi)).sub
      (mdifferentiable_const.mul (E2_mdifferentiable.comp hs))

/-- The E2 polynomial has exactly the ordinary weight-two Eisenstein anomaly on `Γ(4)`. -/
theorem secondKindE2Polynomial_smul_of_mem_Gamma_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 4) (z : UpperHalfPlane) :
    secondKindE2Polynomial (γ • z) =
      UpperHalfPlane.denom γ z ^ 2 * secondKindE2Polynomial z -
        (1 / (2 * riemannZeta 2)) * (2 * π * I * (γ 1 0 : ℂ)) *
          UpperHalfPlane.denom γ z := by
  have hγm := CongruenceSubgroup.Gamma_mem.mp hγ
  have hb4 : (4 : ℤ) ∣ γ 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 4).mp hγm.2.1
  have hc4 : (4 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp hγm.2.2.1
  obtain ⟨b, hb⟩ := ((by norm_num : (2 : ℤ) ∣ 4).trans hb4)
  obtain ⟨c, hc⟩ := ((by norm_num : (2 : ℤ) ∣ 4).trans hc4)
  let δh := TauCeti.conjInvScale 2 γ b hb
  let δd := TauCeti.conjScale 2 γ c hc
  let wh : UpperHalfPlane := (TauCeti.scaleGL 2)⁻¹ • z
  let wd : UpperHalfPlane := TauCeti.scaleGL 2 • z
  have hacth : δh • wh = (TauCeti.scaleGL 2)⁻¹ • (γ • z) :=
    conjInvScale_smul_inv_scaleGL_smul γ b hb z
  have hactd : δd • wd = TauCeti.scaleGL 2 • (γ • z) :=
    TauCeti.conjScale_smul_scaleGL_smul γ c hc z
  have hdenh : UpperHalfPlane.denom δh wh = UpperHalfPlane.denom γ z := by
    simp only [δh, wh, TauCeti.coe_inv_scaleGL_smul]
    simp [UpperHalfPlane.denom]
    ring
  have hdend : UpperHalfPlane.denom δd wd = UpperHalfPlane.denom γ z :=
    TauCeti.denom_conjScale_scaleGL_smul γ c hc z
  have h0 := E2_smul_eq γ z
  have hh := E2_smul_eq δh wh
  have hd := E2_smul_eq δd wd
  rw [hacth, hdenh] at hh
  rw [hactd, hdend] at hd
  have hδh10 : δh 1 0 = 2 * γ 1 0 := TauCeti.conjInvScale_apply_one_zero 2 γ b hb
  rw [hδh10] at hh
  push_cast at hh
  have hδd10 : δd 1 0 = c := by simp [δd]
  rw [hδd10] at hd
  rw [secondKindE2Polynomial, secondKindE2Polynomial, h0, hh, hd]
  have hcc : (γ 1 0 : ℂ) = 2 * (c : ℂ) := by exact_mod_cast hc
  rw [hcc]
  ring

/-- The second derivative of the square of a function which is `C²` at `x`. -/
theorem iteratedDeriv_two_fun_sq (f : ℂ → ℂ) {x : ℂ} (cf : ContDiffAt ℂ 2 f x) :
    iteratedDeriv 2 (fun z ↦ f z ^ 2) x =
      2 * f x * iteratedDeriv 2 f x + 2 * deriv f x ^ 2 := by
  simp only [pow_two]
  rw [iteratedDeriv_two_fun_mul cf cf]
  ring

/-- The second elliptic-variable logarithmic derivatives of theta-four and theta-three differ
by the fourth power of theta-two. -/
theorem thetaFour_second_ratio_sub_thetaThree_second_ratio {τ : ℂ}
    (hτ : 0 < τ.im) :
    iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0 / jacobiThetaFour 0 τ -
        iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / jacobiThetaThree 0 τ =
      jacobiThetaTwo 0 τ ^ 4 := by
  let θ₁ : ℂ → ℂ := fun z ↦ jacobiThetaOne z τ
  let θ₂ : ℂ → ℂ := fun z ↦ jacobiThetaTwo z τ
  let θ₃ : ℂ → ℂ := fun z ↦ jacobiThetaThree z τ
  let θ₄ : ℂ → ℂ := fun z ↦ jacobiThetaFour z τ
  have c₁ : ContDiffAt ℂ 2 θ₁ 0 := (differentiable_jacobiThetaOne hτ).contDiff.contDiffAt
  have c₃ : ContDiffAt ℂ 2 θ₃ 0 := (differentiable_jacobiThetaThree hτ).contDiff.contDiffAt
  have c₄ : ContDiffAt ℂ 2 θ₄ 0 := (differentiable_jacobiThetaFour hτ).contDiff.contDiffAt
  have hEq : (fun z ↦ θ₄ 0 ^ 2 * θ₃ z ^ 2) =
      fun z ↦ θ₃ 0 ^ 2 * θ₄ z ^ 2 - θ₂ 0 ^ 2 * θ₁ z ^ 2 := by
    funext z
    have h := jacobiThetaThree_add_mul_jacobiThetaThree_sub z 0 τ
    simp only [add_zero, sub_zero] at h
    dsimp only [θ₁, θ₂, θ₃, θ₄]
    linear_combination h
  have cR1 : ContDiffAt ℂ 2 (fun z ↦ θ₃ 0 ^ 2 * θ₄ z ^ 2) 0 := by fun_prop
  have cR2 : ContDiffAt ℂ 2 (fun z ↦ θ₂ 0 ^ 2 * θ₁ z ^ 2) 0 := by fun_prop
  have h := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 2 f 0) hEq
  rw [iteratedDeriv_fun_sub cR1 cR2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_fun_sq θ₃ c₃, iteratedDeriv_two_fun_sq θ₄ c₄,
    iteratedDeriv_two_fun_sq θ₁ c₁] at h
  have e₃ : Function.Even θ₃ := fun z ↦ jacobiThetaThree_neg z τ
  have e₄ : Function.Even θ₄ := fun z ↦ jacobiThetaFour_neg z τ
  have hd₃ : deriv θ₃ 0 = 0 := e₃.deriv_zero
  have hd₄ : deriv θ₄ 0 = 0 := e₄.deriv_zero
  have hθ₁ : θ₁ 0 = 0 := jacobiThetaOne_zero τ
  have hd₁ : deriv θ₁ 0 = θ₂ 0 * θ₃ 0 * θ₄ 0 := by
    simpa only [θ₁, θ₂, θ₃, θ₄] using deriv_jacobiThetaOne_zero τ
  rw [hd₃, hd₄, hθ₁, hd₁] at h
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  dsimp only [θ₁, θ₂, θ₃, θ₄] at h
  field_simp [h3, h4]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h3) h4)
  linear_combination -h

/-- The nome derivative of the modular lambda function, in the normalization
`D = (π i)⁻¹ d/dτ`. -/
theorem nomeDeriv_modularLambda {τ : ℂ} (hτ : 0 < τ.im) :
    (π * I)⁻¹ * deriv modularLambda τ =
      modularLambda τ * jacobiThetaFour 0 τ ^ 4 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have hD3 := TauCeti.hasDerivAt_jacobiThetaThree_snd 0 hτ.ne'
  have hD4 := TauCeti.hasDerivAt_jacobiThetaFour_snd 0 hτ.ne'
  have hratio := thetaFour_second_ratio_sub_thetaThree_second_ratio hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hratio' :
      iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0 * jacobiThetaThree 0 τ -
          jacobiThetaFour 0 τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 =
        jacobiThetaFour 0 τ * jacobiThetaThree 0 τ * jacobiThetaTwo 0 τ ^ 4 := by
    field_simp [h3, h4] at hratio
    linear_combination hratio
  simp only [iteratedDeriv_eq_iterate] at hratio'
  have hlocal : HasDerivAt
      (fun σ ↦ 1 - (jacobiThetaFour 0 σ / jacobiThetaThree 0 σ) ^ 4)
      (π * I * (modularLambda τ * jacobiThetaFour 0 τ ^ 4)) τ := by
    convert (hasDerivAt_const (x := τ) (c := (1 : ℂ))).sub ((hD4.div hD3 h3).pow 4) using 1
    rw [modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four hτ]
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp [h3]
    linear_combination -π * I * jacobiThetaFour 0 τ ^ 3 * hratio'
  have hupper : ∀ᶠ σ in nhds τ, 0 < σ.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hτ
  have heq : modularLambda =ᶠ[nhds τ]
      fun σ ↦ 1 - (jacobiThetaFour 0 σ / jacobiThetaThree 0 σ) ^ 4 := by
    filter_upwards [hupper] with σ hσ
    calc
      modularLambda σ = 1 - (1 - modularLambda σ) := by ring
      _ = 1 - (jacobiThetaFour 0 σ / jacobiThetaThree 0 σ) ^ 4 := by
        rw [one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hσ]
  have hm := hlocal.congr_of_eventuallyEq heq
  rw [hm.deriv]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp]

/-- The normalized complete elliptic integral of the first kind in the variable `x`, on its native
power-series disc. -/
@[expose] noncomputable def ellipticFirstKindK0 (x : ℂ) : ℂ :=
  ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x)

theorem ellipticFirstKindK0_apply (x : ℂ) :
    ellipticFirstKindK0 x = ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * x) := rfl

@[simp] theorem ellipticFirstKindK0_zero : ellipticFirstKindK0 0 = 1 := by
  norm_num [ellipticFirstKindK0]

theorem analyticAt_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    AnalyticAt ℂ ellipticFirstKindK0 x := by
  unfold ellipticFirstKindK0
  exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
    (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)).comp (by fun_prop)

/-- The normalized complete elliptic integral of the second kind in the variable `x`, on its
native power-series disc. -/
noncomputable def ellipticSecondKindE0 (x : ℂ) : ℂ :=
  ₂F₁ (-1 / 2 : ℂ) (1 / 2) 1 (16 * x)

/-- The complete convergent coefficient identity for `ellipticFirstKindK0` on `‖16x‖ < 1`. -/
theorem hasSum_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasSum
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n •
        (16 * x) ^ n)
      (ellipticFirstKindK0 x) := by
  simpa only [ellipticFirstKindK0] using
    (TauCeti.hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 hx)

/-- The roadmap normalization of the first-kind series: its coefficient of `x ^ n` is the
square of the central binomial coefficient. -/
theorem hasSum_centralBinom_sq_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasSum (fun n : ℕ ↦ (n.centralBinom : ℂ) ^ 2 * x ^ n) (ellipticFirstKindK0 x) := by
  have h := TauCeti.hasSum_multichoose_sq_mul_pow (a := (2 : ℂ)⁻¹) hx
  convert h using 1
  · funext n
    rw [TauCeti.Ring.multichoose_inv_two]
    field_simp
    have hpow : ((4 : ℂ) ^ n) ^ 2 = 16 ^ n := by
      calc
        ((4 : ℂ) ^ n) ^ 2 = (4 ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
        _ = 16 ^ n := by norm_num
    rw [hpow, mul_pow]
    ring
  · norm_num [ellipticFirstKindK0]

/-- The complete convergent coefficient identity for `ellipticSecondKindE0` on `‖16x‖ < 1`. -/
theorem hasSum_ellipticSecondKindE0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasSum
      (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (-1 / 2 : ℂ) (1 / 2) 1 n •
        (16 * x) ^ n)
      (ellipticSecondKindE0 x) := by
  simpa only [ellipticSecondKindE0] using
    (TauCeti.hasSum_ordinaryHypergeometric (-1 / 2 : ℂ) (1 / 2) 1 hx)

/-- The real boundary consumer at the origin. -/
@[simp]
theorem ellipticSecondKindE0_zero : ellipticSecondKindE0 0 = 1 := by
  norm_num [ellipticSecondKindE0]

private theorem one_ne_neg_natCast (j : ℕ) : (1 : ℂ) ≠ -j := by
  exact_mod_cast (by omega : (1 : ℤ) ≠ -(j : ℤ))

private theorem regularizedGaussHGFun_one_eq (a b z : ℂ) :
    regularizedGaussHGFun a b 1 z = ₂F₁ a b 1 z := by
  simpa using
    (Gamma_mul_regularizedGaussHGFun (a := a) (b := b) (c := 1) (z := z) one_ne_neg_natCast)

private theorem regularizedGaussHGFun_one_fun_eq (a b : ℂ) :
    regularizedGaussHGFun a b 1 = ₂F₁ a b 1 := by
  ext z
  exact regularizedGaussHGFun_one_eq a b z

/-- The native contiguous-derivative identity relating the two hypergeometric series. -/
theorem ellipticSecondKind_hypergeometric_identity {z : ℂ} (hz : ‖z‖ < 1) :
    ₂F₁ (-1 / 2 : ℂ) (1 / 2) 1 z =
      (1 - z) * (₂F₁ (1 / 2 : ℂ) (1 / 2) 1 z +
        2 * z * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) z) := by
  have h := mul_one_sub_mul_deriv_regularizedGaussHGFun
    (1 / 2 : ℂ) (1 / 2) 1 hz
  rw [regularizedGaussHGFun_one_fun_eq, regularizedGaussHGFun_one_eq] at h
  rw [TauCeti.ordinaryHypergeometric_symm (-1 / 2 : ℂ) (1 / 2)]
  norm_num at h ⊢
  linear_combination -2 * h

theorem hasDerivAt_ellipticFirstKindK0 {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasDerivAt ellipticFirstKindK0
      (16 * deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x)) x := by
  have hF : HasDerivAt (₂F₁ (1 / 2 : ℂ) (1 / 2) 1)
      (deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x)) (16 * x) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
      (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)).differentiableAt.hasDerivAt
  unfold ellipticFirstKindK0
  convert hF.comp x (hasDerivAt_const_mul (x := x) 16) using 1
  · funext y
    simp only [Function.comp_apply]
  · ring

/-- A native analytic primitive of `ellipticFirstKindK0` on its disc.  The formula is the
hypergeometric Euler operator, normalized so that its derivative in `x` is exactly `K0(x)`. -/
noncomputable def ellipticFirstKindPrimitive (x : ℂ) : ℂ :=
  (16 * x) * (1 - 16 * x) *
    deriv (₂F₁ (1 / 2 : ℂ) (1 / 2) 1) (16 * x) / 4

private theorem hasDerivAt_ellipticFirstKindPrimitive {x : ℂ} (hx : ‖16 * x‖ < 1) :
    HasDerivAt ellipticFirstKindPrimitive (ellipticFirstKindK0 x) x := by
  let F : ℂ → ℂ := ₂F₁ (1 / 2 : ℂ) (1 / 2) 1
  let P : ℂ → ℂ := fun z ↦ z * (1 - z) * deriv F z / 4
  have hF : AnalyticAt ℂ F (16 * x) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1
      (16 * x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hP : HasDerivAt P
      (((1 - 2 * (16 * x)) * deriv F (16 * x) +
        (16 * x) * (1 - 16 * x) * deriv (deriv F) (16 * x)) / 4) (16 * x) := by
    have hz : HasDerivAt (fun z : ℂ ↦ z) 1 (16 * x) := hasDerivAt_id (16 * x)
    have ho : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) (16 * x) :=
      by
        convert (hasDerivAt_const (x := 16 * x) (c := (1 : ℂ))).sub hz using 1
        simp
    have hd : HasDerivAt (fun z : ℂ ↦ deriv F z) (deriv (deriv F) (16 * x)) (16 * x) :=
      hF.deriv.differentiableAt.hasDerivAt
    convert ((hz.mul ho).mul hd).div_const 4 using 1
    simp only [Pi.mul_apply]
    ring
  have hode := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one
    (1 / 2 : ℂ) (1 / 2) 1 (fun k h ↦ by
      have hk : (k : ℂ) + 1 = 0 := by linear_combination h
      exact Nat.cast_add_one_ne_zero k hk) hx
  change (16 * x) * (1 - 16 * x) * deriv (deriv F) (16 * x) +
      (1 - ((1 / 2 : ℂ) + 1 / 2 + 1) * (16 * x)) * deriv F (16 * x) -
        (1 / 2 : ℂ) * (1 / 2) * F (16 * x) = 0 at hode
  norm_num at hode
  have hP' : HasDerivAt P (F (16 * x) / 16) (16 * x) := by
    convert hP using 1
    linear_combination -hode / 4
  have hcomp := hP'.comp x (hasDerivAt_const_mul (x := x) 16)
  have hfun : P ∘ (fun y : ℂ ↦ 16 * y) = ellipticFirstKindPrimitive := by
    funext y
    rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  simp only [ellipticFirstKindK0, F]
  ring

/-- The complex straight-segment integral from `0` to `x`.  The real parameter `t ∈ [0,1]`
traverses the segment as `t * x`, so this definition is meaningful without choosing an order on
the complex numbers. -/
noncomputable def ellipticFirstKindIntegral (x : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, x * ellipticFirstKindK0 ((t : ℂ) * x)

private theorem norm_sixteen_real_mul_lt_one {x : ℂ} (hx : ‖16 * x‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖16 * ((t : ℂ) * x)‖ < 1 := by
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  rw [show (16 : ℂ) * ((t : ℂ) * x) = (t : ℂ) * (16 * x) by ring, norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
  calc
    t * ‖16 * x‖ ≤ 1 * ‖16 * x‖ := mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg _)
    _ < 1 := by simpa using hx

/-- The straight-segment integral is the analytic primitive furnished by Gauss's equation. -/
theorem ellipticFirstKindIntegral_eq_primitive {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticFirstKindIntegral x = ellipticFirstKindPrimitive x := by
  let p : ℝ → ℂ := fun t ↦ ellipticFirstKindPrimitive ((t : ℂ) * x)
  let f : ℝ → ℂ := fun t ↦ x * ellipticFirstKindK0 ((t : ℂ) * x)
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt p (f t) t := by
    have hprim := hasDerivAt_ellipticFirstKindPrimitive (norm_sixteen_real_mul_lt_one hx ht)
    have hline : HasDerivAt (fun z : ℂ ↦ z * x) x t :=
      by
        convert (hasDerivAt_id (t : ℂ)).mul_const x using 1
        all_goals simp
    have h := (hprim.comp (t : ℂ) hline).comp_ofReal
    convert h using 1
    · rfl
    · ring
  have hf : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := fun t ht ↦ by
    have hK := hasDerivAt_ellipticFirstKindK0 (norm_sixteen_real_mul_lt_one hx ht)
    have hline : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * x) t := by fun_prop
    have hcomp : ContinuousAt (fun s : ℝ ↦ ellipticFirstKindK0 ((s : ℂ) * x)) t :=
      ContinuousAt.comp' (f := fun s : ℝ ↦ (s : ℂ) * x) hK.continuousAt hline
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hp hf.intervalIntegrable
  rw [ellipticFirstKindIntegral]
  change (∫ t : ℝ in 0..1, f t) = _
  rw [hFTC]
  simp only [p, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    ellipticFirstKindPrimitive]
  ring

/-- On the genuine disc of convergence, the second-kind series is obtained from the first-kind
series and its derivative. -/
theorem ellipticSecondKindE0_eq_one_sub_mul_add_deriv {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticSecondKindE0 x =
      (1 - 16 * x) * (ellipticFirstKindK0 x + 2 * x * deriv ellipticFirstKindK0 x) := by
  rw [(hasDerivAt_ellipticFirstKindK0 hx).deriv]
  unfold ellipticSecondKindE0 ellipticFirstKindK0
  convert ellipticSecondKind_hypergeometric_identity hx using 1
  ring

/-- **The local second-kind integral identity.**  On the actual disc of convergence,
`E0(x) = (1 - 16x) K0(x) + 8 ∫₀ˣ K0`, where the integral is along the straight complex segment. -/
theorem ellipticSecondKindE0_eq_one_sub_mul_add_integral {x : ℂ} (hx : ‖16 * x‖ < 1) :
    ellipticSecondKindE0 x =
      (1 - 16 * x) * ellipticFirstKindK0 x + 8 * ellipticFirstKindIntegral x := by
  rw [ellipticSecondKindE0_eq_one_sub_mul_add_deriv hx,
    ellipticFirstKindIntegral_eq_primitive hx, (hasDerivAt_ellipticFirstKindK0 hx).deriv]
  unfold ellipticFirstKindPrimitive
  ring

/-- Differentiation with respect to the nome `q = exp (π i τ)`: this is the operator
`q d/dq = (π i)⁻¹ d/dτ`. -/
@[expose] noncomputable def nomeDeriv (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (π * I)⁻¹ * deriv f τ

private theorem logDeriv_eta_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (fun σ : ℂ ↦ ModularForm.eta (σ / 2)) τ =
      (π * I / 12 * EisensteinSeries.E2
        ⟨τ / 2, by simpa using div_pos hτ two_pos⟩) / 2 := by
  have heta := ModularForm.logDeriv_eta_eq_E2
    ⟨τ / 2, by simpa using div_pos hτ two_pos⟩
  rw [show (fun σ : ℂ ↦ ModularForm.eta (σ / 2)) =
      ModularForm.eta ∘ fun σ : ℂ ↦ σ / 2 by rfl,
    logDeriv_comp (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (by simpa using div_pos hτ two_pos)) (by fun_prop), heta, deriv_div_const]
  simp only [deriv_id'']
  ring

private theorem logDeriv_eta_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (fun σ : ℂ ↦ ModularForm.eta (2 * σ)) τ =
      2 * (π * I / 12 * EisensteinSeries.E2
        ⟨2 * τ, by simpa using mul_pos two_pos hτ⟩) := by
  have heta := ModularForm.logDeriv_eta_eq_E2
    ⟨2 * τ, by simpa using mul_pos two_pos hτ⟩
  rw [show (fun σ : ℂ ↦ ModularForm.eta (2 * σ)) =
      ModularForm.eta ∘ fun σ : ℂ ↦ 2 * σ by rfl,
    logDeriv_comp (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (by simpa using mul_pos two_pos hτ)) (by fun_prop), heta]
  simp
  ring

private theorem logDeriv_jacobiThetaThree_eq_E2 {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ =
      π * I / 12 * (5 * EisensteinSeries.E2 ⟨τ, hτ⟩ -
        EisensteinSeries.E2 ⟨τ / 2, by simpa using div_pos hτ two_pos⟩ -
        4 * EisensteinSeries.E2 ⟨2 * τ, by simpa using mul_pos two_pos hτ⟩) := by
  let f : ℂ → ℂ := fun σ ↦ jacobiThetaThree 0 σ
  let a : ℂ → ℂ := ModularForm.eta
  let b : ℂ → ℂ := fun σ ↦ ModularForm.eta (σ / 2)
  let c : ℂ → ℂ := fun σ ↦ ModularForm.eta (2 * σ)
  have hupper : ∀ᶠ σ in nhds τ, 0 < σ.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hτ
  have heq : f =ᶠ[nhds τ] fun σ ↦ a σ ^ 5 / (b σ ^ 2 * c σ ^ 2) := by
    filter_upwards [hupper] with σ hσ
    have h := TauCeti.jacobiTheta_two_mul_eq_eta_div
      (τ := σ / 2) (by simpa using div_pos hσ two_pos)
    dsimp only [f, a, b, c]
    rw [TauCeti.jacobiThetaThree_zero]
    change jacobiTheta σ =
      ModularForm.eta σ ^ 5 /
        (ModularForm.eta (σ / 2) ^ 2 * ModularForm.eta (2 * σ) ^ 2)
    simpa [show 2 * (σ / 2) = σ by ring, show 4 * (σ / 2) = 2 * σ by ring] using h
  have ha0 : a τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hb0 : b τ ≠ 0 := ModularForm.eta_ne_zero (by simpa using div_pos hτ two_pos)
  have hc0 : c τ ≠ 0 := ModularForm.eta_ne_zero (by simpa using mul_pos two_pos hτ)
  have hda : DifferentiableAt ℂ a τ :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ
  have hdb : DifferentiableAt ℂ b τ := by
    exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (by simpa using div_pos hτ two_pos)).comp τ (by fun_prop)
  have hdc : DifferentiableAt ℂ c τ := by
    exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (by simpa using mul_pos two_pos hτ)).comp τ (by fun_prop)
  have hla : logDeriv a τ = π * I / 12 * EisensteinSeries.E2 ⟨τ, hτ⟩ := by
    exact ModularForm.logDeriv_eta_eq_E2 ⟨τ, hτ⟩
  have hlb : logDeriv b τ =
      (π * I / 12 * EisensteinSeries.E2
        ⟨τ / 2, by simpa using div_pos hτ two_pos⟩) / 2 := logDeriv_eta_div_two hτ
  have hlc : logDeriv c τ =
      2 * (π * I / 12 * EisensteinSeries.E2
        ⟨2 * τ, by simpa using mul_pos two_pos hτ⟩) := logDeriv_eta_two_mul hτ
  have hlog := (logDeriv_congr_nhds heq).self_of_nhds
  have hdiv := logDeriv_fun_div (f := fun σ ↦ a σ ^ 5)
    (g := fun σ ↦ b σ ^ 2 * c σ ^ 2) τ (pow_ne_zero 5 ha0)
    (mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 hc0))
    (hda.pow 5) ((hdb.pow 2).mul (hdc.pow 2))
  have hmul := logDeriv_fun_mul (f := fun σ ↦ b σ ^ 2) (g := fun σ ↦ c σ ^ 2) τ
    (pow_ne_zero 2 hb0) (pow_ne_zero 2 hc0) (hdb.pow 2) (hdc.pow 2)
  have hpowa := logDeriv_fun_pow hda 5
  have hpowb := logDeriv_fun_pow hdb 2
  have hpowc := logDeriv_fun_pow hdc 2
  rw [hdiv, hpowa, hmul, hpowb, hpowc, hla, hlb, hlc] at hlog
  simpa only [f] using (show _ from hlog.trans (by ring))

/-- The theta derivative in the continuation is an explicit polynomial in native weight-two
Eisenstein series at `τ`, `τ / 2`, and `2τ`. -/
theorem nomeDeriv_jacobiThetaThree_eq_E2 {τ : ℂ} (hτ : 0 < τ.im) :
    nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ =
      ((5 * EisensteinSeries.E2 ⟨τ, hτ⟩ -
        EisensteinSeries.E2 ⟨τ / 2, by simpa using div_pos hτ two_pos⟩ -
        4 * EisensteinSeries.E2 ⟨2 * τ, by simpa using mul_pos two_pos hτ⟩) / 12) *
          jacobiThetaThree 0 τ := by
  have hlog := logDeriv_jacobiThetaThree_eq_E2 hτ
  rw [logDeriv_apply] at hlog
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [div_eq_iff h3] at hlog
  rw [nomeDeriv, hlog]
  field_simp [hpi, I_ne_zero]

/-- The heat equation identifies the nome derivative of the theta constant with its second
elliptic-variable derivative. -/
theorem nomeDeriv_jacobiThetaThree {τ : ℂ} (hτ : 0 < τ.im) :
    nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ =
      -iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / 4 := by
  rw [nomeDeriv, (TauCeti.hasDerivAt_jacobiThetaThree_snd 0 hτ.ne').deriv,
    iteratedDeriv_eq_iterate]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp]

/-- The global theta expression which analytically continues the local second-kind integral to
the upper half-plane.  The denominator does not vanish there. -/
noncomputable def ellipticSecondKindTheta (τ : ℂ) : ℂ :=
  (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ ^ 4 +
      4 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ) /
    jacobiThetaThree 0 τ ^ 3

private theorem jacobiThetaThree_add_two (z τ : ℂ) :
    jacobiThetaThree z (τ + 2) = jacobiThetaThree z τ := by
  rw [TauCeti.jacobiThetaThree_def, TauCeti.jacobiThetaThree_def, jacobiTheta₂_add_right]

private theorem jacobiThetaFour_add_two (z τ : ℂ) :
    jacobiThetaFour z (τ + 2) = jacobiThetaFour z τ := by
  rw [TauCeti.jacobiThetaFour_def, TauCeti.jacobiThetaFour_def, jacobiTheta₂_add_right]

/-- The global continuation has period `2` (hence in particular the required period `4`). -/
theorem ellipticSecondKindTheta_add_two (τ : ℂ) :
    ellipticSecondKindTheta (τ + 2) = ellipticSecondKindTheta τ := by
  let f : ℂ → ℂ := fun σ ↦ jacobiThetaThree 0 σ
  let g : ℂ → ℂ := fun σ ↦ jacobiThetaFour 0 σ
  have hf : Function.Periodic f 2 := fun σ ↦ jacobiThetaThree_add_two 0 σ
  have hg : Function.Periodic g 2 := fun σ ↦ jacobiThetaFour_add_two 0 σ
  have hD : Function.Periodic (nomeDeriv f) 2 := fun σ ↦ by
    rw [nomeDeriv, nomeDeriv, (hf.deriv σ)]
  change (f (τ + 2) * g (τ + 2) ^ 4 + 4 * nomeDeriv f (τ + 2)) / f (τ + 2) ^ 3 =
    (f τ * g τ ^ 4 + 4 * nomeDeriv f τ) / f τ ^ 3
  rw [hf τ, hg τ, hD τ]

/-- The period-four form used by the principal congruence subgroup `Γ(4)`. -/
theorem ellipticSecondKindTheta_add_four (τ : ℂ) :
    ellipticSecondKindTheta (τ + 4) = ellipticSecondKindTheta τ := by
  rw [show τ + 4 = (τ + 2) + 2 by ring, ellipticSecondKindTheta_add_two,
    ellipticSecondKindTheta_add_two]

/-- An equivalent form of the corrected theta expression in which the modular invariant `λ` is
separated from the derivative anomaly. -/
theorem ellipticSecondKindTheta_eq_one_sub_lambda {τ : ℂ} (hτ : 0 < τ.im) :
    ellipticSecondKindTheta τ =
      (1 - modularLambda τ) * jacobiThetaThree 0 τ ^ 2 +
        4 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ / jacobiThetaThree 0 τ ^ 3 := by
  rw [ellipticSecondKindTheta,
    one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ]
  field_simp [jacobiThetaThree_zero_ne_zero hτ]

/-- The corrected continuation as the requested native `E2` polynomial divided by the
weight-one theta square. -/
theorem ellipticSecondKindTheta_eq_E2_polynomial {τ : ℂ} (hτ : 0 < τ.im) :
    ellipticSecondKindTheta τ =
      (jacobiThetaFour 0 τ ^ 4 +
        (5 * EisensteinSeries.E2 ⟨τ, hτ⟩ -
          EisensteinSeries.E2 ⟨τ / 2, by simpa using div_pos hτ two_pos⟩ -
          4 * EisensteinSeries.E2 ⟨2 * τ, by simpa using mul_pos two_pos hτ⟩) / 3) /
        jacobiThetaThree 0 τ ^ 2 := by
  rw [ellipticSecondKindTheta, nomeDeriv_jacobiThetaThree_eq_E2 hτ]
  field_simp [jacobiThetaThree_zero_ne_zero hτ]
  ring

/-- The continuation split into a genuine weight-one term and the native E2 anomaly term. -/
theorem ellipticSecondKindTheta_eq_lambda_add_E2 (z : UpperHalfPlane) :
    ellipticSecondKindTheta z =
      (1 - modularLambda z) * jacobiThetaThree 0 z ^ 2 +
        (secondKindE2Polynomial z / 3) / jacobiThetaThree 0 z ^ 2 := by
  rw [ellipticSecondKindTheta_eq_one_sub_lambda z.im_pos,
    nomeDeriv_jacobiThetaThree_eq_E2 z.im_pos, secondKindE2Polynomial_apply]
  field_simp [jacobiThetaThree_zero_ne_zero z.im_pos]
  ring

/-- The actual weight-one quasimodular law on `Γ(4)`, with the anomaly written explicitly. -/
theorem ellipticSecondKindTheta_smul_of_mem_Gamma_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 4) (z : UpperHalfPlane) :
    ellipticSecondKindTheta ((γ • z : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.denom γ z * ellipticSecondKindTheta z +
        2 * (γ 1 0 : ℂ) / (π * I * jacobiThetaThree 0 z ^ 2) := by
  have hLam :=
    modularLambda_smul (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num : 2 ∣ 4) hγ) z
  have hθ := jacobiThetaThree_sq_smul_of_mem_Gamma_four hγ z
  have hP := secondKindE2Polynomial_smul_of_mem_Gamma_four hγ z
  rw [ellipticSecondKindTheta_eq_lambda_add_E2,
    ellipticSecondKindTheta_eq_lambda_add_E2, hLam, hθ, hP, riemannZeta_two]
  have hden := UpperHalfPlane.denom_ne_zero γ z
  have h3 := jacobiThetaThree_zero_ne_zero z.im_pos
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hden, h3, hpi, I_ne_zero]
  ring_nf
  simp [I_sq]

/-- Restriction of the same quasimodular law to `Γ(12)` through the actual subgroup
containment. -/
theorem ellipticSecondKindTheta_smul_of_mem_Gamma_twelve {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 12) (z : UpperHalfPlane) :
    ellipticSecondKindTheta ((γ • z : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.denom γ z * ellipticSecondKindTheta z +
        2 * (γ 1 0 : ℂ) / (π * I * jacobiThetaThree 0 z ^ 2) :=
  ellipticSecondKindTheta_smul_of_mem_Gamma_four
    (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num : 4 ∣ 12) hγ) z

private theorem mdifferentiable_jacobiThetaThree_zero :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) := by
  convert mdifferentiable_jacobiTheta using 1
  funext z
  exact TauCeti.jacobiThetaThree_zero z

private theorem isBoundedAtImInfty_jacobiThetaThree_zero :
    UpperHalfPlane.IsBoundedAtImInfty
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) := by
  rw [show (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) =
      fun z : UpperHalfPlane ↦ jacobiTheta z by
    funext z
    exact TauCeti.jacobiThetaThree_zero z]
  exact (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp
    UpperHalfPlane.tendsto_coe_atImInfty).isBigO_one ℝ

/-- The theta continuation is holomorphic on the whole upper half-plane. -/
theorem mdifferentiable_ellipticSecondKindTheta :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z) := by
  have htheta := mdifferentiable_jacobiThetaThree_zero
  rw [show (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z) =
      fun z : UpperHalfPlane ↦ (1 - modularLambda z) * jacobiThetaThree 0 z ^ 2 +
        (secondKindE2Polynomial z / 3) / jacobiThetaThree 0 z ^ 2 by
          funext z
          exact ellipticSecondKindTheta_eq_lambda_add_E2 z]
  have hpolydiv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : UpperHalfPlane ↦ secondKindE2Polynomial z / 3) :=
    mdifferentiable_secondKindE2Polynomial.div mdifferentiable_const (fun _ ↦ by norm_num)
  exact ((mdifferentiable_const.sub mdifferentiable_modularLambda).mul (htheta.pow 2)).add
    (hpolydiv.div (htheta.pow 2)
      (fun z ↦ pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero z.im_pos)))

private noncomputable def e2QCoeff (n : ℕ) : ℂ :=
  if n = 0 then 1 else -24 * ArithmeticFunction.sigma 1 n

private noncomputable def e2DilatedQCoeff (r n : ℕ) : ℂ :=
  if r ∣ n then e2QCoeff (n / r) else 0

private theorem hasSum_e2DilatedQCoeff (z w : UpperHalfPlane) {r : ℕ} (hr : 0 < r)
    (hq : Function.Periodic.qParam 1 w = Function.Periodic.qParam 2 z ^ r) :
    HasSum
      (fun n : ℕ ↦ e2DilatedQCoeff r n • Function.Periodic.qParam 2 z ^ n)
      (EisensteinSeries.E2 w) := by
  have hbase : HasSum
      (fun n : ℕ ↦ e2QCoeff n • Function.Periodic.qParam 1 w ^ n)
      (EisensteinSeries.E2 w) := by
    simpa only [e2QCoeff, Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := w)
  let g : ℕ → ℕ := fun n ↦ r * n
  have hg : Function.Injective g := by
    intro m n h
    exact Nat.mul_left_cancel hr h
  apply (hg.hasSum_iff ?_).mp
  · convert hbase using 1
    funext n
    have hd : r ∣ r * n := dvd_mul_right r n
    simp only [Function.comp_apply]
    dsimp only [g]
    rw [e2DilatedQCoeff, ite_eq_left hd]
    have hdiv : r * n / r = n := by
      rw [mul_comm, Nat.mul_div_left n hr]
    rw [hdiv, hq, pow_mul]
  · intro n hn
    have hnd : ¬r ∣ n := by
      intro hd
      rcases hd with ⟨k, rfl⟩
      apply hn
      exact ⟨k, by simp [g]⟩
    simp [e2DilatedQCoeff, hnd]

/-- Complete period-two coefficients of the native E2 polynomial in the corrected identity. -/
noncomputable def secondKindE2QCoeff (n : ℕ) : ℂ :=
  5 * e2DilatedQCoeff 2 n - e2DilatedQCoeff 1 n - 4 * e2DilatedQCoeff 4 n

private theorem hasSum_secondKindE2QCoeff (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ secondKindE2QCoeff n • Function.Periodic.qParam 2 z ^ n)
      (secondKindE2Polynomial z) := by
  have hsq (w : ℂ) : Function.Periodic.qParam 1 w = Function.Periodic.qParam 2 w ^ 2 := by
    simpa using (TauCeti.Periodic.qParam_nat_mul_pow (h := 1) two_ne_zero w).symm
  have hhalf : Function.Periodic.qParam 1
      ((((TauCeti.scaleGL 2)⁻¹ • z : UpperHalfPlane)) : ℂ) =
      Function.Periodic.qParam 2 z ^ 1 := by
    rw [hsq, ← TauCeti.qParam_scaleGL_smul, smul_inv_smul, pow_one]
  have hfour : Function.Periodic.qParam 1
      (((TauCeti.scaleGL 2 • z : UpperHalfPlane)) : ℂ) =
      Function.Periodic.qParam 2 z ^ 4 := by
    rw [hsq, TauCeti.qParam_scaleGL_smul, ← pow_mul]
  have h0 := hasSum_e2DilatedQCoeff z z (r := 2) (by norm_num) (hsq z)
  have hh := hasSum_e2DilatedQCoeff z ((TauCeti.scaleGL 2)⁻¹ • z)
    (r := 1) (by norm_num) hhalf
  have hd := hasSum_e2DilatedQCoeff z (TauCeti.scaleGL 2 • z)
    (r := 4) (by norm_num) hfour
  have h := ((h0.mul_left 5).sub hh).sub (hd.mul_left 4)
  convert h using 1
  · funext n
    simp only [secondKindE2QCoeff, smul_eq_mul]
    ring
  · rfl

/-- The first four exact coefficients of the E2 polynomial (before division by three). -/
theorem secondKindE2QCoeff_zero_one_two_three :
    secondKindE2QCoeff 0 = 0 ∧ secondKindE2QCoeff 1 = 24 ∧
      secondKindE2QCoeff 2 = -48 ∧ secondKindE2QCoeff 3 = 96 := by
  have h1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have h3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  norm_num [secondKindE2QCoeff, e2DilatedQCoeff, e2QCoeff, h1, h2, h3]

/-- The corrected global theta continuation has the same cusp normalization as the local
hypergeometric integral: it tends to `1` at `i∞`. -/
theorem tendsto_ellipticSecondKindTheta :
    Tendsto ellipticSecondKindTheta (comap im atTop) (nhds 1) := by
  have h3 : Tendsto (fun τ : ℂ ↦ jacobiThetaThree 0 τ) (comap im atTop) (nhds 1) := by
    simpa only [TauCeti.jacobiThetaThree_zero] using
      TauCeti.tendsto_jacobiTheta_comap_im_atTop
  have hP : Tendsto (fun τ : ℂ ↦ secondKindE2Polynomial (UpperHalfPlane.ofComplex τ))
      (comap im atTop) (nhds 0) := by
    have h := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion two_pos
      hasSum_secondKindE2QCoeff
    rw [secondKindE2QCoeff_zero_one_two_three.1] at h
    exact h.comp UpperHalfPlane.tendsto_comap_im_ofComplex
  have h := (((tendsto_const_nhds (x := (1 : ℂ))).sub tendsto_modularLambda).mul (h3.pow 2)).add
    ((hP.div_const 3).div (h3.pow 2) (by norm_num))
  rw [show ((1 : ℂ) - 0) * 1 ^ 2 + 0 / 3 / 1 ^ 2 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with τ hτ
  have hc : ((UpperHalfPlane.ofComplex τ : UpperHalfPlane) : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ, UpperHalfPlane.coe_mk]
  have he := ellipticSecondKindTheta_eq_lambda_add_E2 (UpperHalfPlane.ofComplex τ)
  rw [hc] at he
  exact he.symm

theorem periodic_comp_ofComplex_ellipticSecondKindTheta :
    Function.Periodic
      ((fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z) ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using ellipticSecondKindTheta_add_two (z : ℂ)

/-- The continuation is bounded at the cusp, as required for its convergent q-expansion. -/
theorem isBoundedAtImInfty_ellipticSecondKindTheta :
    UpperHalfPlane.IsBoundedAtImInfty
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z) :=
  (tendsto_ellipticSecondKindTheta.comp UpperHalfPlane.tendsto_coe_atImInfty).isBigO_one ℝ

/-- The full convergent period-two q-expansion of the corrected continuation. -/
theorem hasSum_qExpansion_ellipticSecondKindTheta (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦
        (UpperHalfPlane.qExpansion 2
          (fun w : UpperHalfPlane ↦ ellipticSecondKindTheta w)).coeff n •
            Function.Periodic.qParam 2 z ^ n)
      (ellipticSecondKindTheta z) := by
  apply UpperHalfPlane.hasSum_qExpansion two_pos
  · exact periodic_comp_ofComplex_ellipticSecondKindTheta
  · exact mdifferentiable_ellipticSecondKindTheta
  · exact isBoundedAtImInfty_ellipticSecondKindTheta

/-- The constant coefficient of the period-two q-expansion is the cusp normalization `1`. -/
theorem qExpansion_ellipticSecondKindTheta_coeff_zero :
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 0 = 1 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero two_pos]
  · exact Tendsto.limUnder_eq
      (tendsto_ellipticSecondKindTheta.comp UpperHalfPlane.tendsto_coe_atImInfty)
  · exact UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
      periodic_comp_ofComplex_ellipticSecondKindTheta
      mdifferentiable_ellipticSecondKindTheta isBoundedAtImInfty_ellipticSecondKindTheta
  · exact periodic_comp_ofComplex_ellipticSecondKindTheta

/-- Explicit complete coefficients of theta-three for the period-two parameter
`q = exp (π i τ)`. -/
noncomputable def thetaThreeQCoeff (n : ℕ) : ℂ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

theorem periodic_comp_ofComplex_jacobiThetaThree :
    Function.Periodic
      ((fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using jacobiThetaThree_add_two 0 (z : ℂ)

/-- The native q-expansion of theta-three has the explicit sparse square coefficients. -/
theorem qExpansion_jacobiThetaThree_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)).coeff n = thetaThreeQCoeff n := by
  have h : (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) =
      ZLattice.thetaSeries (Submodule.span ℤ {1} : Submodule ℤ ℝ) := by
    funext z
    rw [ZLattice.thetaSeries_span_one, TauCeti.jacobiThetaThree_zero]
  rw [h, ZLattice.qExpansion_two_thetaSeries_span_one_coeff, thetaThreeQCoeff]

private theorem jacobiThetaFour_zero_eq_vadd (z : UpperHalfPlane) :
    jacobiThetaFour 0 z = jacobiThetaThree 0 (((1 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_vadd]
  simpa [add_comm] using (TauCeti.jacobiThetaThree_add_one (0 : ℂ) (z : ℂ)).symm

/-- Theta-four is the unit translate of theta-three, so its period-two q-coefficients acquire
the sign `exp (π i n)`. -/
theorem qExpansion_jacobiThetaFour_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)).coeff n =
        Function.Periodic.qParam 2 (n : ℝ) * thetaThreeQCoeff n := by
  have hshift : (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z) =
      fun z : UpperHalfPlane ↦ jacobiThetaThree 0 ((1 : ℝ) +ᵥ z) :=
    funext jacobiThetaFour_zero_eq_vadd
  rw [hshift, UpperHalfPlane.qExpansion_coeff_comp_vadd two_pos
    periodic_comp_ofComplex_jacobiThetaThree mdifferentiable_jacobiThetaThree_zero
    isBoundedAtImInfty_jacobiThetaThree_zero, qExpansion_jacobiThetaThree_coeff]
  norm_num

theorem qExpansion_jacobiThetaThree_coeff_zero_one_two_three :
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)).coeff 0 = 1 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)).coeff 1 = 2 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)).coeff 2 = 0 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)).coeff 3 = 0 := by
  have h2 : ¬IsSquare 2 := Nat.prime_two.prime.not_isSquare
  have h3 : ¬IsSquare 3 := Nat.prime_three.prime.not_isSquare
  norm_num [qExpansion_jacobiThetaThree_coeff, thetaThreeQCoeff, h2, h3]

theorem qExpansion_jacobiThetaFour_coeff_zero_one_two_three :
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)).coeff 0 = 1 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)).coeff 1 = -2 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)).coeff 2 = 0 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)).coeff 3 = 0 := by
  have h2 : ¬IsSquare 2 := Nat.prime_two.prime.not_isSquare
  have h3 : ¬IsSquare 3 := Nat.prime_three.prime.not_isSquare
  have h0 : Function.Periodic.qParam 2 0 = 1 := by simp [Function.Periodic.qParam]
  have h1 : Function.Periodic.qParam 2 1 = -1 := by
    rw [← TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_two, mul_one, Complex.exp_pi_mul_I]
  norm_num [qExpansion_jacobiThetaFour_coeff, thetaThreeQCoeff, h0, h1, h2, h3]

private theorem periodic_comp_ofComplex_jacobiThetaFour :
    Function.Periodic
      ((fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z) ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using jacobiThetaFour_add_two 0 (z : ℂ)

private theorem mdifferentiable_jacobiThetaFour_zero :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z) := by
  have hshift : (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z) =
      fun z : UpperHalfPlane ↦ jacobiThetaThree 0 ((1 : ℝ) +ᵥ z) :=
    funext jacobiThetaFour_zero_eq_vadd
  rw [hshift]
  simpa only [UpperHalfPlane.upperRightHom_smul, Function.comp_def] using
    mdifferentiable_jacobiThetaThree_zero.comp
      (UpperHalfPlane.mdifferentiable_smul
        (g := Matrix.GeneralLinearGroup.upperRightHom 1) (by simp))

private theorem isBoundedAtImInfty_jacobiThetaFour_zero :
    UpperHalfPlane.IsBoundedAtImInfty
      (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z) := by
  obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
    isBoundedAtImInfty_jacobiThetaThree_zero
  apply UpperHalfPlane.isBoundedAtImInfty_iff.mpr
  exact ⟨M, A, fun z hz ↦ by
    rw [jacobiThetaFour_zero_eq_vadd]
    exact hMA ((1 : ℝ) +ᵥ z) (by simpa using hz)⟩

theorem analyticAt_cuspFunction_jacobiThetaThree :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
    periodic_comp_ofComplex_jacobiThetaThree mdifferentiable_jacobiThetaThree_zero
    isBoundedAtImInfty_jacobiThetaThree_zero

theorem analyticAt_cuspFunction_jacobiThetaFour :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
    periodic_comp_ofComplex_jacobiThetaFour mdifferentiable_jacobiThetaFour_zero
    isBoundedAtImInfty_jacobiThetaFour_zero

private theorem secondKindE2Polynomial_vadd_two (z : UpperHalfPlane) :
    secondKindE2Polynomial ((2 : ℝ) +ᵥ z) = secondKindE2Polynomial z := by
  have hq : Function.Periodic.qParam 2 (((2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) =
      Function.Periodic.qParam 2 z := by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using TauCeti.Periodic.periodic_qParam 2 (z : ℂ)
  rw [← (hasSum_secondKindE2QCoeff ((2 : ℝ) +ᵥ z)).tsum_eq,
    ← (hasSum_secondKindE2QCoeff z).tsum_eq]
  apply tsum_congr
  intro n
  rw [hq]

theorem periodic_comp_ofComplex_secondKindE2Polynomial :
    Function.Periodic (secondKindE2Polynomial ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex secondKindE2Polynomial_vadd_two

theorem isBoundedAtImInfty_secondKindE2Polynomial :
    UpperHalfPlane.IsBoundedAtImInfty secondKindE2Polynomial :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion two_pos
    hasSum_secondKindE2QCoeff

/-- The native period-two q-expansion of the E2 polynomial has the explicit dilated-divisor
coefficients above. -/
theorem qExpansion_secondKindE2Polynomial_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 2 secondKindE2Polynomial).coeff n = secondKindE2QCoeff n := by
  symm
  apply UpperHalfPlane.qExpansion_coeff_unique two_pos
  · exact UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
      periodic_comp_ofComplex_secondKindE2Polynomial
      mdifferentiable_secondKindE2Polynomial isBoundedAtImInfty_secondKindE2Polynomial
  · exact hasSum_secondKindE2QCoeff


end TauCeti.ModularForm

