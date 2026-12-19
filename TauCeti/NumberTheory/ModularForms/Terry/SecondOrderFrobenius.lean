/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Second-order modular equations in a cusp coordinate

This file transports a second-order Serre differential operator to the Euler operator in the
standard cusp coordinate.  It then reuses the regular-singular-point API to obtain the ordinary
and logarithmic Frobenius solutions of the original modular equation.

The coefficient identity is the second-order case of the modular differential equations in
T. Gannon, _The theory of vector-valued modular forms for the modular group_, arXiv:1310.4458,
Section 3.
-/

public noncomputable section

open Complex Filter Function Real UpperHalfPlane
open scoped BigOperators Manifold Topology

namespace TauCeti.ModularCovariantDifferentialEquations

open Derivative

/-- The Euler derivation `q d/dq` in a cusp coordinate. -/
def eulerDeriv (y : ℂ → ℂ) (q : ℂ) : ℂ := q * deriv y q

/-- Derivative of a cusp pullback on the slit punctured unit disc. -/
theorem hasDerivAt_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    HasDerivAt ((UpperHalfPlane.cuspFunction 1) F)
      (deriv (F ∘ UpperHalfPlane.ofComplex) ((Function.Periodic.invQParam 1) q) * ((2 * π * I)⁻¹ *
        q⁻¹)) q := by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  have him : 0 < ((Function.Periodic.invQParam 1) q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0
  have hdiff : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) ((Function.Periodic.invQParam 1)
    q) := by
    have hdiff' := UpperHalfPlane.mdifferentiableAt_iff.mp hF
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him] at hdiff'
    exact hdiff'
  have hinv : HasDerivAt (Function.Periodic.invQParam 1) ((2 * π * I)⁻¹ * q⁻¹) q := by
    have hfun : Function.Periodic.invQParam 1 =
        fun z ↦ (2 * π * I)⁻¹ * Complex.log z := by
      funext z
      simp [Function.Periodic.invQParam, div_eq_mul_inv]
    rw [hfun]
    exact (Complex.hasDerivAt_log hq).const_mul ((2 * π * I)⁻¹)
  apply (hdiff.hasDerivAt.comp q hinv).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq0] with z hz
  simpa only [UpperHalfPlane.cuspFunction, Function.comp_apply] using
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hz F

/-- A holomorphic upper-half-plane function has a differentiable cusp pullback on the slit
punctured unit disc. -/
theorem differentiableAt_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) : DifferentiableAt ℂ ((UpperHalfPlane.cuspFunction 1) F)
      q :=
  (hasDerivAt_cuspPullback hF hq hq1).differentiableAt

/-- On the slit punctured unit disc, the Euler derivative of a cusp pullback is the native
normalized derivative at the logarithmic lift. -/
theorem eulerDeriv_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    eulerDeriv ((UpperHalfPlane.cuspFunction 1) F) q = D F (UpperHalfPlane.ofComplex
      ((Function.Periodic.invQParam 1) q)) := by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  have him : 0 < ((Function.Periodic.invQParam 1) q).im := by
    exact Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0
  have hcusp := hasDerivAt_cuspPullback hF hq hq1
  rw [eulerDeriv, hcusp.deriv, normalizedDerivOfComplex]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  field_simp [hq0, Complex.two_pi_I_ne_zero]

/-- The second-order native Serre operator on the upper half-plane. -/
def secondOrderSerreOperator (k : ℂ) (B₁ B₀ F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  serreDerivative (k + 2) (serreDerivative k F) τ +
    B₁ τ * serreDerivative k F τ + B₀ τ * F τ

/-- The Serre derivative written in a cusp coordinate with Eisenstein series `e`. -/
def serreEuler (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  eulerDeriv y q - k / 12 * e q * y q

/-- A native Serre derivative pulls back to its Euler-coordinate expression. -/
theorem cuspPullback_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q = serreEuler k
      (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction 1) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0, serreEuler,
    eulerDeriv_cuspPullback hF hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0]
  rfl

/-- The inner Serre derivative agrees as a germ with the cusp pullback of the native inner
operator. -/
theorem serreEuler_eventuallyEq_cuspPullback (k : ℂ) {F : ℍ → ℂ} (hF : MDiff F) {q : ℂ}
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction
      1) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) := by
  filter_upwards [isOpen_slitPlane.mem_nhds hq,
    (Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq1))]
    with z hz hz1
  exact (cuspPullback_serreDerivative k hF.mdifferentiableAt hz (by simpa using hz1)).symm

/-- A monic second-order modular operator in a cusp coordinate. -/
def secondOrderSerreEuler (k : ℂ) (e b₁ b₀ y : ℂ → ℂ) (q : ℂ) : ℂ :=
  serreEuler (k + 2) e (serreEuler k e y) q +
    b₁ q * serreEuler k e y q + b₀ q * y q

/-- The coordinate operator with the actual `E₂` series is the original upper-half-plane
second-order Serre operator at the logarithmic lift. -/
theorem secondOrderSerreEuler_cuspPullback (k : ℂ) {B₁ B₀ F : ℍ → ℂ} (hF : MDiff F)
    {q : ℂ} (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    secondOrderSerreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
      ((UpperHalfPlane.cuspFunction 1) B₁) ((UpperHalfPlane.cuspFunction 1) B₀)
        ((UpperHalfPlane.cuspFunction 1) F) q =
      secondOrderSerreOperator k B₁ B₀ F (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam
        1) q)) := by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  have hinner := serreEuler_eventuallyEq_cuspPullback k hF hq hq1
  have htheta : eulerDeriv (serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
    ((UpperHalfPlane.cuspFunction 1) F)) q =
      eulerDeriv ((UpperHalfPlane.cuspFunction 1) (serreDerivative k F)) q := by
    change q * deriv (serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
      ((UpperHalfPlane.cuspFunction 1) F)) q =
      q * deriv ((UpperHalfPlane.cuspFunction 1) (serreDerivative k F)) q
    rw [hinner.deriv_eq]
  have he2 : (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) q =
      EisensteinSeries.E2 (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) := by
    exact TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hB₁ : (UpperHalfPlane.cuspFunction 1) B₁ q = B₁ (UpperHalfPlane.ofComplex
    ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hB₀ : (UpperHalfPlane.cuspFunction 1) B₀ q = B₀ (UpperHalfPlane.ofComplex
    ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hFq : (UpperHalfPlane.cuspFunction 1) F q = F (UpperHalfPlane.ofComplex
    ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hDF : (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q =
      serreDerivative k F (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  rw [secondOrderSerreEuler, serreEuler, htheta, hinner.self_of_nhds,
    eulerDeriv_cuspPullback (serreDerivative_mdifferentiable k hF).mdifferentiableAt hq hq1,
    secondOrderSerreOperator, he2, hB₁, hB₀, hFq, hDF]
  rfl

/-- The coefficient of the first Euler derivative after expanding the second-order Serre
operator. -/
def secondOrderFirstCoeff (k : ℂ) (e b₁ : ℂ → ℂ) (q : ℂ) : ℂ :=
  b₁ q - (k + 1) / 6 * e q

/-- The zeroth-order coefficient after expanding the second-order Serre operator. -/
def secondOrderZeroCoeff (k : ℂ) (e b₁ b₀ : ℂ → ℂ) (q : ℂ) : ℂ :=
  b₀ q - k / 12 * b₁ q * e q + k * (k + 2) / 144 * e q ^ 2 -
    k / 12 * eulerDeriv e q

/-- Expansion of the second-order Serre operator as an Euler differential equation. -/
theorem secondOrderSerreEuler_eq (k : ℂ) {e b₁ b₀ y : ℂ → ℂ} {q : ℂ}
    (he : DifferentiableAt ℂ e q) (hy : DifferentiableAt ℂ y q)
    (hθy : DifferentiableAt ℂ (eulerDeriv y) q) :
    secondOrderSerreEuler k e b₁ b₀ y q =
      eulerDeriv (eulerDeriv y) q + secondOrderFirstCoeff k e b₁ q * eulerDeriv y q +
        secondOrderZeroCoeff k e b₁ b₀ q * y q := by
  have hserre : deriv (serreEuler k e y) q = deriv (eulerDeriv y) q -
      k / 12 * (deriv e q * y q + e q * deriv y q) := by
    change deriv (fun z ↦ eulerDeriv y z - k / 12 * e z * y z) q = _
    have hfun : (fun z ↦ eulerDeriv y z - k / 12 * e z * y z) =
        eulerDeriv y - fun z ↦ k / 12 * (e * y) z := by
      funext z
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    rw [hfun]
    exact (hθy.hasDerivAt.sub
      ((he.hasDerivAt.mul hy.hasDerivAt).const_mul (k / 12))).deriv
  rw [secondOrderSerreEuler, serreEuler, serreEuler, eulerDeriv, hserre]
  simp only [eulerDeriv, secondOrderFirstCoeff, secondOrderZeroCoeff]
  ring

/-- The Euler equation is exactly the associated ordinary regular-singular equation away from
the cusp. -/
theorem secondOrderSerreEuler_eq_sq_mul_ordinary (k : ℂ) {e b₁ b₀ y : ℂ → ℂ} {q : ℂ}
    (hq : q ≠ 0) (he : DifferentiableAt ℂ e q) (hy : DifferentiableAt ℂ y q)
    (hy' : DifferentiableAt ℂ (deriv y) q) :
    secondOrderSerreEuler k e b₁ b₀ y q = q ^ 2 *
      (deriv (deriv y) q + (1 + secondOrderFirstCoeff k e b₁ q) / q * deriv y q +
        secondOrderZeroCoeff k e b₁ b₀ q / q ^ 2 * y q) := by
  rw [secondOrderSerreEuler_eq k he hy]
  · have hEuler : deriv (eulerDeriv y) q = deriv y q + q * deriv (deriv y) q := by
      change deriv (fun z ↦ z * deriv y z) q = _
      have hfun : (fun z ↦ z * deriv y z) = id * deriv y := by
        funext z
        rfl
      rw [hfun]
      simpa only [id_eq, one_mul] using ((hasDerivAt_id q).mul hy'.hasDerivAt).deriv
    simp only [eulerDeriv, hEuler]
    field_simp [hq]
    ring
  · change DifferentiableAt ℂ ((fun z : ℂ ↦ z) * deriv y) q
    exact differentiableAt_id.mul hy'

/-- The modular indicial polynomial at exponent `ρ`. The parameters `e₀`, `θe₀`,
`b₁₀` and `b₀₀` are the constant terms at `q = 0` of `e`, `eulerDeriv e`,
`b₁` and `b₀`, respectively. -/
def modularIndicialPolynomial (k e₀ θe₀ b₁₀ b₀₀ ρ : ℂ) : ℂ :=
  ρ ^ 2 + (b₁₀ - (k + 1) / 6 * e₀) * ρ +
    b₀₀ - k / 12 * b₁₀ * e₀ + k * (k + 2) / 144 * e₀ ^ 2 - k / 12 * θe₀

/-- The ordinary regular-singular indicial polynomial is exactly the modular one. -/
theorem regularSingular_indicial_eq_modular (k e₀ θe₀ b₁₀ b₀₀ ρ : ℂ) :
    ρ * (ρ - 1) + (1 + (b₁₀ - (k + 1) / 6 * e₀)) * ρ +
      (b₀₀ - k / 12 * b₁₀ * e₀ + k * (k + 2) / 144 * e₀ ^ 2 - k / 12 * θe₀) =
        modularIndicialPolynomial k e₀ θe₀ b₁₀ b₀₀ ρ := by
  simp only [modularIndicialPolynomial]
  ring

/-! ### Convergent Frobenius solutions of the native modular equation -/

/-- The coefficient of `y'` in the ordinary regular-singular equation associated to the
second-order modular equation. -/
def modularOrdinaryFirstCoeff (k : ℂ) (B₁ : ℍ → ℂ) (q : ℂ) : ℂ :=
  (1 + secondOrderFirstCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
    ((UpperHalfPlane.cuspFunction 1) B₁) q) / q

/-- The coefficient of `y` in the ordinary regular-singular equation associated to the
second-order modular equation. -/
def modularOrdinaryZeroCoeff (k : ℂ) (B₁ B₀ : ℍ → ℂ) (q : ℂ) : ℂ :=
  secondOrderZeroCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
    ((UpperHalfPlane.cuspFunction 1) B₁) ((UpperHalfPlane.cuspFunction 1) B₀) q / q ^ 2

/-- If the associated ordinary equation holds at a point `q` in the slit unit disc,
then the native second-order Serre operator vanishes at
`UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)`. -/
theorem secondOrderSerreOperator_eq_zero_of_ordinary (k : ℂ) {B₁ B₀ F : ℍ → ℂ}
    (hF : MDiff F) {q : ℂ} (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1)
    (hode : deriv (deriv ((UpperHalfPlane.cuspFunction 1) F)) q +
      modularOrdinaryFirstCoeff k B₁ q * deriv ((UpperHalfPlane.cuspFunction 1) F) q +
      modularOrdinaryZeroCoeff k B₁ B₀ q * (UpperHalfPlane.cuspFunction 1) F q = 0) :
    secondOrderSerreOperator k B₁ B₀ F
        (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  have hd : DifferentiableOn ℂ ((UpperHalfPlane.cuspFunction 1) F)
      (slitPlane ∩ Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (differentiableAt_cuspPullback hF.mdifferentiableAt hz.1
      (by simpa using hz.2)).differentiableWithinAt
  have hy' : DifferentiableAt ℂ (deriv ((UpperHalfPlane.cuspFunction 1) F)) q :=
    ((hd.analyticOnNhd (isOpen_slitPlane.inter Metric.isOpen_ball))
      q ⟨hq, by simpa using hq1⟩).deriv.differentiableAt
  have he : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) q :=
    differentiableAt_cuspPullback E2_mdifferentiable.mdifferentiableAt hq hq1
  have hy := differentiableAt_cuspPullback hF.mdifferentiableAt hq hq1
  rw [← secondOrderSerreEuler_cuspPullback k hF hq hq1,
    secondOrderSerreEuler_eq_sq_mul_ordinary k (slitPlane_ne_zero hq) he hy hy']
  change q ^ 2 * (deriv (deriv ((UpperHalfPlane.cuspFunction 1) F)) q +
    modularOrdinaryFirstCoeff k B₁ q * deriv ((UpperHalfPlane.cuspFunction 1) F) q +
    modularOrdinaryZeroCoeff k B₁ B₀ q * (UpperHalfPlane.cuspFunction 1) F q) = 0
  rw [hode, mul_zero]

/-- A locally equal ordinary solution transfers both differentiability and its Serre equation. -/
private theorem transfer_of_ordinary_germ (k : ℂ) {B₁ B₀ F : ℍ → ℂ} {w : ℂ → ℂ}
    (hF : MDiff F) {q : ℂ} {r : ℝ} (hq : q ∈ slitPlane) (hqr : ‖q‖ < r)
    (hq1 : ‖q‖ < 1)
    (heq : Set.EqOn (UpperHalfPlane.cuspFunction 1 F) w
      {z | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1})
    (hode : deriv (deriv w) q + modularOrdinaryFirstCoeff k B₁ q * deriv w q +
      modularOrdinaryZeroCoeff k B₁ B₀ q * w q = 0) :
    DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 F) q ∧
      secondOrderSerreOperator k B₁ B₀ F
        (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  refine ⟨differentiableAt_cuspPullback hF.mdifferentiableAt hq hq1, ?_⟩
  have hmem : q ∈ {z : ℂ | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1} := ⟨hq, hqr, hq1⟩
  have hopen : IsOpen {z : ℂ | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1} :=
    isOpen_slitPlane.inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hderiv := heq.deriv hopen
  have hsecond := hderiv.deriv hopen
  apply secondOrderSerreOperator_eq_zero_of_ordinary k hF hq hq1
  rw [hsecond hmem, hderiv hmem, heq hmem]
  exact hode

/-- If the cusp pullback of a given holomorphic `F` agrees with the Frobenius series
on the slit disc of radius `min r 1`, then the coefficient series is summable
for `‖q‖ < r` and `F` satisfies the Serre equation at the corresponding lifts
near the cusp. -/
theorem regularSingular_modular_solution (k ρ : ℂ) {B₁ B₀ F : ℍ → ℂ} {r : ℝ}
    {fs gs a : ℕ → ℂ} (hF : MDiff F)
    (hf : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ fs s * q ^ s) (q * modularOrdinaryFirstCoeff k B₁ q))
    (hg : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ gs s * q ^ s) (q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q))
    (hρ : ρ * (ρ - 1) + fs 0 * ρ + gs 0 = 0)
    (ha : ∀ s : ℕ, 1 ≤ s →
      ((ρ + s) * (ρ + s - 1) + fs 0 * (ρ + s) + gs 0) * a s =
        -∑ j ∈ Finset.range s, ((ρ + j) * fs (s - j) + gs (s - j)) * a j)
    (hseries : ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
      (UpperHalfPlane.cuspFunction 1) F q = q ^ ρ * ∑' s, a s * q ^ s) :
    (∀ q, ‖q‖ < r → Summable fun s ↦ a s * q ^ s) ∧
      DifferentiableOn ℂ ((UpperHalfPlane.cuspFunction 1) F) {q | q ∈ slitPlane ∧ ‖q‖ < r ∧ ‖q‖ <
        1} ∧
      ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
        secondOrderSerreOperator k B₁ B₀ F
          (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  have hreg := TauCeti.regularSingular_solution (z₀ := 0) (r := r) (fs := fs) (gs := gs)
    (a := a) (f := modularOrdinaryFirstCoeff k B₁) (g := modularOrdinaryZeroCoeff k B₁ B₀)
    (fun q hq hqr ↦ by simpa using hf q (by simpa using hq) (by simpa using hqr))
    (fun q hq hqr ↦ by simpa using hg q (by simpa using hq) (by simpa using hqr))
    hρ ha (w := fun q ↦ q ^ ρ * ∑' s, a s * q ^ s) (by simp)
  refine ⟨by simpa using hreg.1, ?_, ?_⟩
  · intro q hq
    exact (differentiableAt_cuspPullback hF.mdifferentiableAt hq.1 hq.2.2).differentiableWithinAt
  · intro q hq hqr hq1
    apply (transfer_of_ordinary_germ k hF hq hqr hq1
      (fun z hz ↦ hseries z hz.1 hz.2.1 hz.2.2) ?_).2
    simpa using hreg.2.2 q (by simpa using hq) (by simpa using hqr)

/-- If the cusp pullback of a given holomorphic `F` agrees with the resonant
Frobenius expression on the slit disc of radius `min r 1`, then the `b` coefficient
series is summable for `‖q‖ < r` and `F` satisfies the Serre equation at the
corresponding lifts near the cusp. -/
theorem regularSingular_log_modular_solution (k α₁ α₂ c : ℂ) (N : ℕ)
    {B₁ B₀ F : ℍ → ℂ} {r : ℝ} {fs gs a b : ℕ → ℂ} (hF : MDiff F)
    (hf : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ fs s * q ^ s) (q * modularOrdinaryFirstCoeff k B₁ q))
    (hg : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ gs s * q ^ s) (q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q))
    (hα₁ : α₁ * (α₁ - 1) + fs 0 * α₁ + gs 0 = 0) (hN : α₁ = α₂ + N)
    (ha : ∀ s : ℕ, 1 ≤ s →
      ((α₁ + s) * (α₁ + s - 1) + fs 0 * (α₁ + s) + gs 0) * a s =
        -∑ j ∈ Finset.range s, ((α₁ + j) * fs (s - j) + gs (s - j)) * a j)
    (hb : ∀ s < N, ((α₂ + s) * (α₂ + s - 1) + fs 0 * (α₂ + s) + gs 0) * b s =
      -∑ j ∈ Finset.range s, ((α₂ + j) * fs (s - j) + gs (s - j)) * b j)
    (hb' : ∀ s : ℕ, ((α₁ + s) * (α₁ + s - 1) + fs 0 * (α₁ + s) + gs 0) * b (s + N) =
      -∑ j ∈ Finset.range (s + N), ((α₂ + j) * fs (s + N - j) + gs (s + N - j)) * b j -
        c * ((2 * (α₁ + s) - 1) * a s + ∑ j ∈ Finset.range (s + 1), fs (s - j) * a j))
    (hseries : ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
      (UpperHalfPlane.cuspFunction 1) F q = q ^ α₂ * (∑' s, b s * q ^ s) +
        c * (q ^ α₁ * (∑' s, a s * q ^ s) * log q)) :
    (∀ q, ‖q‖ < r → Summable fun s ↦ b s * q ^ s) ∧
      DifferentiableOn ℂ ((UpperHalfPlane.cuspFunction 1) F) {q | q ∈ slitPlane ∧ ‖q‖ < r ∧ ‖q‖ <
        1} ∧
      ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
        secondOrderSerreOperator k B₁ B₀ F
          (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  have hreg := TauCeti.regularSingular_log_solution (z₀ := 0) (r := r) (fs := fs) (gs := gs)
    (a := a) (b := b) (α₁ := α₁) (α₂ := α₂) (c := c) (N := N)
    (f := modularOrdinaryFirstCoeff k B₁) (g := modularOrdinaryZeroCoeff k B₁ B₀)
    (fun q hq hqr ↦ by simpa using hf q (by simpa using hq) (by simpa using hqr))
    (fun q hq hqr ↦ by simpa using hg q (by simpa using hq) (by simpa using hqr))
    hα₁ hN ha hb hb'
    (w := fun q ↦ q ^ α₂ * (∑' s, b s * q ^ s) +
      c * (q ^ α₁ * (∑' s, a s * q ^ s) * log q)) (by simp)
  refine ⟨by simpa using hreg.1, ?_, ?_⟩
  · intro q hq
    exact (differentiableAt_cuspPullback hF.mdifferentiableAt hq.1 hq.2.2).differentiableWithinAt
  · intro q hq hqr hq1
    apply (transfer_of_ordinary_germ k hF hq hqr hq1
      (fun z hz ↦ hseries z hz.1 hz.2.1 hz.2.2) ?_).2
    simpa using hreg.2.2 q (by simpa using hq) (by simpa using hqr)


/-- The Euler derivation evaluated at a point. -/
@[simp] theorem eulerDeriv_apply (y : ℂ → ℂ) (q : ℂ) :
    eulerDeriv y q = q * deriv y q := by rfl

/-- The second-order Serre operator evaluated at an upper-half-plane point. -/
@[simp] theorem secondOrderSerreOperator_apply (k : ℂ) (B₁ B₀ F : ℍ → ℂ) (τ : ℍ) :
    secondOrderSerreOperator k B₁ B₀ F τ =
      serreDerivative (k + 2) (serreDerivative k F) τ +
        B₁ τ * serreDerivative k F τ + B₀ τ * F τ := by rfl

/-- The Serre derivative in the Euler coordinate evaluated at a point. -/
@[simp] theorem serreEuler_apply (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler k e y q = eulerDeriv y q - k / 12 * e q * y q := by rfl

/-- The second-order Euler-coordinate operator evaluated at a point. -/
@[simp] theorem secondOrderSerreEuler_apply (k : ℂ) (e b₁ b₀ y : ℂ → ℂ) (q : ℂ) :
    secondOrderSerreEuler k e b₁ b₀ y q =
      serreEuler (k + 2) e (serreEuler k e y) q +
        b₁ q * serreEuler k e y q + b₀ q * y q := by rfl

/-- The first coefficient of the expanded Euler equation. -/
@[simp] theorem secondOrderFirstCoeff_apply (k : ℂ) (e b₁ : ℂ → ℂ) (q : ℂ) :
    secondOrderFirstCoeff k e b₁ q = b₁ q - (k + 1) / 6 * e q := by rfl

/-- The zeroth coefficient of the expanded Euler equation. -/
@[simp] theorem secondOrderZeroCoeff_apply (k : ℂ) (e b₁ b₀ : ℂ → ℂ) (q : ℂ) :
    secondOrderZeroCoeff k e b₁ b₀ q =
      b₀ q - k / 12 * b₁ q * e q + k * (k + 2) / 144 * e q ^ 2 -
        k / 12 * eulerDeriv e q := by rfl

/-- The scalar polynomial from the specified cusp coefficient values. -/
@[simp] theorem modularIndicialPolynomial_def (k e₀ θe₀ b₁₀ b₀₀ ρ : ℂ) :
    modularIndicialPolynomial k e₀ θe₀ b₁₀ b₀₀ ρ =
      ρ ^ 2 + (b₁₀ - (k + 1) / 6 * e₀) * ρ +
        b₀₀ - k / 12 * b₁₀ * e₀ + k * (k + 2) / 144 * e₀ ^ 2 - k / 12 * θe₀ := by rfl

/-- The ordinary first coefficient in terms of the expanded Euler coefficient. -/
@[simp] theorem modularOrdinaryFirstCoeff_apply (k : ℂ) (B₁ : ℍ → ℂ) (q : ℂ) :
    modularOrdinaryFirstCoeff k B₁ q =
      (1 + secondOrderFirstCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
        (UpperHalfPlane.cuspFunction 1 B₁) q) / q := by rfl

/-- The ordinary zeroth coefficient in terms of the expanded Euler coefficient. -/
@[simp] theorem modularOrdinaryZeroCoeff_apply (k : ℂ) (B₁ B₀ : ℍ → ℂ) (q : ℂ) :
    modularOrdinaryZeroCoeff k B₁ B₀ q =
      secondOrderZeroCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
        (UpperHalfPlane.cuspFunction 1 B₁) (UpperHalfPlane.cuspFunction 1 B₀) q / q ^ 2 := by rfl

/-- The first ordinary coefficient scaled by q has the canonical cusp-function formula. -/
theorem mul_modularOrdinaryFirstCoeff {q : ℂ} (hq : q ≠ 0) (k : ℂ) (B₁ : ℍ → ℂ) :
    q * modularOrdinaryFirstCoeff k B₁ q =
      1 + UpperHalfPlane.cuspFunction 1 B₁ q -
        (k + 1) / 6 * UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q := by
  rw [modularOrdinaryFirstCoeff_apply, secondOrderFirstCoeff_apply]
  field_simp
  ring

/-- The zeroth ordinary coefficient scaled by q squared has its canonical cusp formula. -/
theorem sq_mul_modularOrdinaryZeroCoeff {q : ℂ} (hq : q ≠ 0) (k : ℂ) (B₁ B₀ : ℍ → ℂ) :
    q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q =
      UpperHalfPlane.cuspFunction 1 B₀ q -
        k / 12 * UpperHalfPlane.cuspFunction 1 B₁ q *
          UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q +
        k * (k + 2) / 144 * (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q) ^ 2 -
        k / 12 * eulerDeriv (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) q := by
  rw [modularOrdinaryZeroCoeff_apply, secondOrderZeroCoeff_apply]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hq)

end TauCeti.ModularCovariantDifferentialEquations
