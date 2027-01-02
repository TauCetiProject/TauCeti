/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# The normalized derivative in a cusp coordinate

At any positive width, the Euler derivative of the canonical cusp function is the width
times the normalized complex derivative. The file also shows that the normalized and Serre
derivatives preserve analytic germs at positive lifts. Local holomorphy also propagates to
every changing-weight Serre iterate. The file gives the chain-rule derivative
of the canonical cusp function, and the additivity of the normalized derivative over finite sums
of holomorphic functions and its action on complex exponentials. If a finite family of holomorphic
functions transforms by constant matrices and its members grow at most exponentially at infinity,
one rate bounds all their slashed Serre iterates.

Normalized and Serre differentiation, and hence every changing-weight Serre iterate, preserve
uniform exponential upper bounds at imaginary infinity with arbitrary real rates. The proof uses
Seewoo Lee's `Derivative.isBoundedAtImInfty_serreDerivative` from Mathlib.
-/

public section
noncomputable section
open UpperHalfPlane ModularForm Derivative
open Asymptotics Filter
open scoped Manifold Real Topology
open Function.Periodic (qParam)

namespace TauCeti.UpperHalfPlane

open _root_.Complex

/-- The derivative of `τ ↦ qParam h (r τ)`, read on `ℂ` through `ofComplex`. -/
theorem hasDerivAt_qParam_mul_comp_ofComplex (h : ℝ) (r : ℂ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt ((fun τ : ℍ ↦ qParam h (r * τ)) ∘ ofComplex)
      (2 * π * I / h * r * qParam h (r * z)) z := by
  have hd := (Periodic.hasDerivAt_qParam h (r * z)).comp z ((hasDerivAt_id z).const_mul r)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp; ring)
  filter_upwards [_root_.UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [ofComplex_apply_of_im_pos hw]

/-- The function `τ ↦ qParam h (r τ)` is holomorphic on `ℍ`. -/
theorem mdifferentiable_qParam_mul (h : ℝ) (r : ℂ) : MDiff fun τ : ℍ ↦ qParam h (r * τ) :=
  _root_.UpperHalfPlane.mdifferentiable_iff.mpr fun _ hz ↦
    (hasDerivAt_qParam_mul_comp_ofComplex h r hz).differentiableAt.differentiableWithinAt

/-- The normalized derivative of `τ ↦ qParam h (r τ)` is `(r / h) qParam h (r τ)`. -/
theorem normalizedDerivOfComplex_qParam_mul (h : ℝ) (r : ℂ) :
    Derivative.normalizedDerivOfComplex (fun τ : ℍ ↦ qParam h (r * τ)) =
      fun τ : ℍ ↦ r / h * qParam h (r * τ) := by
  funext τ
  rw [Derivative.normalizedDerivOfComplex,
    (hasDerivAt_qParam_mul_comp_ofComplex h r τ.im_pos).deriv]
  -- Both sides are `(r / h) qParam h (r τ)`; for `h = 0` both vanish, since `r / 0 = 0`.
  rw [← mul_assoc, ← mul_assoc, div_eq_mul_inv, div_eq_mul_inv]
  have : (2 * π * I : ℂ)⁻¹ * (2 * π * I * (h : ℂ)⁻¹) = (h : ℂ)⁻¹ := by
    field_simp [Complex.two_pi_I_ne_zero]
  rw [this, mul_comm (h : ℂ)⁻¹ r]

end TauCeti.UpperHalfPlane

namespace Derivative

/-- The normalized derivative of a complex exponential on the upper half-plane. -/
theorem normalizedDerivOfComplex_cexp_mul (a : ℂ) :
    normalizedDerivOfComplex (fun z : ℍ ↦ Complex.exp (a * z)) =
      fun z : ℍ ↦ (a / (2 * π * Complex.I)) * Complex.exp (a * z) := by
  simpa only [TauCeti.Periodic.qParam_one_mul_eq_cexp_mul, Complex.ofReal_one, div_one] using
    TauCeti.UpperHalfPlane.normalizedDerivOfComplex_qParam_mul 1 (a / (2 * π * Complex.I))

end Derivative

namespace TauCeti

/-- The Serre derivative of a holomorphic function satisfies the same exponential upper bound
`O(exp (C * im z))` as the function, for every real `C`, including exponential decay. The bound is
uniform in the real part at `atImInfty`. -/
theorem isBigO_exp_serreDerivative (k : ℂ) {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) F) {C : ℝ}
    (hgrowth : F =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.serreDerivative k F =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  let e : ℍ → ℂ := fun z => Complex.exp (Complex.I * C * z)
  have he : MDiff e := by
    simpa only [e, TauCeti.Periodic.qParam_one_mul_eq_cexp_mul] using
      UpperHalfPlane.mdifferentiable_qParam_mul 1 (Complex.I * (C : ℂ) / (2 * π * Complex.I))
  have hnorm (z : ℍ) : ‖e z‖ = Real.exp (-(C * z.im)) := by
    simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have heBound : e =O[atImInfty] fun z => Real.exp (-(C * z.im)) :=
    isBigO_of_le atImInfty fun z => by rw [hnorm, Real.norm_eq_abs, Real.abs_exp]
  have hb : IsBoundedAtImInfty (F * e) := by
    simpa only [IsBoundedAtImInfty, Filter.BoundedAtFilter, Pi.mul_def, Pi.one_def,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero] using hgrowth.mul heBound
  have htwist : Derivative.serreDerivative 0 e =
      fun z ↦ (C / (2 * (Real.pi : ℂ))) * e z := by
    simp only [Derivative.serreDerivative_eq, zero_mul, sub_zero, e,
      Derivative.normalizedDerivOfComplex_cexp_mul]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    funext z
    field_simp [hπ, Complex.I_ne_zero]
  have hprod := Derivative.serreDerivative_mul k 0 hF he
  rw [add_zero, htwist] at hprod
  have hserre := Derivative.isBoundedAtImInfty_serreDerivative k (hF.mul he) hb
  have hconst := (Filter.const_boundedAtFilter atImInfty (C / (2 * (Real.pi : ℂ)))).mul hb
  simp only [IsBoundedAtImInfty, Filter.BoundedAtFilter, Pi.one_def] at hserre hconst
  have hbound : (Derivative.serreDerivative k F * e) =O[atImInfty] (fun _ => (1 : ℝ)) :=
    (hserre.sub hconst).congr_left fun z => by
      rw [hprod]
      simp only [Pi.mul_apply, Pi.add_apply, Function.const_apply]
      ring
  have hInv : e⁻¹ =O[atImInfty] fun z => Real.exp (C * z.im) :=
    isBigO_of_le atImInfty fun z => by
      rw [Pi.inv_apply, norm_inv, hnorm, Real.exp_neg, inv_inv, Real.norm_eq_abs, Real.abs_exp]
  simpa only [one_mul] using (hbound.mul hInv).congr_left
    (f₂ := Derivative.serreDerivative k F) (fun z => by
      have hne : e z ≠ 0 := Complex.exp_ne_zero _
      simp only [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hne, mul_one])

/-- The normalized derivative of a holomorphic function satisfies the same exponential upper
bound `O(exp (C * im z))` as the function, for every real `C`, including exponential decay. -/
theorem isBigO_exp_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  simpa only [Derivative.serreDerivative_eq, zero_mul, sub_zero] using
    isBigO_exp_serreDerivative 0 hf hgrowth

/-- Every changing-weight Serre iterate of a holomorphic function preserves its exponential
growth rate at infinity. The implicit constant may depend on the order. -/
theorem isBigO_exp_serreIter {f : ℍ → ℂ} (k : ℂ) (j : ℕ) (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    serreIter k j f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  induction j with
  | zero => simpa using hgrowth
  | succ j ih =>
    rw [serreIter_succ]
    exact isBigO_exp_serreDerivative _ (mdifferentiable_serreIter hf k j) ih

open scoped MatrixGroups in
/-- For a finite family of holomorphic functions transforming by constant matrices, exponential
growth at infinity gives a common exponential rate for every component, iterate and cusp
representative. The implicit constants may depend on all three. -/
theorem exists_forall_isBigO_exp_serreIter_slash {ι : Type*} [Fintype ι]
    {F : ι → ℍ → ℂ} {k : ℤ} (hF : ∀ i, MDiff (F i))
    {A : SL(2, ℤ) → Matrix ι ι ℂ}
    (hA : ∀ γ i, F i ∣[k] γ = ∑ l, A γ i l • F l)
    (hgrowth : ∀ i, ∃ C : ℝ, F i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ C : ℝ, ∀ (j : ℕ) (γ : SL(2, ℤ)) i,
      (serreIter k j (F i) ∣[k + 2 * j] γ) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  choose c hc using hgrowth
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, fun j γ i ↦ ?_⟩
  rw [serreIter_slash_eq_sum hF (hA γ)]
  exact Asymptotics.IsBigO.sum fun l _ ↦ (isBigO_exp_serreIter k j (hF l)
    (UpperHalfPlane.isBigO_exp_mul_im_of_le (hC ⟨l, rfl⟩) (hc l))).const_smul_left _

end TauCeti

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
    (k : ℂ) {f : ℍ → ℂ} {z : ℂ} (hz : 0 < z.im)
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

end
