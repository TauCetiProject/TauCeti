/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate

/-!
# The normalized derivative in a cusp coordinate

At any positive width, the Euler derivative of the canonical cusp function is the width
times the normalized complex derivative. The file also shows that the normalized and Serre
derivatives preserve analytic germs at positive lifts. Local holomorphy also propagates to
every changing-weight Serre iterate. The file gives the chain-rule derivative
of the canonical cusp function. Normalized differentiation is additive over finite sums of
holomorphic functions and preserves the period and meromorphy of periodic cusp germs. If a finite
family of holomorphic functions transforms by constant matrices and its members grow at most
exponentially at infinity, one rate bounds all their slashed Serre iterates.

The exponential-growth results adapt the unit-radius Cauchy estimate and E₂ correction in
Seewoo Lee's `Derivative.isBoundedAtImInfty_serreDerivative` from Mathlib's modular-forms
derivative file.
-/

public section
noncomputable section
open UpperHalfPlane ModularForm Derivative
open Complex Filter Real
open scoped Manifold Topology

namespace TauCeti

private theorem norm_le_exp_of_dist_le_one {f : UpperHalfPlane → ℂ} {B C : ℝ}
    {z y : UpperHalfPlane} (hy : dist (y : ℂ) (z : ℂ) ≤ 1)
    (hA : ‖f y‖ ≤ B * Real.exp (C * y.im)) :
    ‖f y‖ ≤ B * Real.exp (C * z.im + |C|) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans hA) (Real.exp_pos _)
  have hdelta : |y.im - z.im| ≤ 1 := by
    simpa using RCLike.abs_im_sub_le_of_mem_closedBall (Metric.mem_closedBall.mpr hy)
  have hCd : C * (y.im - z.im) ≤ |C| := calc
    _ ≤ |C * (y.im - z.im)| := le_abs_self _
    _ = |C| * |y.im - z.im| := abs_mul _ _
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left (by simpa using hdelta) (abs_nonneg _)
    _ = |C| := mul_one _
  have hrate : C * y.im ≤ C * z.im + |C| := by linarith
  exact hA.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hB)

/-- The native normalized derivative preserves each real exponential growth rate.

The unit-radius Cauchy estimate is adapted from Mathlib’s bounded-at-infinity proof. -/
theorem isBigO_exp_normalizedDerivOfComplex {f : UpperHalfPlane → ℂ} (hf : MDiff f)
    {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  obtain ⟨B, hB⟩ := hgrowth.bound
  obtain ⟨r, hA⟩ := UpperHalfPlane.atImInfty_mem _ |>.mp hB
  rw [UpperHalfPlane.mdifferentiable_iff] at hf
  refine Asymptotics.IsBigO.of_bound (‖(2 * π * Complex.I)⁻¹‖ * B * Real.exp |C|) ?_
  apply UpperHalfPlane.atImInfty_mem _ |>.mpr
  refine ⟨max (r + 1) 2, fun z hz ↦ ?_⟩
  have hzA : r + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 1 < z.im := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_right _ _).trans hz)
  have hsubset := UpperHalfPlane.closedBall_subset_upperHalfPlaneSet hz2
  have hcircle (y : ℂ) (hy : y ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ UpperHalfPlane.ofComplex) y‖ ≤ B * Real.exp (C * z.im + |C|) := by
    have hyball := Metric.sphere_subset_closedBall hy
    have hypos : 0 < y.im := by
      simpa only [Set.mem_ofPred_eq] using hsubset hyball
    have hdeltaBound : |y.im - z.im| ≤ 1 := by
      simpa using RCLike.abs_im_sub_le_of_mem_closedBall hyball
    have hdelta := abs_le.mp hdeltaBound
    have hyA : r ≤ y.im := by linarith [hdelta.1]
    let Y : UpperHalfPlane := ⟨y, hypos⟩
    have hAy : ‖f Y‖ ≤ B * Real.exp (C * Y.im) := by
      simpa [Real.norm_eq_abs, abs_exp] using hA Y (by simpa [Y] using hyA)
    have hdist : dist (Y : ℂ) (z : ℂ) ≤ 1 := Metric.mem_closedBall.mp hyball
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hypos, Y] using
      norm_le_exp_of_dist_le_one hdist hAy
  have hderiv := Complex.norm_cderiv_le (z := (z : ℂ)) (f := f ∘ UpperHalfPlane.ofComplex)
    (M := B * Real.exp (C * z.im + |C|)) zero_lt_one hcircle
  rw [Complex.cderiv_eq_deriv isOpen_upperHalfPlaneSet hf zero_lt_one hsubset] at hderiv
  simp only [Real.norm_eq_abs, abs_exp]
  rw [Set.mem_ofPred_eq]
  dsimp only [Derivative.normalizedDerivOfComplex]
  rw [norm_mul]
  calc
    _ ≤ ‖(2 * π * Complex.I)⁻¹‖ * (B * Real.exp (C * z.im + |C|)) :=
      mul_le_mul_of_nonneg_left (by simpa using hderiv) (norm_nonneg _)
    _ = ‖(2 * π * Complex.I)⁻¹‖ * B * Real.exp |C| * Real.exp (C * z.im) := by
      rw [Real.exp_add]
      ring

/-- The scalar Serre derivative preserves every supplied real exponential growth rate.

The Cauchy estimate and the bounded E₂ correction adapt Seewoo Lee's
`Derivative.isBoundedAtImInfty_serreDerivative` in Mathlib. -/
theorem isBigO_exp_serreDerivative {F : UpperHalfPlane → ℂ} (k : ℂ) (hF : MDiff F)
    {C : ℝ} (hgrowth : F =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im)) :
    Derivative.serreDerivative k F =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  apply Asymptotics.IsBigO.sub (isBigO_exp_normalizedDerivOfComplex hF hgrowth)
  have hcorr := Asymptotics.IsBigO.mul
    ((Filter.const_boundedAtFilter UpperHalfPlane.atImInfty (k * 12⁻¹)).mul
      EisensteinSeries.isBoundedAtImInfty_E2) hgrowth
  simpa [Pi.mul_apply, one_mul] using hcorr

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

/-- The normalized derivative of a periodic function is its cusp Euler derivative,
scaled by the inverse width. At nondifferentiability points both derivatives take value zero. -/
theorem normalizedDerivOfComplex_eq_mul_deriv_cuspFunction {h : ℝ} (hh : h ≠ 0) {f : ℍ → ℂ}
    (hp : Function.Periodic (f ∘ ofComplex) h) (τ : ℍ) :
    normalizedDerivOfComplex f τ = (h : ℂ)⁻¹ *
      Function.Periodic.qParam h τ * deriv (cuspFunction h f) (Function.Periodic.qParam h τ) := by
  simp only [_root_.UpperHalfPlane.cuspFunction]
  have he : Function.Periodic.cuspFunction h (f ∘ ofComplex) ∘ Function.Periodic.qParam h =
      f ∘ ofComplex :=
    funext (Function.Periodic.eq_cuspFunction hh hp)
  have hq := TauCeti.Periodic.hasDerivAt_qParam h (τ : ℂ)
  by_cases hf : DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ)
  · have hc := Function.Periodic.differentiableAt_cuspFunction hh hp hf
    have hd := (hc.hasDerivAt.comp (τ : ℂ) hq).deriv
    rw [he] at hd
    rw [normalizedDerivOfComplex, hd]
    field_simp [Complex.two_pi_I_ne_zero, hh]
  · have hc : ¬ DifferentiableAt ℂ (Function.Periodic.cuspFunction h (f ∘ ofComplex))
        (Function.Periodic.qParam h τ) := by
      intro hc
      apply hf
      rw [← he]
      exact hc.comp (τ : ℂ) hq.differentiableAt
    rw [normalizedDerivOfComplex, deriv_zero_of_not_differentiableAt hf,
      deriv_zero_of_not_differentiableAt hc]
    simp

/-- The normalized derivative preserves the period of any function. -/
theorem periodic_normalizedDerivOfComplex_comp_ofComplex {h : ℝ} {f : ℍ → ℂ}
    (hp : Function.Periodic (f ∘ ofComplex) h) :
    Function.Periodic (normalizedDerivOfComplex f ∘ ofComplex) h := by
  apply _root_.UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  simpa only [normalizedDerivOfComplex, _root_.UpperHalfPlane.coe_vadd, add_comm] using
    congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) (hp.deriv (τ : ℂ))

/-- The normalized derivative preserves meromorphy of an ordinary periodic cusp germ. -/
theorem meromorphicAt_cuspFunction_normalizedDerivOfComplex {h : ℝ} {f : ℍ → ℂ}
    (hp : Function.Periodic (f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (normalizedDerivOfComplex f)) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact meromorphicAt_cuspFunction_of_nonpos hh
  rw [funext (normalizedDerivOfComplex_eq_mul_deriv_cuspFunction hh.ne' hp)]
  have hd : MeromorphicAt (fun q : ℂ ↦ (h : ℂ)⁻¹ * q * deriv (cuspFunction h f) q) 0 :=
    ((MeromorphicAt.const (h : ℂ)⁻¹ 0).mul analyticAt_id.meromorphicAt).mul hm.deriv
  exact hd.congr (cuspFunction_comp_qParam_eventuallyEq_nhdsNE hh).symm

/-- Every normalized derivative iterate preserves meromorphy of an ordinary periodic cusp germ. -/
theorem meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex {h : ℝ} {f : ℍ → ℂ}
    (hp : Function.Periodic (f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h f) 0) (j : ℕ) :
    MeromorphicAt (cuspFunction h (normalizedDerivOfComplex^[j] f)) 0 := by
  induction j generalizing f with
  | zero => simpa using hm
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (periodic_normalizedDerivOfComplex_comp_ofComplex hp)
      (meromorphicAt_cuspFunction_normalizedDerivOfComplex hp hm)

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
