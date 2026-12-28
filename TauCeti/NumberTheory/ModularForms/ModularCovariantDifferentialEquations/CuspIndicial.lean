/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Derivative
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.CuspFunction

/-!
# The indicial test for monic modular differential equations

The changing-weight Serre iterates of one function with a convergent shifted
cusp germ determine the later cusp germs. Their leading coefficients give the indicial polynomial
of a monic Serre equation at the full-group cusp. Representations use the canonical cusp function.
For functions analytic at the logarithmic lift, the monic Euler expansion holds at slit-plane
points of some punctured neighbourhood of zero. It presents the monic Serre equation as an
Euler-type equation whose lower
coefficients are analytic at the cusp, with an explicit next-to-leading coefficient.
-/

public section
noncomputable section

open UpperHalfPlane ModularForm Derivative
open scoped BigOperators Manifold Topology

namespace TauCeti.ModularCovariantDifferentialEquations

open TauCeti.EisensteinSeries

/-- Eventual initial holomorphy on canonical lifts suffices for every Serre iterate
`serreIter k j f`. -/
theorem eventually_mdifferentiableAt_serreIter_lift (k : ℂ) {f : ℍ → ℂ}
    (h0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (f) (ofComplex (Function.Periodic.invQParam 1 q)))
    (j : ℕ) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (serreIter k j f)
        (ofComplex (Function.Periodic.invQParam 1 q)) := by
  have hnear := eventually_nhdsNE_eventually_nhds_iff.mpr h0
  have hball : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq
    exact mem_ball_zero_iff.mp hq
  filter_upwards [hnear, hball] with q hqnear hq1
  intro hqslit
  have hq0 := Complex.slitPlane_ne_zero hqslit
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq1 hq0
  have hcomp : ∀ᶠ z in 𝓝 q,
      DifferentiableAt ℂ (f ∘ ofComplex) (Function.Periodic.invQParam 1 z) := by
    filter_upwards [hqnear, Complex.isOpen_slitPlane.mem_nhds hqslit,
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq1))] with z hz hzslit hzball
    have hz0 := Complex.slitPlane_ne_zero hzslit
    have hzim := Function.Periodic.im_invQParam_pos_of_norm_lt_one
      zero_lt_one (mem_ball_zero_iff.mp hzball) hz0
    have h := UpperHalfPlane.mdifferentiableAt_iff.mp (hz hzslit)
    rwa [ofComplex_apply_of_im_pos hzim] at h
  have hlift : ∀ᶠ z in 𝓝 (Function.Periodic.invQParam 1 q),
      DifferentiableAt ℂ (f ∘ ofComplex) z := by
    rw [← TauCeti.UpperHalfPlane.map_invQParam_nhds 1 one_ne_zero hqslit]
    exact hcomp
  have hj :=
    (TauCeti.SerreDerivative.eventually_differentiableAt_serreIter_comp_ofComplex
      k him hlift j).self_of_nhds
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  rwa [ofComplex_apply_of_im_pos him]


/-- The full monic expression with arbitrary scalar lower coefficients. -/
def monicSerreOperator (s : ℕ) (b : Fin s → ℍ → ℂ)
    (J : ℕ → ℍ → ℂ) : ℍ → ℂ :=
  J s + ∑ j : Fin s, b j * J j.val

@[simp] theorem monicSerreOperator_apply (s : ℕ) (b : Fin s → ℍ → ℂ)
    (J : ℕ → ℍ → ℂ) (τ : ℍ) :
    monicSerreOperator s b J τ = J s τ + ∑ j : Fin s, b j τ * J j.val τ := by
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]

/-- The scalar factor of a width-one cusp representation with integral shift `n`. -/
def cuspPrefactor (n : ℤ) (r q : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 q) * q ^ n

/-- The scalar cusp prefactor in the logarithmic coordinate. -/
theorem cuspPrefactor_def (n : ℤ) (r q : ℂ) :
    cuspPrefactor n r q =
      Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 q) * q ^ n := by
  rfl

/-- At a nonzero cusp coordinate the logarithmic prefactor is a principal complex power. -/
theorem cuspPrefactor_eq_cpow (n : ℤ) (r : ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspPrefactor n r q = q ^ ((n : ℂ) + r) := by
  rw [cuspPrefactor_def]
  symm
  rw [Complex.cpow_add _ _ hq, Complex.cpow_intCast, mul_comm (q ^ n)]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hq]
  congr 1
  simp only [Function.Periodic.invQParam, Complex.ofReal_one]
  field_simp [Complex.two_pi_I_ne_zero]

open Function.Periodic in
/-- On the logarithmic lift, the integer and complex shifts combine into one exponential. -/
theorem cuspPrefactor_eq_qParam (n : ℤ) (r : ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspPrefactor n r q = qParam 1 (((n : ℂ) + r) * invQParam 1 q) := by
  rw [cuspPrefactor_def, add_mul, TauCeti.Periodic.qParam_add, mul_comm]
  congr 1
  · have h := TauCeti.Periodic.qParam_zpow (h := 1) (invQParam 1 q) n
    rw [qParam_right_inv one_ne_zero hq] at h
    rw [h, qParam, ← mul_assoc]
  · simp [qParam, mul_assoc]

/-- The scalar cusp prefactor is nonzero at every nonzero cusp coordinate. -/
theorem cuspPrefactor_ne_zero (n : ℤ) (r : ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspPrefactor n r q ≠ 0 := by
  rw [cuspPrefactor_eq_cpow n r hq]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

/-- The canonical cusp function has the prescribed scalar-prefactor representation. -/
def IsCuspRep (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) (q : ℂ) : Prop :=
  _root_.UpperHalfPlane.cuspFunction 1 F q = cuspPrefactor n r q * v q

/-- Characterize a cusp representation without unfolding its implementation. -/
theorem isCuspRep_iff (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) (q : ℂ) :
    IsCuspRep n r F v q ↔
      _root_.UpperHalfPlane.cuspFunction 1 F q = cuspPrefactor n r q * v q :=
  Iff.rfl

/-- This predicate asserts that `v` is analytic at 0 and represents the width-one cusp
function of `F` with prefactor `cuspPrefactor n r` near 0. -/
def HasShiftedCuspGerm (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ v 0 ∧ ∀ᶠ q in 𝓝[≠] (0 : ℂ), IsCuspRep n r F v q

/-- Characterize an analytic shifted germ by its local cusp representation. -/
theorem hasShiftedCuspGerm_iff (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) :
    HasShiftedCuspGerm n r F v ↔
      AnalyticAt ℂ v 0 ∧ ∀ᶠ q in 𝓝[≠] (0 : ℂ), IsCuspRep n r F v q :=
  Iff.rfl

/-- Differentiate the scalar cusp prefactor on its principal slit-plane branch. -/
theorem hasDerivAt_cuspPrefactor (n : ℤ) (r : ℂ) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) :
    HasDerivAt (cuspPrefactor n r)
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have heq : cuspPrefactor n r =ᶠ[𝓝 q] fun z ↦ z ^ ((n : ℂ) + r) := by
    filter_upwards [eventually_ne_nhds hq0] with z hz
    exact cuspPrefactor_eq_cpow n r hz
  have hd := (Complex.hasStrictDerivAt_cpow_const (c := (n : ℂ) + r) hq).hasDerivAt
  rw [Complex.cpow_sub _ _ hq0, Complex.cpow_one, div_eq_mul_inv] at hd
  simpa only [cuspPrefactor_eq_cpow n r hq0, mul_assoc] using
    hd.congr_of_eventuallyEq heq

/-- A local shifted cusp identity forces holomorphy at its canonical slit-plane lift. -/
private theorem mdifferentiableAt_lift_of_local_representation
    {n : ℤ} {r : ℂ} {F : ℍ → ℂ} {v : ℂ → ℂ} {q : ℂ}
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1)
    (hv : DifferentiableAt ℂ v q)
    (hrep : ∀ᶠ z in 𝓝 q, IsCuspRep n r F v z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (ofComplex (Function.Periodic.invQParam 1 q)) := by
  have hq0 := Complex.slitPlane_ne_zero hq
  have hinv : HasStrictDerivAt (Function.Periodic.invQParam 1)
      (((2 * Real.pi * Complex.I)⁻¹) * q⁻¹) q := by
    simpa only [Complex.ofReal_one, one_div] using
      TauCeti.UpperHalfPlane.hasStrictDerivAt_invQParam 1 hq
  have hd0 : ((2 * Real.pi * Complex.I)⁻¹) * q⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero Complex.two_pi_I_ne_zero) (inv_ne_zero hq0)
  let L := hinv.localInverse (Function.Periodic.invQParam 1) _ q hd0
  let t := Function.Periodic.invQParam 1 q
  have hL : DifferentiableAt ℂ L t := (hinv.to_localInverse hd0).hasDerivAt.differentiableAt
  have hLq : L t = q := (hinv.eventually_left_inverse hd0).self_of_nhds
  have hright : ∀ᶠ z in 𝓝 t, Function.Periodic.invQParam 1 (L z) = z :=
    hinv.eventually_right_inverse hd0
  have hp := (hasDerivAt_cuspPrefactor n r hq).differentiableAt
  have hA : DifferentiableAt ℂ (fun z => cuspPrefactor n r z * v z) (L t) := by
    rw [hLq]
    exact hp.mul hv
  have hnear : ∀ᶠ z in 𝓝 t, IsCuspRep n r F v (L z) := by
    have hcont := hL.continuousAt.tendsto
    rw [hLq] at hcont
    exact hcont.eventually hrep
  have heq : (F ∘ ofComplex) =ᶠ[𝓝 t]
      (fun z => cuspPrefactor n r (L z) * v (L z)) := by
    filter_upwards [hnear, hright, hL.continuousAt.tendsto.eventually
      (eventually_ne_nhds (show L t ≠ 0 by rwa [hLq]))] with z hz hr hz0
    have h := (isCuspRep_iff _ _ _ _ _).mp hz
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz0, hr] at h
    exact h
  have hF : DifferentiableAt ℂ (F ∘ ofComplex) t :=
    (hA.comp t hL).congr_of_eventuallyEq heq
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq1 hq0
  rwa [ofComplex_apply_of_im_pos him]

/-- The full shifted analytic germ already supplies eventual initial holomorphy on slit lifts. -/
theorem HasShiftedCuspGerm.eventually_mdifferentiableAt_lift
    {n : ℤ} {r : ℂ} {F : ℍ → ℂ} {v : ℂ → ℂ}
    (h : HasShiftedCuspGerm n r F v) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
        (ofComplex (Function.Periodic.invQParam 1 q)) := by
  rcases (hasShiftedCuspGerm_iff _ _ _ _).mp h with ⟨han, hrep⟩
  have hnear := eventually_nhdsNE_eventually_nhds_iff.mpr hrep
  have hv : ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ v q :=
    han.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hball : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq
    exact mem_ball_zero_iff.mp hq
  filter_upwards [hnear, hv, hball] with q hq hvq hq1
  intro hslit
  exact mdifferentiableAt_lift_of_local_representation hslit hq1
    hvq.differentiableAt hq

/-- The analytic cusp germs forced by an initial germ and the changing-weight Serre recurrence. -/
def shiftedSerreCuspGerm (k : ℂ) (n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => v₀
  | j + 1 => fun q => q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
      (((n : ℂ) + r) - (k + 2 * j) / 12 *
        _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) *
        shiftedSerreCuspGerm k n r v₀ j q

@[simp] theorem shiftedSerreCuspGerm_zero (k : ℂ) (n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) :
    shiftedSerreCuspGerm k n r v₀ 0 = v₀ := by rfl

@[simp] theorem shiftedSerreCuspGerm_succ (k : ℂ) (n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ)
    (j : ℕ) (q : ℂ) :
    shiftedSerreCuspGerm k n r v₀ (j + 1) q =
      q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
        (((n : ℂ) + r) - (k + 2 * j) / 12 *
        _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) *
          shiftedSerreCuspGerm k n r v₀ j q := by rfl

/-- Analyticity of the initial germ propagates to every germ forced by the Serre recurrence. -/
theorem analyticAt_shiftedSerreCuspGerm_zero {k : ℂ} {n : ℤ} {r : ℂ} {v₀ : ℂ → ℂ}
    (hv₀ : AnalyticAt ℂ v₀ 0) :
    ∀ j, AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) 0 := by
  intro j
  induction j with
  | zero => simpa using hv₀
  | succ j ih =>
      rw [funext (shiftedSerreCuspGerm_succ k n r v₀ j)]
      exact (analyticAt_id.mul ih.deriv).add
        ((analyticAt_const.sub
          (analyticAt_const.mul analyticAt_cuspFunction_E2_zero)).mul ih)

theorem shiftedSerreCuspGerm_succ_apply_zero
    (k : ℂ) (n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) (j : ℕ) :
    shiftedSerreCuspGerm k n r v₀ (j + 1) 0 =
      (((n : ℂ) + r) - (k + 2 * j) / 12) *
        shiftedSerreCuspGerm k n r v₀ j 0 := by
  simp only [shiftedSerreCuspGerm_succ, zero_mul, zero_add, cuspFunction_E2_zero, mul_one]

/-- One Serre step has the canonical cusp germ forced by the recurrence. -/
private theorem shifted_serre_next_on_slit
    {k : ℂ} {n : ℤ} {r : ℂ} {f : ℍ → ℂ} {v : ℂ → ℂ}
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq₁ : ‖q‖ < 1)
    (hJj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (serreIter k j f)
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hnear : ∀ᶠ z in 𝓝 q, IsCuspRep n r (serreIter k j f) v z)
    (hvq : DifferentiableAt ℂ v q) :
    _root_.UpperHalfPlane.cuspFunction 1 (serreIter k (j + 1) f) q =
      cuspPrefactor n r q *
        (q * deriv v q +
          (((n : ℂ) + r) - (k + 2 * j) / 12 *
        _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) * v q) := by
  have hq₀ : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hraw := TauCeti.UpperHalfPlane.mul_deriv_cuspFunction_eq_width_mul_normalizedDerivOfComplex
    1 zero_lt_one hJj hq hq₁
  simp only [Complex.ofReal_one, one_mul] at hraw
  have hnear' : _root_.UpperHalfPlane.cuspFunction 1 (serreIter k j f) =ᶠ[𝓝 q]
      fun z ↦ cuspPrefactor n r z * v z :=
    hnear.mono fun z hz ↦ (isCuspRep_iff n r (serreIter k j f) v z).mp hz
  rw [hnear'.deriv_eq] at hraw
  have hpderiv : deriv (fun z ↦ cuspPrefactor n r z * v z) q =
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) * v q +
        cuspPrefactor n r q * deriv v q :=
    ((hasDerivAt_cuspPrefactor n r hq).mul hvq.hasDerivAt).deriv
  rw [hpderiv] at hraw
  have hstep := congrFun (TauCeti.serreIter_succ k j f)
    (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q))
  rw [_root_.Derivative.serreDerivative_apply,
    ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀ (serreIter k j f),
    ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀ _root_.EisensteinSeries.E2,
    hnear'.self_of_nhds] at hstep
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀, hstep]
  rw [← hraw]
  field_simp [hq₀]
  ring

/-- The initial germ forces every later canonical cusp representation at slit-plane points
of some punctured neighbourhood of 0. -/
theorem HasShiftedCuspGerm.eventually_isCuspRep_shiftedSerreCuspGerm
    {n : ℤ} {r : ℂ} {f : ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hF : HasShiftedCuspGerm n r f v₀) (k : ℂ) (j : ℕ) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      IsCuspRep n r (serreIter k j f) (shiftedSerreCuspGerm k n r v₀ j) q := by
  rcases (hasShiftedCuspGerm_iff n r f v₀).mp hF with ⟨hv₀, hrep₀⟩
  induction j with
  | zero =>
      filter_upwards [hrep₀] with q hq
      intro _
      simpa using hq
  | succ j ih =>
      have hmd := eventually_mdifferentiableAt_serreIter_lift k
        hF.eventually_mdifferentiableAt_lift j
      have hnear := eventually_nhdsNE_eventually_nhds_iff.mpr ih
      have han : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
          AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) q :=
        (analyticAt_shiftedSerreCuspGerm_zero (k := k) hv₀ j).eventually_analyticAt.filter_mono
          nhdsWithin_le_nhds
      have hball : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 := by
        filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq
        exact mem_ball_zero_iff.mp hq
      filter_upwards [hnear, han, hball, hmd] with q hqnear hqan hq₁ hqmd
      intro hqslit
      have hrep : ∀ᶠ z in 𝓝 q,
          IsCuspRep n r (serreIter k j f) (shiftedSerreCuspGerm k n r v₀ j) z := by
        filter_upwards [hqnear, Complex.isOpen_slitPlane.mem_nhds hqslit]
          with z hz hzslit
        exact hz hzslit
      simpa only [IsCuspRep, shiftedSerreCuspGerm_succ] using
        shifted_serre_next_on_slit j hqslit hq₁ (hqmd hqslit)
          hrep hqan.differentiableAt

/-- The polynomial contributed by the first `j` changing-weight Serre steps. -/
def serreIndicialFactorEval (k : ℂ) (j : ℕ) (X : ℂ) : ℂ :=
  ∏ t ∈ Finset.range j, (X - (k + 2 * t) / 12)

/-- The indicial polynomial of a monic Serre equation from its cusp coefficient values. -/
def serreIndicialPolynomialEval (k : ℂ) (s : ℕ)
    (b0 : Fin s → ℂ) (X : ℂ) : ℂ :=
  serreIndicialFactorEval k s X + ∑ j : Fin s, b0 j * serreIndicialFactorEval k j.val X

@[simp] theorem serreIndicialFactorEval_zero (k : ℂ) (X : ℂ) :
    serreIndicialFactorEval k 0 X = 1 := by simp [serreIndicialFactorEval]

theorem serreIndicialPolynomialEval_def (k : ℂ) (s : ℕ) (b0 : Fin s → ℂ) (X : ℂ) :
    serreIndicialPolynomialEval k s b0 X =
      serreIndicialFactorEval k s X + ∑ j : Fin s, b0 j * serreIndicialFactorEval k j.val X := by
  rfl

@[simp] theorem serreIndicialFactorEval_succ (k : ℂ) (j : ℕ) (X : ℂ) :
    serreIndicialFactorEval k (j + 1) X =
      serreIndicialFactorEval k j X * (X - (k + 2 * j) / 12) := by
  simp [serreIndicialFactorEval, Finset.prod_range_succ]

/-- The recursively constructed cusp germs have the expected indicial leading coefficients. -/
theorem shiftedSerreCuspGerm_apply_zero (k : ℂ) (n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) (j : ℕ) :
    shiftedSerreCuspGerm k n r v₀ j 0 =
      serreIndicialFactorEval k j ((n : ℂ) + r) * v₀ 0 := by
  induction j with
  | zero => simp [serreIndicialFactorEval]
  | succ j ih =>
      rw [shiftedSerreCuspGerm_succ_apply_zero, ih, serreIndicialFactorEval_succ]
      ring

/-- Analytic germs at zero representing the lower coefficients' width-one cusp functions. -/
def HasCuspCoefficientGerms {s : ℕ} (b : Fin s → ℍ → ℂ)
    (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ) : Prop :=
  (∀ j, AnalyticAt ℂ (β j) 0) ∧ (∀ j, β j 0 = b0 j) ∧
    ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), _root_.UpperHalfPlane.cuspFunction 1 (b j) q = β j q

/-- Characterize the analytic coefficient representatives through their canonical cusp functions. -/
theorem hasCuspCoefficientGerms_iff {s : ℕ} (b : Fin s → ℍ → ℂ)
    (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ) :
    HasCuspCoefficientGerms b b0 β ↔
      (∀ j, AnalyticAt ℂ (β j) 0) ∧ (∀ j, β j 0 = b0 j) ∧
        ∀ j, ∀ᶠ q in 𝓝[≠] (0 : ℂ), _root_.UpperHalfPlane.cuspFunction 1 (b j) q = β j q :=
  Iff.rfl

/-- Disc-wide canonical representatives specialize to the local coefficient-germ interface. -/
theorem HasCuspCoefficientGerms.of_disc {s : ℕ} {b : Fin s → ℍ → ℂ}
    {b0 : Fin s → ℂ} {β : Fin s → ℂ → ℂ}
    (hβ : ∀ j, AnalyticAt ℂ (β j) 0) (hβ0 : ∀ j, β j 0 = b0 j)
    (hrep : ∀ j q, ‖q‖ < 1 → q ≠ 0 →
      _root_.UpperHalfPlane.cuspFunction 1 (b j) q = β j q) :
    HasCuspCoefficientGerms b b0 β := by
  apply (hasCuspCoefficientGerms_iff b b0 β).mpr
  refine ⟨hβ, hβ0, fun j => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
  exact hrep j q (mem_ball_zero_iff.mp hq) hq₀


private theorem analyticAt_serreEuler_cuspRep (l : ℂ) (F : ℍ → ℂ) (c : ℂ → ℂ)
    (hc : AnalyticAt ℂ c 0)
    (h : ∀ q ∈ Complex.slitPlane, ‖q‖ < 1 →
      _root_.UpperHalfPlane.cuspFunction 1 F q = c q) :
    AnalyticAt ℂ
      (serreEuler l (_root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2) c) 0 ∧
      ∀ q ∈ Complex.slitPlane, ‖q‖ < 1 →
        _root_.UpperHalfPlane.cuspFunction 1 (Derivative.serreDerivative l F) q =
        serreEuler l (_root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2) c q := by
  constructor
  · rw [funext (serreEuler_apply l _ c)]
    exact hc.eulerDeriv.sub
      ((analyticAt_const.mul analyticAt_cuspFunction_E2_zero).mul hc)
  · intro q hs hq
    have heq : _root_.UpperHalfPlane.cuspFunction 1 F =ᶠ[𝓝 q] c := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs,
        Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with z hz hz'
      exact h z hz (mem_ball_zero_iff.mp hz')
    have hq₀ := Complex.slitPlane_ne_zero hs
    have hD : eulerDeriv (_root_.UpperHalfPlane.cuspFunction 1 F) q =
        Derivative.normalizedDerivOfComplex F
          (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) := by
      simpa only [Function.iterate_one, Complex.ofReal_one, one_pow, one_mul,
        TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀] using
        TauCeti.UpperHalfPlane.eulerDeriv_iterate_cuspFunction (h := 1) one_pos.le 1 hs hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀, Derivative.serreDerivative_apply,
      ← hD, ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀ F,
      ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀ _root_.EisensteinSeries.E2]
    simp only [serreEuler_apply, heq.eulerDeriv_eq, heq.eq_of_nhds, div_eq_mul_inv]

open scoped Derivative in
private theorem exists_analyticAt_cuspFunction_serreIterCoeff (k : ℂ) (j t : ℕ) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c 0 ∧
      ∀ q ∈ Complex.slitPlane, ‖q‖ < 1 →
        _root_.UpperHalfPlane.cuspFunction 1 (serreIterCoeff k j t) q = c q := by
  induction j generalizing t with
  | zero =>
    cases t with
    | zero =>
      refine ⟨1, analyticAt_const, fun q hq _ => ?_⟩
      rw [serreIterCoeff_zero_zero, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero
        (Complex.slitPlane_ne_zero hq)]
      rfl
    | succ t =>
      refine ⟨0, analyticAt_const, fun q hq _ => ?_⟩
      rw [serreIterCoeff_zero_succ, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero
        (Complex.slitPlane_ne_zero hq)]
      rfl
  | succ j ih =>
    let l : ℂ := k + 2 * j
    cases t with
    | zero =>
      obtain ⟨c, hc, heq⟩ := ih 0
      rw [serreIterCoeff_succ_zero]
      exact ⟨_, analyticAt_serreEuler_cuspRep l _ c hc heq⟩
    | succ t =>
      obtain ⟨c, hc, heq⟩ := ih (t + 1)
      obtain ⟨d, hd, heq'⟩ := ih t
      obtain ⟨h₁, h₂⟩ :=
        analyticAt_serreEuler_cuspRep l _ c hc heq
      refine ⟨_, h₁.add hd, fun q hs hq => ?_⟩
      have hq₀ := Complex.slitPlane_ne_zero hs
      have h₃ := h₂ q hs hq
      have h₄ := heq' q hs hq
      simp only [serreIterCoeff_succ_succ,
        TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀, Pi.add_apply] at h₃ h₄ ⊢
      rw [h₃, h₄]

private theorem sum_mul_serreIterCoeff_last (k : ℂ) (n : ℕ)
    (b : Fin (n + 1) → ℂ) (τ : ℍ) :
    ∑ j : Fin (n + 1), b j * serreIterCoeff k j.val n τ = b (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have hzero (j : Fin n) : serreIterCoeff k j.val n τ = 0 :=
    congrFun (serreIterCoeff_eq_zero_of_lt k j.isLt) τ
  simp [hzero]

private theorem sum_monicEuler_terms {n : ℕ} (a v : ℕ → ℂ) (b : Fin (n + 1) → ℂ)
    (c : Fin (n + 1) → ℕ → ℂ) :
    (∑ t ∈ Finset.range (n + 1), a t * v t) +
      ∑ j : Fin (n + 1), b j * ∑ t ∈ Finset.range (n + 1), c j t * v t =
    ∑ t ∈ Finset.range (n + 1), (a t + ∑ j : Fin (n + 1), b j * c j t) * v t := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ)]

open scoped Derivative in
/-- At the width-one cusp, a monic Serre operator of order `n + 1` with analytic lower coefficient
germs has a monic Euler-derivative expansion for every `f` analytic at the logarithmic lift, at
slit-plane points of some punctured neighbourhood of zero. Its lower coefficients `u` are analytic
at zero, and both `u` and the neighbourhood are independent of `f`. The coefficient of the
`n`-th Euler derivative
is the final lower Serre coefficient minus `(n + 1) * (k + n) / 12` times the cusp function of
`E₂`. -/
theorem HasCuspCoefficientGerms.exists_monicSerreOperator_eulerExpansion
    (k : ℂ) {n : ℕ} {b : Fin (n + 1) → ℍ → ℂ} {b₀ : Fin (n + 1) → ℂ}
    {β : Fin (n + 1) → ℂ → ℂ} (hb : HasCuspCoefficientGerms b b₀ β) :
    ∃ u : Fin (n + 1) → ℂ → ℂ, (∀ t, AnalyticAt ℂ (u t) 0) ∧
      ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
        u (Fin.last n) q = β (Fin.last n) q -
          (((n + 1 : ℕ) : ℂ) * (k + (n : ℂ)) * 12⁻¹ *
            _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) ∧
        ∀ (f : ℍ → ℂ),
          AnalyticAt ℂ (f ∘ ofComplex) (Function.Periodic.invQParam 1 q) →
          _root_.UpperHalfPlane.cuspFunction 1
            (monicSerreOperator (n + 1) b (fun j ↦ serreIter k j f)) q =
            eulerDeriv^[n + 1] (_root_.UpperHalfPlane.cuspFunction 1 f) q +
              ∑ t : Fin (n + 1),
                u t q * eulerDeriv^[t.val] (_root_.UpperHalfPlane.cuspFunction 1 f) q := by
  obtain ⟨hβ, _, hbq⟩ := (hasCuspCoefficientGerms_iff b b₀ β).mp hb
  choose c hc hrep using exists_analyticAt_cuspFunction_serreIterCoeff k
  refine ⟨fun t ↦ c (n + 1) t + ∑ j : Fin (n + 1), β j * c j.val t,
    fun t ↦ (hc (n + 1) t).add
      (Finset.univ.analyticAt_sum fun j _ ↦ (hβ j).mul (hc j.val t)), ?_⟩
  have hball : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq
    exact mem_ball_zero_iff.mp hq
  filter_upwards [hball, Filter.eventually_all.mpr hbq] with q hq hβq hs
  have hq₀ := Complex.slitPlane_ne_zero hs
  let τ := _root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)
  have hcq (j t : ℕ) : c j t q = serreIterCoeff k j t τ := by
    rw [← hrep j t q hs hq, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀]
  have hbτ (j : Fin (n + 1)) : b j τ = β j q := by
    simpa only [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀] using hβq j
  constructor
  · simp only [Fin.val_last, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hcq,
      serreIterCoeff_succ_self, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀]
    rw [sum_mul_serreIterCoeff_last]
    ring
  · intro f hf
    let v (t : ℕ) := eulerDeriv^[t] (_root_.UpperHalfPlane.cuspFunction 1 f) q
    have hD (t : ℕ) : D^[t] f τ = v t := by
      simpa only [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀, Complex.ofReal_one,
        one_pow, one_mul, v, τ] using
        (TauCeti.UpperHalfPlane.eulerDeriv_iterate_cuspFunction
        (h := 1) one_pos.le t hs hq).symm
    have hsum {j m : ℕ} (hj : j < m) : serreIter k j f τ =
        ∑ t ∈ Finset.range m, c j t q * v t := by
      rw [serreIter_eq_sum_range (f := f) k τ (by
        have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq₀
        simpa only [τ, ofComplex_apply_of_im_pos him] using hf) hj]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← hcq j t, hD t]
    have htop : serreIter k (n + 1) f τ =
        v (n + 1) + ∑ t ∈ Finset.range (n + 1), c (n + 1) t q * v t := by
      rw [hsum (Nat.lt_succ_self (n + 1)), Finset.sum_range_succ,
        hcq (n + 1) (n + 1), serreIterCoeff_self, Pi.one_apply, one_mul, add_comm]
    have hlower (j : Fin (n + 1)) : serreIter k j.val f τ =
        ∑ t ∈ Finset.range (n + 1), c j.val t q * v t := hsum j.isLt
    have hv (t : ℕ) : eulerDeriv^[t] (_root_.UpperHalfPlane.cuspFunction 1 f) q = v t := rfl
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀, monicSerreOperator_apply, htop]
    dsimp only [τ] at hbτ hlower
    simp only [hv, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hbτ, hlower]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
      (c (n + 1) t q + ∑ j : Fin (n + 1), β j q * c j.val t q) * v t), add_assoc,
      sum_monicEuler_terms]

/-- The monic equation becomes the punctured canonical cusp equation. -/
private theorem actual_cusp_monic_eq_zero {n : ℤ} {r : ℂ} {s : ℕ}
    {b : Fin s → ℍ → ℂ} {β : Fin s → ℂ → ℂ}
    {J : ℕ → ℍ → ℂ} {v : ℕ → ℂ → ℂ}
    {q : ℂ}
    (heq : monicSerreOperator s b J
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0)
    (hq0 : q ≠ 0)
    (hs : IsCuspRep n r (J s) (v s) q)
    (hj : ∀ j : Fin s, IsCuspRep n r (J j.val) (v j.val) q)
    (hb : ∀ j : Fin s, _root_.UpperHalfPlane.cuspFunction 1 (b j) q = β j q) :
    v s q + ∑ j : Fin s, β j q * v j.val q = 0 := by
  have heqτ := heq
  simp only [monicSerreOperator, Pi.add_apply, Finset.sum_apply, Pi.mul_apply] at heqτ
  simp_rw [← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0] at heqτ
  have hs' := (isCuspRep_iff n r (J s) (v s) q).1 hs
  have hjs (j : Fin s) := (isCuspRep_iff n r (J j.val) (v j.val) q).1 (hj j)
  simp_rw [hs', hjs, hb] at heqτ
  have hpref : cuspPrefactor n r q ≠ 0 :=
    cuspPrefactor_ne_zero n r hq0
  apply (mul_eq_zero.mp ?_).resolve_left hpref
  convert heqτ using 1
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem actual_cusp_monic_eventually_zero_on_pos
    {k : ℂ} {n : ℤ} {r : ℂ} {s : ℕ} {b : Fin s → ℍ → ℂ} {b₀ : Fin s → ℂ}
    {β : Fin s → ℂ → ℂ} {f : ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hF : HasShiftedCuspGerm n r f v₀)
    (hb : HasCuspCoefficientGerms b b₀ β)
    (heq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      monicSerreOperator s b (fun j ↦ serreIter k j f)
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    (fun x : ℝ => shiftedSerreCuspGerm k n r v₀ s x +
      ∑ j : Fin s, β j x * shiftedSerreCuspGerm k n r v₀ j.val x) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] 0 := by
  rcases (hasCuspCoefficientGerms_iff b b₀ β).mp hb with ⟨_, _, hb_rep⟩
  have hqNE := (Complex.tendsto_ofReal_nhdsGT_nhdsNE 0)
  have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  have hs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0),
      (x : ℂ) ∈ Complex.slitPlane →
        IsCuspRep n r (serreIter k s f) (shiftedSerreCuspGerm k n r v₀ s) (x : ℂ) :=
    hqNE.eventually (hF.eventually_isCuspRep_shiftedSerreCuspGerm k s)
  have hjs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ j : Fin s,
      (x : ℂ) ∈ Complex.slitPlane →
        IsCuspRep n r (serreIter k j.val f) (shiftedSerreCuspGerm k n r v₀ j.val) (x : ℂ) :=
    Filter.eventually_all.mpr (fun j => hqNE.eventually
      (hF.eventually_isCuspRep_shiftedSerreCuspGerm k j.val))
  have hbs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ j : Fin s,
      _root_.UpperHalfPlane.cuspFunction 1 (b j) x = β j x :=
    Filter.eventually_all.mpr (fun j => hqNE.eventually (hb_rep j))
  have heqs := hqNE.eventually heq
  filter_upwards [hpos, hs, hjs, hbs, heqs] with x hx hs hjs hbs heqs
  have hx₀ : (x : ℂ) ≠ 0 := by simpa using (ne_of_gt hx : x ≠ 0)
  have hslit := Complex.ofReal_mem_slitPlane.2 hx
  exact actual_cusp_monic_eq_zero (heqs hslit) hx₀ (hs hslit)
    (fun j => hjs j hslit) hbs

private theorem actual_cusp_monic_eq_zero_at_cusp
    {k : ℂ} {n : ℤ} {r : ℂ} {s : ℕ} {b : Fin s → ℍ → ℂ} {b₀ : Fin s → ℂ}
    {β : Fin s → ℂ → ℂ} {f : ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hF : HasShiftedCuspGerm n r f v₀)
    (hb : HasCuspCoefficientGerms b b₀ β)
    (heq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      monicSerreOperator s b (fun j ↦ serreIter k j f)
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    shiftedSerreCuspGerm k n r v₀ s 0 +
      ∑ j : Fin s, β j 0 * shiftedSerreCuspGerm k n r v₀ j.val 0 = 0 := by
  rcases (hasShiftedCuspGerm_iff n r f v₀).mp hF with ⟨hv₀, _⟩
  rcases (hasCuspCoefficientGerms_iff b b₀ β).mp hb with ⟨hb_an, _, _⟩
  let E : ℂ → ℂ := fun q => shiftedSerreCuspGerm k n r v₀ s q +
    ∑ j : Fin s, β j q * shiftedSerreCuspGerm k n r v₀ j.val q
  have hEcont : ContinuousAt E 0 := by
    have hvcont (j : ℕ) : ContinuousAt (shiftedSerreCuspGerm k n r v₀ j) 0 :=
      (analyticAt_shiftedSerreCuspGerm_zero (k := k) hv₀ j).continuousAt
    have hbcont (j : Fin s) : ContinuousAt (β j) 0 := (hb_an j).continuousAt
    dsimp only [E]
    fun_prop
  have hq : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Complex.tendsto_ofReal_nhdsGT_nhdsNE 0).mono_right nhdsWithin_le_nhds
  have hEpos : (fun x : ℝ => E x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] 0 := by
    simpa only [E] using actual_cusp_monic_eventually_zero_on_pos hF hb heq
  have hleft := hEcont.tendsto.comp hq
  have hright : Filter.Tendsto (fun _ : ℝ => (0 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
  exact tendsto_nhds_unique (hleft.congr' hEpos) hright

/-- If a Serre solution has a shifted convergent initial cusp germ with `v₀ 0 ≠ 0`,
and the lower coefficients have analytic cusp germs with values `b0` at zero, then
`serreIndicialPolynomialEval k s b0` vanishes at the exponent `n + r`.
The monic equation is required eventually on the canonical slit-plane cusp lifts. -/
theorem serreIndicialPolynomialEval_apply_eq_zero_of_monicSerreOperator_eq_zero
    (k : ℂ) (n : ℤ) (r : ℂ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ)
    (f : ℍ → ℂ) (v₀ : ℂ → ℂ)
    (hF : HasShiftedCuspGerm n r f v₀)
    (hv₀ : v₀ 0 ≠ 0)
    (hb : HasCuspCoefficientGerms b b0 β)
    (heq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      monicSerreOperator s b (fun j ↦ serreIter k j f)
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    serreIndicialPolynomialEval k s b0 ((n : ℂ) + r) = 0 := by
  rcases (hasCuspCoefficientGerms_iff b b0 β).mp hb with ⟨_, hb_zero, _⟩
  have hE0 := actual_cusp_monic_eq_zero_at_cusp hF hb heq
  have hfactor (j : ℕ) := shiftedSerreCuspGerm_apply_zero k n r v₀ j
  simp only [hb_zero, hfactor] at hE0
  have hmul : serreIndicialPolynomialEval k s b0 ((n : ℂ) + r) * v₀ 0 = 0 := by
    rw [serreIndicialPolynomialEval, add_mul, Finset.sum_mul]
    convert hE0 using 1
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp hmul).resolve_right hv₀

end TauCeti.ModularCovariantDifferentialEquations

end
end
