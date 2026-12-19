/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
import TauCeti.Analysis.Complex.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.CuspFunction

/-!
# The indicial test for monic modular differential equations

Starting with one convergent cusp germ and eventual holomorphy along canonical slit-plane lifts,
the changing-weight Serre recurrence constructs
all later germs. Their leading coefficients give the indicial polynomial required by
ModularCovariantDifferentialEquations §3.5. Representations use the canonical cusp function.
-/

public section
noncomputable section

open UpperHalfPlane ModularForm Derivative
open scoped BigOperators Manifold Topology

namespace TauCeti.DiscriminantGaugeConjugacy

open TauCeti.EisensteinSeries

/-- A supplied sequence is the changing-weight Serre jet starting at integral weight `k`. -/
def IsSerreJet (k : ℤ) (J : ℕ → ℍ → ℂ) : Prop :=
  ∀ n, J (n + 1) = serreDerivative (((k + 2 * (n : ℤ) : ℤ) : ℂ)) (J n)

theorem isSerreJet_iff (k : ℤ) (J : ℕ → ℍ → ℂ) :
    IsSerreJet k J ↔ ∀ n, J (n + 1) =
      serreDerivative (((k + 2 * (n : ℤ) : ℤ) : ℂ)) (J n) := by rfl

/-- Holomorphy of the initial entry propagates through every changing-weight Serre step. -/
theorem IsSerreJet.mdifferentiable {k : ℤ} {J : ℕ → ℍ → ℂ}
    (hJ0 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0)) (hJ : IsSerreJet k J) :
    ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (J n) := by
  intro n
  induction n with
  | zero => exact hJ0
  | succ n ih =>
      rw [hJ]
      exact _root_.Derivative.serreDerivative_mdifferentiable _ ih

/-- Holomorphy on a neighborhood propagates to the actual normalized derivative there. -/
private theorem normalizedDeriv_eventually_differentiable (F : ℍ → ℂ) {z : ℂ} (hz : 0 < z.im)
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F ∘ ofComplex) w) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (normalizedDerivOfComplex F ∘ ofComplex) w := by
  have hA : AnalyticAt ℂ (F ∘ ofComplex) z :=
    (show DifferentiableOn ℂ (F ∘ ofComplex)
      {w | DifferentiableAt ℂ (F ∘ ofComplex) w} from
      fun w hw => hw.differentiableWithinAt).analyticAt hF
  filter_upwards [hA.eventually_analyticAt, isOpen_upperHalfPlaneSet.mem_nhds hz]
    with w hw hwim
  have hD := hw.deriv.differentiableAt.const_mul ((2 * Real.pi * Complex.I)⁻¹)
  apply hD.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hwim] with u hu
  simp [normalizedDerivOfComplex, Function.comp_apply, ofComplex_apply_of_im_pos hu]

/-- A Serre step preserves holomorphy on the same neighborhood, with no global hypothesis. -/
private theorem serreDerivative_eventually_differentiable (k : ℂ) (F : ℍ → ℂ)
    {z : ℂ} (hz : 0 < z.im)
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F ∘ ofComplex) w) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (serreDerivative k F ∘ ofComplex) w := by
  have hD := normalizedDeriv_eventually_differentiable F hz hF
  filter_upwards [hD, hF, isOpen_upperHalfPlaneSet.mem_nhds hz] with w hwD hwF hwim
  have hE := UpperHalfPlane.mdifferentiableAt_iff.mp
    (_root_.E2_mdifferentiable (ofComplex w))
  rw [ofComplex_apply_of_im_pos hwim] at hE
  have h := hwD.sub ((hE.const_mul (k * 12⁻¹)).mul hwF)
  convert h using 1
  ext u
  simp only [Function.comp_apply, serreDerivative_apply, Pi.sub_apply, Pi.mul_apply]

/-- The logarithmic coordinate maps an actual slit-plane neighborhood onto a lift neighborhood. -/
private theorem invQParam_map_nhds {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    Filter.map (Function.Periodic.invQParam 1) (𝓝 q) =
      𝓝 (Function.Periodic.invQParam 1 q) := by
  have hfun : Function.Periodic.invQParam 1 =
      fun w => ((1 : ℂ) / (2 * Real.pi * Complex.I)) * Complex.log w := by
    funext w
    simp [Function.Periodic.invQParam, div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [hfun]
  apply ((Complex.hasStrictDerivAt_log hq).const_mul
    ((1 : ℂ) / (2 * Real.pi * Complex.I))).map_nhds_eq
  exact mul_ne_zero (div_ne_zero one_ne_zero Complex.two_pi_I_ne_zero)
    (inv_ne_zero (Complex.slitPlane_ne_zero hq))

/-- The supplied Serre recurrence propagates holomorphy on the same complex neighborhood. -/
theorem IsSerreJet.eventually_differentiable_comp_ofComplex {k : ℤ} {J : ℕ → ℍ → ℂ}
    (hJ : IsSerreJet k J) {z : ℂ} (hz : 0 < z.im)
    (h0 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (J 0 ∘ ofComplex) w) :
    ∀ j, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (J j ∘ ofComplex) w := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
      rw [(isSerreJet_iff k J).mp hJ j]
      exact serreDerivative_eventually_differentiable _ _ hz ih

/-- Eventual initial holomorphy on canonical lifts suffices for every supplied Serre entry. -/
theorem IsSerreJet.eventually_mdifferentiableAt_lift {k : ℤ} {J : ℕ → ℍ → ℂ}
    (hJ : IsSerreJet k J)
    (h0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (J 0) (ofComplex (Function.Periodic.invQParam 1 q)))
    (j : ℕ) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (J j) (ofComplex (Function.Periodic.invQParam 1 q)) := by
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
      DifferentiableAt ℂ (J 0 ∘ ofComplex) (Function.Periodic.invQParam 1 z) := by
    filter_upwards [hqnear, Complex.isOpen_slitPlane.mem_nhds hqslit,
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq1))] with z hz hzslit hzball
    have hz0 := Complex.slitPlane_ne_zero hzslit
    have hzim := Function.Periodic.im_invQParam_pos_of_norm_lt_one
      zero_lt_one (mem_ball_zero_iff.mp hzball) hz0
    have h := UpperHalfPlane.mdifferentiableAt_iff.mp (hz hzslit)
    rwa [ofComplex_apply_of_im_pos hzim] at h
  have hlift : ∀ᶠ z in 𝓝 (Function.Periodic.invQParam 1 q),
      DifferentiableAt ℂ (J 0 ∘ ofComplex) z := by
    rw [← invQParam_map_nhds hqslit]
    exact hcomp
  have hj := (IsSerreJet.eventually_differentiable_comp_ofComplex hJ him hlift j).self_of_nhds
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

/-- The canonical cusp function has the prescribed scalar-prefactor representation. -/
def IsCuspRep (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) (q : ℂ) : Prop :=
  _root_.UpperHalfPlane.cuspFunction 1 F q = cuspPrefactor n r q * v q

/-- Characterize a cusp representation without unfolding its implementation. -/
theorem isCuspRep_iff (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) (q : ℂ) :
    IsCuspRep n r F v q ↔
      _root_.UpperHalfPlane.cuspFunction 1 F q = cuspPrefactor n r q * v q :=
  Iff.rfl

/-- An actual function with a shifted convergent width-one cusp germ. -/
def HasShiftedCuspGerm (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ v 0 ∧ ∀ᶠ q in 𝓝[≠] (0 : ℂ), IsCuspRep n r F v q

/-- Characterize an analytic shifted germ by its local cusp representation. -/
theorem hasShiftedCuspGerm_iff (n : ℤ) (r : ℂ) (F : ℍ → ℂ) (v : ℂ → ℂ) :
    HasShiftedCuspGerm n r F v ↔
      AnalyticAt ℂ v 0 ∧ ∀ᶠ q in 𝓝[≠] (0 : ℂ), IsCuspRep n r F v q :=
  Iff.rfl

private theorem hasDerivAt_cuspPrefactor (n : ℤ) (r : ℂ) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) :
    HasDerivAt (cuspPrefactor n r)
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hinv : HasDerivAt (Function.Periodic.invQParam 1)
      ((2 * Real.pi * Complex.I)⁻¹ * q⁻¹) q := by
    simpa only [Complex.ofReal_one, one_div] using
      TauCeti.UpperHalfPlane.hasDerivAt_invQParam 1 hq
  have hcomp := (Complex.hasDerivAt_exp _).comp q
    (hinv.const_mul (2 * Real.pi * Complex.I * r))
  have hexp : HasDerivAt
      (fun z ↦ Complex.exp (2 * Real.pi * Complex.I * r * Function.Periodic.invQParam 1 z))
      (r * Complex.exp (2 * Real.pi * Complex.I * r *
        Function.Periodic.invQParam 1 q) * q⁻¹) q := by
    convert hcomp using 1
    · rfl
    · field_simp [Complex.two_pi_I_ne_zero]
  have hpow := hasDerivAt_zpow n q (Or.inl hq0)
  convert hexp.mul hpow using 1
  · rfl
  · unfold cuspPrefactor
    rw [zpow_sub_one₀ hq0]
    ring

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
    have hfun : Function.Periodic.invQParam 1 =
        fun z => ((2 * Real.pi * Complex.I)⁻¹) * Complex.log z := by
      funext z
      simp [Function.Periodic.invQParam, div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [hfun]
    exact (Complex.hasStrictDerivAt_log hq).const_mul _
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
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)]
      with q hq
    exact mem_ball_zero_iff.mp hq
  filter_upwards [hnear, hv, hball] with q hq hvq hq1
  intro hslit
  exact mdifferentiableAt_lift_of_local_representation hslit hq1
    hvq.differentiableAt hq

/-- The analytic cusp germs forced by an initial germ and the changing-weight Serre recurrence. -/
def shiftedSerreCuspGerm (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => v₀
  | j + 1 => fun q => q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 *
        _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) *
        shiftedSerreCuspGerm k n r v₀ j q

@[simp] theorem shiftedSerreCuspGerm_zero (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) :
    shiftedSerreCuspGerm k n r v₀ 0 = v₀ := by rfl

@[simp] theorem shiftedSerreCuspGerm_succ (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ)
    (j : ℕ) (q : ℂ) :
    shiftedSerreCuspGerm k n r v₀ (j + 1) q =
      q * deriv (shiftedSerreCuspGerm k n r v₀ j) q +
        (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 *
        _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) *
          shiftedSerreCuspGerm k n r v₀ j q := by rfl

/-- Analyticity of the initial germ propagates to every germ forced by the Serre recurrence. -/
theorem analyticAt_shiftedSerreCuspGerm_zero {k n : ℤ} {r : ℂ} {v₀ : ℂ → ℂ}
    (hv₀ : AnalyticAt ℂ v₀ 0) :
    ∀ j, AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) 0 := by
  intro j
  induction j with
  | zero => simpa using hv₀
  | succ j ih =>
      rw [funext (shiftedSerreCuspGerm_succ k n r v₀ j)]
      exact (analyticAt_id.mul ih.deriv).add
        ((analyticAt_const.sub
          (analyticAt_const.mul (_root_.UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
            _root_.EisensteinSeries.E2_periodic _root_.E2_mdifferentiable
            _root_.EisensteinSeries.isBoundedAtImInfty_E2))).mul ih)

theorem shiftedSerreCuspGerm_succ_apply_zero
    (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) (j : ℕ) :
    shiftedSerreCuspGerm k n r v₀ (j + 1) 0 =
      (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12) *
        shiftedSerreCuspGerm k n r v₀ j 0 := by
  simp only [shiftedSerreCuspGerm_succ, zero_mul, zero_add, cuspFunction_E2_zero, mul_one]

/-- Initial analytic cusp data for an actual Serre jet. Holomorphy along canonical slit-plane
lifts follows from the shifted germ; all later germs are constructed rather than supplied. -/
def HasShiftedInitialSerreCuspGerm (k n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ)
    (v₀ : ℂ → ℂ) : Prop :=
  IsSerreJet k J ∧ HasShiftedCuspGerm n r (J 0) v₀

theorem hasShiftedInitialSerreCuspGerm_iff
    (k n : ℤ) (r : ℂ) (J : ℕ → ℍ → ℂ) (v₀ : ℂ → ℂ) :
    HasShiftedInitialSerreCuspGerm k n r J v₀ ↔
      IsSerreJet k J ∧ HasShiftedCuspGerm n r (J 0) v₀ := by rfl

/-- The initial Serre datum directly supplies the existing shifted cusp-germ interface. -/
theorem HasShiftedInitialSerreCuspGerm.initial_germ
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasShiftedInitialSerreCuspGerm k n r J v₀) :
    HasShiftedCuspGerm n r (J 0) v₀ := hJ.2

/-- Every cusp germ forced by the actual initial datum is analytic at the cusp. -/
theorem HasShiftedInitialSerreCuspGerm.germs_analyticAt_zero
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasShiftedInitialSerreCuspGerm k n r J v₀) (j : ℕ) :
    AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) 0 :=
  analyticAt_shiftedSerreCuspGerm_zero hJ.2.1 j

/-- One actual Serre step has the canonical cusp germ forced by the recurrence. -/
private theorem shifted_serre_next_on_slit
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v : ℂ → ℂ}
    (hserre : IsSerreJet k J)
    (j : ℕ) {q : ℂ} (hq : q ∈ Complex.slitPlane) (hq₁ : ‖q‖ < 1)
    (hJj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (J j)
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hnear : ∀ᶠ z in 𝓝 q, IsCuspRep n r (J j) v z)
    (hvq : DifferentiableAt ℂ v q) :
    _root_.UpperHalfPlane.cuspFunction 1 (J (j + 1)) q =
      cuspPrefactor n r q *
        (q * deriv v q +
          (((n : ℂ) + r) - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12 *
        _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q) * v q) := by
  have hq₀ : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have hraw := TauCeti.UpperHalfPlane.mul_deriv_cuspFunction_eq_width_mul_normalizedDerivOfComplex
    1 zero_lt_one hJj hq hq₁
  simp only [Complex.ofReal_one, one_mul] at hraw
  rw [Filter.EventuallyEq.deriv_eq hnear] at hraw
  have hpderiv : deriv (fun z ↦ cuspPrefactor n r z * v z) q =
      (((n : ℂ) + r) * cuspPrefactor n r q * q⁻¹) * v q +
        cuspPrefactor n r q * deriv v q :=
    ((hasDerivAt_cuspPrefactor n r hq).mul hvq.hasDerivAt).deriv
  rw [hpderiv] at hraw
  have hstep := congrFun (hserre j)
    (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q))
  rw [_root_.Derivative.serreDerivative_apply,
    ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀ (J j),
    ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀ _root_.EisensteinSeries.E2,
    Filter.Eventually.self_of_nhds hnear] at hstep
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq₀, hstep]
  rw [← hraw]
  field_simp [hq₀]
  ring

/-- The single initial germ forces every later canonical cusp representation on the slit disc. -/
theorem HasShiftedInitialSerreCuspGerm.eventually_eq_shiftedSerreCuspGerm_on_slit
    {k n : ℤ} {r : ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasShiftedInitialSerreCuspGerm k n r J v₀) (j : ℕ) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      IsCuspRep n r (J j) (shiftedSerreCuspGerm k n r v₀ j) q := by
  induction j with
  | zero =>
      filter_upwards [hJ.2.2] with q hq
      intro _
      simpa using hq
  | succ j ih =>
      have hmd := hJ.1.eventually_mdifferentiableAt_lift
        hJ.2.eventually_mdifferentiableAt_lift j
      have hnear := eventually_nhdsNE_eventually_nhds_iff.mpr ih
      have han : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
          AnalyticAt ℂ (shiftedSerreCuspGerm k n r v₀ j) q :=
        (hJ.germs_analyticAt_zero j).eventually_analyticAt.filter_mono nhdsWithin_le_nhds
      have hball : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 := by
        filter_upwards [nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq
        exact mem_ball_zero_iff.mp hq
      filter_upwards [hnear, han, hball, hmd] with q hqnear hqan hq₁ hqmd
      intro hqslit
      have hrep : ∀ᶠ z in 𝓝 q,
          IsCuspRep n r (J j) (shiftedSerreCuspGerm k n r v₀ j) z := by
        filter_upwards [hqnear, Complex.isOpen_slitPlane.mem_nhds hqslit]
          with z hz hzslit
        exact hz hzslit
      simpa only [IsCuspRep, shiftedSerreCuspGerm_succ] using
        shifted_serre_next_on_slit hJ.1 j hqslit hq₁ (hqmd hqslit)
          hrep hqan.differentiableAt

/-- The polynomial contributed by the first `j` changing-weight Serre steps. -/
def serreIndicialFactor (k : ℤ) (j : ℕ) (X : ℂ) : ℂ :=
  ∏ t ∈ Finset.range j, (X - ((k + 2 * (t : ℤ) : ℤ) : ℂ) / 12)

/-- The indicial polynomial of a monic Serre equation from its cusp coefficient values. -/
def serreIndicialPolynomial (k : ℤ) (s : ℕ)
    (b0 : Fin s → ℂ) (X : ℂ) : ℂ :=
  serreIndicialFactor k s X + ∑ j : Fin s, b0 j * serreIndicialFactor k j.val X

@[simp] theorem serreIndicialFactor_zero (k : ℤ) (X : ℂ) :
    serreIndicialFactor k 0 X = 1 := by simp [serreIndicialFactor]

theorem serreIndicialPolynomial_def (k : ℤ) (s : ℕ) (b0 : Fin s → ℂ) (X : ℂ) :
    serreIndicialPolynomial k s b0 X =
      serreIndicialFactor k s X + ∑ j : Fin s, b0 j * serreIndicialFactor k j.val X := by rfl

@[simp] theorem serreIndicialFactor_succ (k : ℤ) (j : ℕ) (X : ℂ) :
    serreIndicialFactor k (j + 1) X =
      serreIndicialFactor k j X * (X - ((k + 2 * (j : ℤ) : ℤ) : ℂ) / 12) := by
  simp [serreIndicialFactor, Finset.prod_range_succ]

/-- The recursively constructed cusp germs have the expected indicial leading coefficients. -/
theorem shiftedSerreCuspGerm_apply_zero (k n : ℤ) (r : ℂ) (v₀ : ℂ → ℂ) (j : ℕ) :
    shiftedSerreCuspGerm k n r v₀ j 0 =
      serreIndicialFactor k j ((n : ℂ) + r) * v₀ 0 := by
  induction j with
  | zero => simp [serreIndicialFactor]
  | succ j ih =>
      rw [shiftedSerreCuspGerm_succ_apply_zero, ih, serreIndicialFactor_succ]
      ring

/-- Canonical cusp-function representatives of the holomorphic lower coefficients. -/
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
  refine ⟨hβ, hβ0, fun j => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
  exact hrep j q (mem_ball_zero_iff.mp hq) hq₀

/-- The actual monic equation becomes the punctured canonical cusp equation. -/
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
  change _root_.UpperHalfPlane.cuspFunction 1 (J s) q = _ at hs
  have hjs (j : Fin s) := (isCuspRep_iff n r (J j.val) (v j.val) q).1 (hj j)
  simp_rw [hs, hjs, hb] at heqτ
  have hpref : cuspPrefactor n r q ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero n hq0)
  apply (mul_eq_zero.mp ?_).resolve_left hpref
  convert heqτ using 1
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem actual_cusp_monic_eventually_zero_on_pos
    {k n : ℤ} {r : ℂ} {s : ℕ} {b : Fin s → ℍ → ℂ} {b₀ : Fin s → ℂ}
    {β : Fin s → ℂ → ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasShiftedInitialSerreCuspGerm k n r J v₀)
    (hb : HasCuspCoefficientGerms b b₀ β)
    (heq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      monicSerreOperator s b J
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    (fun x : ℝ => shiftedSerreCuspGerm k n r v₀ s x +
      ∑ j : Fin s, β j x * shiftedSerreCuspGerm k n r v₀ j.val x) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] 0 := by
  have hqNE := Complex.tendsto_ofReal_nhdsGT_zero_nhdsNE
  have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  have hs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0),
      (x : ℂ) ∈ Complex.slitPlane →
        IsCuspRep n r (J s) (shiftedSerreCuspGerm k n r v₀ s) (x : ℂ) :=
    hqNE.eventually (hJ.eventually_eq_shiftedSerreCuspGerm_on_slit s)
  have hjs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ j : Fin s,
      (x : ℂ) ∈ Complex.slitPlane →
        IsCuspRep n r (J j.val) (shiftedSerreCuspGerm k n r v₀ j.val) (x : ℂ) :=
    Filter.eventually_all.mpr (fun j => hqNE.eventually
      (hJ.eventually_eq_shiftedSerreCuspGerm_on_slit j.val))
  have hbs : ∀ᶠ (x : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ j : Fin s,
      _root_.UpperHalfPlane.cuspFunction 1 (b j) x = β j x :=
    Filter.eventually_all.mpr (fun j => hqNE.eventually (hb.2.2 j))
  have heqs := hqNE.eventually heq
  filter_upwards [hpos, hs, hjs, hbs, heqs] with x hx hs hjs hbs heqs
  have hx₀ : (x : ℂ) ≠ 0 := by simpa using (ne_of_gt hx : x ≠ 0)
  have hslit := Complex.ofReal_mem_slitPlane.2 hx
  exact actual_cusp_monic_eq_zero (heqs hslit) hx₀ (hs hslit)
    (fun j => hjs j hslit) hbs

private theorem actual_cusp_monic_eq_zero_at_cusp
    {k n : ℤ} {r : ℂ} {s : ℕ} {b : Fin s → ℍ → ℂ} {b₀ : Fin s → ℂ}
    {β : Fin s → ℂ → ℂ} {J : ℕ → ℍ → ℂ} {v₀ : ℂ → ℂ}
    (hJ : HasShiftedInitialSerreCuspGerm k n r J v₀)
    (hb : HasCuspCoefficientGerms b b₀ β)
    (heq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      monicSerreOperator s b J
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    shiftedSerreCuspGerm k n r v₀ s 0 +
      ∑ j : Fin s, β j 0 * shiftedSerreCuspGerm k n r v₀ j.val 0 = 0 := by
  let E : ℂ → ℂ := fun q => shiftedSerreCuspGerm k n r v₀ s q +
    ∑ j : Fin s, β j q * shiftedSerreCuspGerm k n r v₀ j.val q
  have hEcont : ContinuousAt E 0 := by
    have hvcont (j : ℕ) : ContinuousAt (shiftedSerreCuspGerm k n r v₀ j) 0 :=
      (hJ.germs_analyticAt_zero j).continuousAt
    have hbcont (j : Fin s) : ContinuousAt (β j) 0 := (hb.1 j).continuousAt
    dsimp only [E]
    fun_prop
  have hq := Complex.tendsto_ofReal_nhdsGT_zero
  have hEpos : (fun x : ℝ => E x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] 0 := by
    simpa only [E] using actual_cusp_monic_eventually_zero_on_pos hJ hb heq
  have hleft := hEcont.tendsto.comp hq
  have hright : Filter.Tendsto (fun _ : ℝ => (0 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
  exact tendsto_nhds_unique (hleft.congr' hEpos) hright

/-- An actual Serre solution with one shifted convergent initial germ satisfies its indicial test;
the later germs are generated by the Serre recurrence. The monic equation is required only
eventually on canonical slit-plane cusp lifts. -/
theorem serreIndicialPolynomial_eq_zero_of_monicSerreOperator_eq_zero (k n : ℤ) (r : ℂ) (s : ℕ)
    (b : Fin s → ℍ → ℂ) (b0 : Fin s → ℂ) (β : Fin s → ℂ → ℂ)
    (J : ℕ → ℍ → ℂ) (v₀ : ℂ → ℂ)
    (hJ : HasShiftedInitialSerreCuspGerm k n r J v₀)
    (hv₀ : v₀ 0 ≠ 0)
    (hb : HasCuspCoefficientGerms b b0 β)
    (heq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      monicSerreOperator s b J
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = 0) :
    serreIndicialPolynomial k s b0 ((n : ℂ) + r) = 0 := by
  have hE0 := actual_cusp_monic_eq_zero_at_cusp hJ hb heq
  have hfactor (j : ℕ) := shiftedSerreCuspGerm_apply_zero k n r v₀ j
  simp only [hb.2.1, hfactor] at hE0
  have hmul : serreIndicialPolynomial k s b0 ((n : ℂ) + r) * v₀ 0 = 0 := by
    rw [serreIndicialPolynomial, add_mul, Finset.sum_mul]
    convert hE0 using 1
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp hmul).resolve_right hv₀

end TauCeti.DiscriminantGaugeConjugacy

end
end
