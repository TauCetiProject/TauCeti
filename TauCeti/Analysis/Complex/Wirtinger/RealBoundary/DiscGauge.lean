/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Normed.Module.Ball.Measure
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc
import TauCeti.Analysis.Complex.Wirtinger.CompactPerturbationExamples
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# The real-trace Sobolev gauge for the disc

This file studies complex functions on the unit disc `D = unitBallOpens ℂ` built from a pair of
real `W^{1,p}` components (`RealTracePair p`), the imaginary one in the zero-boundary submodule
`W^{1,p}_0(D)`, the Sobolev closure of compactly supported smooth functions. At finite exponents
this submodule is the kernel of the unit-circle trace
(`TauCeti.DiscRealTraceGauge.mem_w1p0Submodule_iff_frontierTraceL_eq_zero`). At exponent infinity
it is strictly smaller than the class of Sobolev functions whose continuous representatives vanish
on the circle.

Multiplication of both components by the positive real weight `exp (2 * t * z.re)` is a bounded
real-linear automorphism of `RealTracePair p` (`TauCeti.DiscRealTraceGauge.gaugeEquiv`). It
conjugates the weak equation `\bar∂u + t * u = 0` (`TauCeti.DiscRealTraceGauge.Solves t`) to the
unperturbed equation `\bar∂u = 0`. Weyl's lemma then writes every solution as the antiholomorphic
exponential `exp (-t * conj z)` times a holomorphic function, and the gauge of the constant section
one is a nonzero solution for every `t`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Appendix C.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient ComplexConjugate Topology

namespace TauCeti.DiscRealTraceGauge

local notation "D" => unitBallOpens ℂ

private def weight (t : ℝ) (z : ℂ) : ℝ := Real.exp (2 * t * z.re)

private theorem contDiff_weight (t : ℝ) : ContDiff ℝ ∞ (weight t) :=
  Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)

private theorem fderiv_weight (t : ℝ) (z : ℂ) :
    fderiv ℝ (weight t) z = (2 * t * weight t z) • Complex.reCLM := by
  have hd : HasFDerivAt (fun z : ℂ ↦ 2 * t * z.re) ((2 * t) • Complex.reCLM) z :=
    Complex.reCLM.hasFDerivAt.const_mul (2 * t)
  unfold weight
  rw [hd.exp.fderiv, smul_smul, mul_comm]

/-- The conjugate Wirtinger derivative of the weight `exp (2 * t * z.re)` is `t` times the
weight. -/
private theorem conjWirtinger_weight (t : ℝ) (z : ℂ) :
    (2⁻¹ : ℂ) * ((fderiv ℝ (weight t) z 1 : ℂ) + I * (fderiv ℝ (weight t) z I : ℂ)) =
      t * weight t z := by
  simp only [fderiv_weight, smul_apply, Complex.reCLM_apply, Complex.one_re, Complex.I_re,
    smul_eq_mul, mul_one, mul_zero, ofReal_zero, mul_zero, add_zero, ofReal_mul, ofReal_ofNat]
  ring

private theorem weight_bounds (t : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    (∀ z ∈ D, |weight t z| ≤ M) ∧ (∀ z ∈ D, ‖∇ (weight t) z‖ ≤ M) := by
  have hK := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (contDiff_weight t).continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_weight t).continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 (max A B), le_max_left _ _, ?_, ?_⟩
  · intro z hz
    rw [← Real.norm_eq_abs]
    exact (hA z (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 hz))).trans
      (le_max_left _ _ |>.trans (le_max_right _ _))
  · intro z hz
    rw [norm_gradient_eq_norm_fderiv]
    exact (hB z (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 hz))).trans
      (le_max_right _ _ |>.trans (le_max_right _ _))

/-- A common bound for the weight and its gradient on the disc. -/
private def weightBound (t : ℝ) : ℝ := (weight_bounds t).choose

private theorem weightBound_nonneg (t : ℝ) : 0 ≤ weightBound t :=
  (weight_bounds t).choose_spec.1

private theorem abs_weight_le (t : ℝ) : ∀ z ∈ D, |weight t z| ≤ weightBound t :=
  (weight_bounds t).choose_spec.2.1

private theorem norm_gradient_weight_le (t : ℝ) : ∀ z ∈ D, ‖∇ (weight t) z‖ ≤ weightBound t :=
  (weight_bounds t).choose_spec.2.2

private theorem weight_mul_neg (t : ℝ) (z : ℂ) : weight (-t) z * weight t z = 1 := by
  rw [weight, weight, ← Real.exp_add]
  convert Real.exp_zero using 1
  ring_nf

/-- Multiplying by the weights for `t` and `-t` cancels. -/
private theorem weight_neg_smul_weight_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (t : ℝ) (z : ℂ) (a : M) : weight (-t) z • weight t z • a = a := by
  rw [smul_smul, weight_mul_neg, one_smul]

/-- A pair of real Sobolev components on the disc whose imaginary component is in `W^{1,p}_0`.
For finite `p` this is the zero imaginary frontier trace condition. At infinity the
closure of the compactly supported smooth functions gives a stricter condition. -/
abbrev RealTracePair (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  W1p volume D p × w1p0Submodule volume D p

section Exponent

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The complex value of a pair of real Sobolev components. -/
def pairValue (u : RealTracePair p) (z : ℂ) : ℂ :=
  (W1p.value u.1 z : ℂ) + (W1p.value u.2.val z : ℂ) * I

theorem pairValue_apply (u : RealTracePair p) (z : ℂ) :
    pairValue u z = (W1p.value u.1 z : ℂ) + (W1p.value u.2.val z : ℂ) * I :=
  (rfl)

/-- The complex value of the zero pair vanishes almost everywhere. -/
theorem pairValue_zero : pairValue (0 : RealTracePair p) =ᵐ[volume.restrict D] 0 := by
  filter_upwards [W1p.value_zero_ae (mu := volume) (Omega := D) (p := p)] with z hz
  rw [pairValue_apply, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, hz]
  simp

/-- The complex value of a sum of pairs is almost everywhere the sum of their values. -/
theorem pairValue_add (u v : RealTracePair p) :
    pairValue (u + v) =ᵐ[volume.restrict D] pairValue u + pairValue v := by
  filter_upwards [W1p.value_add_ae u.1 v.1, W1p.value_add_ae u.2.val v.2.val] with z h₁ h₂
  rw [pairValue_apply, Prod.fst_add, Prod.snd_add, Submodule.coe_add, h₁, h₂, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, pairValue_apply, pairValue_apply]
  push_cast
  ring

/-- The complex value of a real multiple of a pair is almost everywhere the multiple of its
value. -/
theorem pairValue_smul (c : ℝ) (u : RealTracePair p) :
    pairValue (c • u) =ᵐ[volume.restrict D] c • pairValue u := by
  filter_upwards [W1p.value_smul_ae c u.1, W1p.value_smul_ae c u.2.val] with z h₁ h₂
  rw [pairValue_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, h₁, h₂, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, pairValue_apply, smul_eq_mul, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- The complex value of the negation of a pair is almost everywhere the negation of its
value. -/
theorem pairValue_neg (u : RealTracePair p) :
    pairValue (-u) =ᵐ[volume.restrict D] -pairValue u := by
  filter_upwards [pairValue_smul (-1) u] with z hz
  rw [← neg_one_smul ℝ u, hz, Pi.smul_apply, Pi.neg_apply, neg_one_smul]

private def pairDerivative (u : RealTracePair p) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (W1p.gradient u.1 z)) +
    (I • Complex.ofRealCLM).comp (innerSL ℝ (W1p.gradient u.2.val z))

private theorem hasWeakFDerivOn_pairValue (u : RealTracePair p) :
    HasWeakFDerivOn volume D (pairValue u) (pairDerivative u) := by
  have hR := (W1p.hasWeakFDerivOn u.1).clm_comp Complex.ofRealCLM
  have hI := (W1p.hasWeakFDerivOn u.2.val).clm_comp (I • Complex.ofRealCLM)
  unfold pairValue pairDerivative
  simpa only [Pi.add_def, Complex.ofRealCLM_apply, smul_apply,
    smul_eq_mul, mul_comm I] using hR.add hI

private def gaugeComponentL (t : ℝ) : W1p volume D p →L[ℝ] W1p volume D p :=
  W1p.contDiffSMulL (weight t) (contDiff_weight t) (weightBound_nonneg t) (abs_weight_le t)
    (norm_gradient_weight_le t)

private theorem gaugeComponent_mem (t : ℝ) {u : W1p volume D p}
    (hu : u ∈ w1p0Submodule volume D p) :
    gaugeComponentL t u ∈ w1p0Submodule volume D p := by
  rw [gaugeComponentL, W1p.contDiffSMulL_apply]
  exact W1p.contDiffSMul_mem_w1p0Submodule (contDiff_weight t) (weightBound_nonneg t)
    (abs_weight_le t) (norm_gradient_weight_le t) hu

private def gaugeL (t : ℝ) : RealTracePair p →L[ℝ] RealTracePair p :=
  (gaugeComponentL t).prodMap
    (((gaugeComponentL t).comp (w1p0Submodule volume D p).subtypeL).codRestrict _
      (fun u ↦ gaugeComponent_mem t u.property))

private theorem gaugeL_fst (t : ℝ) (u : RealTracePair p) :
    (gaugeL t u).1 = gaugeComponentL t u.1 :=
  (rfl)

private theorem coe_gaugeL_snd (t : ℝ) (u : RealTracePair p) :
    ((gaugeL t u).2 : W1p volume D p) = gaugeComponentL t u.2.val :=
  (rfl)

private theorem value_gaugeComponentL (t : ℝ) (u : W1p volume D p) :
    W1p.value (gaugeComponentL t u) =ᵐ[volume.restrict D] fun z ↦ weight t z * W1p.value u z := by
  rw [gaugeComponentL, W1p.contDiffSMulL_apply]
  exact W1p.value_contDiffSMul_ae (contDiff_weight t) (weightBound_nonneg t) (abs_weight_le t)
    (norm_gradient_weight_le t) u

private theorem gaugeComponentL_neg_apply (t : ℝ) (u : W1p volume D p) :
    gaugeComponentL (-t) (gaugeComponentL t u) = u := by
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [value_gaugeComponentL (-t) (gaugeComponentL t u),
    value_gaugeComponentL t u] with z houter hinner
  rw [houter, hinner]
  exact weight_neg_smul_weight_smul t z _

private theorem gaugeL_neg_apply (t : ℝ) (u : RealTracePair p) :
    gaugeL (-t) (gaugeL t u) = u :=
  Prod.ext (gaugeComponentL_neg_apply t u.1)
    (Subtype.ext (gaugeComponentL_neg_apply t u.2.val))

/-- Multiplication by the real weight `exp (2 * t * z.re)` preserves the condition
that the imaginary component belongs to `W^{1,p}_0`. The bounded inverse uses `-t`. -/
def gaugeEquiv (t : ℝ) : RealTracePair p ≃L[ℝ] RealTracePair p :=
  ContinuousLinearEquiv.ofContinuousLinearMap (gaugeL t) (gaugeL (-t))
    (ContinuousLinearMap.ext fun u ↦ by
      simpa only [neg_neg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        gaugeL_neg_apply (-t) u)
    (ContinuousLinearMap.ext fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        gaugeL_neg_apply t u)

private theorem gaugeEquiv_apply (t : ℝ) (u : RealTracePair p) :
    gaugeEquiv t u = gaugeL t u :=
  congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) u

private theorem gaugeEquiv_symm_apply (t : ℝ) (u : RealTracePair p) :
    (gaugeEquiv (p := p) t).symm u = gaugeL (-t) u := by
  refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
  have h := gaugeL_neg_apply (-t) u
  rw [neg_neg] at h
  exact ((gaugeEquiv_apply t (gaugeL (-t) u)).trans h).symm

private theorem pairValue_gaugeL (t : ℝ) (u : RealTracePair p) :
    pairValue (gaugeL t u) =ᵐ[volume.restrict D] fun z ↦ weight t z • pairValue u z := by
  filter_upwards [value_gaugeComponentL t u.1, value_gaugeComponentL t u.2.val] with z hr hi
  rw [pairValue_apply, gaugeL_fst, coe_gaugeL_snd, hr, hi, pairValue_apply, Complex.real_smul,
    ofReal_mul, ofReal_mul, mul_add, mul_assoc]

/-- The forward gauge multiplies the complex value by the positive real exponential. -/
theorem pairValue_gaugeEquiv (t : ℝ) (u : RealTracePair p) :
    pairValue (gaugeEquiv t u) =ᵐ[volume.restrict D]
      fun z ↦ Real.exp (2 * t * z.re) • pairValue u z := by
  rw [gaugeEquiv_apply]
  exact pairValue_gaugeL t u

/-- The inverse gauge uses the opposite parameter. -/
theorem pairValue_gaugeEquiv_symm (t : ℝ) (u : RealTracePair p) :
    pairValue ((gaugeEquiv (p := p) t).symm u) =ᵐ[volume.restrict D]
      fun z ↦ Real.exp (-(2 * t * z.re)) • pairValue u z := by
  rw [gaugeEquiv_symm_apply]
  simpa only [weight, mul_neg, neg_mul] using pairValue_gaugeL (-t) u

/-- The weak equation `\bar∂u + t * u = 0` on the disc. -/
def Solves (t : ℝ) (u : RealTracePair p) : Prop :=
  HasWeakConjWirtingerDerivOn volume D (pairValue u) (fun z ↦ -(t : ℂ) * pairValue u z)

theorem solves_iff (t : ℝ) (u : RealTracePair p) :
    Solves t u ↔
      HasWeakConjWirtingerDerivOn volume D (pairValue u) (fun z ↦ -(t : ℂ) * pairValue u z) :=
  Iff.rfl

theorem solves_zero_iff (u : RealTracePair p) :
    Solves 0 u ↔ HasWeakConjWirtingerDerivOn volume D (pairValue u) 0 := by
  simp only [solves_iff, ofReal_zero, neg_zero, zero_mul, Pi.zero_def]

private theorem hasWeakConjWirtingerDerivOn_weight_smul {u g : ℂ → ℂ}
    {du : ℂ → ℂ →L[ℝ] ℂ} (hu : HasWeakFDerivOn volume D u du)
    (hg : HasWeakConjWirtingerDerivOn volume D u g) (t : ℝ) :
    HasWeakConjWirtingerDerivOn volume D (fun z ↦ weight t z • u z)
      (fun z ↦ weight t z • (g z + (t : ℂ) * u z)) := by
  have h := (hu.contDiff_smul (contDiff_weight t)).hasWeakConjWirtingerDerivOn
  refine h.congr_ae_deriv ?_
  filter_upwards [hu.hasWeakConjWirtingerDerivOn.ae_eq hg] with z hz
  rw [← hz]
  have hw := conjWirtinger_weight t z
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    Complex.real_smul]
  linear_combination (u z) * hw

/-- The real gauge conjugates the perturbed weak equation to the unperturbed equation. -/
theorem solves_iff_solves_zero_gaugeEquiv (t : ℝ) (u : RealTracePair p) :
    Solves t u ↔ Solves 0 (gaugeEquiv t u) := by
  rw [gaugeEquiv_apply]
  constructor
  · intro hu
    have h := hasWeakConjWirtingerDerivOn_weight_smul (hasWeakFDerivOn_pairValue u) hu t
    refine (h.congr_ae (pairValue_gaugeL t u).symm).congr_ae_deriv ?_
    exact ae_of_all _ fun z ↦ by simp [neg_mul]
  · intro hu
    have h := hasWeakConjWirtingerDerivOn_weight_smul
      (hasWeakFDerivOn_pairValue (gaugeL t u)) hu (-t)
    have hval := pairValue_gaugeL t u
    have hback : (fun z ↦ weight (-t) z • pairValue (gaugeL t u) z) =ᵐ[volume.restrict D]
        pairValue u := by
      filter_upwards [hval] with z hz
      rw [hz, weight_neg_smul_weight_smul]
    refine (h.congr_ae hback).congr_ae_deriv ?_
    filter_upwards [hval] with z hz
    rw [hz, ofReal_neg]
    simp only [ofReal_zero, neg_zero, zero_mul, zero_add, Complex.real_smul]
    have he := congrArg (fun a : ℝ ↦ (a : ℂ)) (weight_mul_neg t z)
    rw [ofReal_mul, ofReal_one] at he
    linear_combination (-(t : ℂ) * pairValue u z) * he

private def realPlane : ℂ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
  Complex.equivRealProdL2.toAffineIsometryEquiv

private theorem realPlane_symm_apply (x : WithLp 2 (ℝ × ℝ)) :
    realPlane.symm x = Complex.equivRealProdL2.symm x :=
  realPlane.symm_apply_eq.2 (by
    rw [realPlane, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      LinearIsometryEquiv.apply_symm_apply])

private theorem unitDisc_eq_preimage :
    (unitDisc : Set (WithLp 2 (ℝ × ℝ))) = realPlane.symm ⁻¹' (D : Set ℂ) := by
  rw [unitDisc_eq_preimage_equivRealProdL2]
  ext x
  rw [mem_preimage, mem_preimage, realPlane_symm_apply]

/-- The arc-length trace of a real Sobolev component, using the Euclidean unit disc. -/
def frontierTraceL (hp : p ≠ (⊤ : ℝ≥0∞)) : W1p volume D p →L[ℝ]
    Lp ℝ p ((μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier (unitDisc : Set (WithLp 2 (ℝ × ℝ))))) :=
  (W1p.frontierTrace hp (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc).comp
    (W1p.compAffineIsometryEquivL realPlane.symm unitDisc_eq_preimage)

/-- The zero boundary Sobolev submodule coincides with the unit-circle trace kernel. -/
theorem mem_w1p0Submodule_iff_frontierTraceL_eq_zero
    (hp : p ≠ (⊤ : ℝ≥0∞)) (v : W1p volume D p) :
    v ∈ w1p0Submodule volume D p ↔ frontierTraceL hp v = 0 :=
  W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero hp
    (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
    realPlane unitDisc_eq_preimage v

private theorem ofReal_weight_neg (t : ℝ) (z : ℂ) :
    (weight (-t) z : ℂ) =
      Complex.exp (-(t : ℂ) * conj z) * Complex.exp (-(t : ℂ) * z) := by
  have h : 2 * (-t) * z.re = -2 * ((t : ℂ) * z).re := by
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  rw [weight, h, Complex.ofReal_exp_neg_two_mul_re]
  simp only [map_mul, conj_ofReal, ← neg_mul]

/-- A solution agrees almost everywhere with `exp (-t * conj z) * h z` for a function `h`
differentiable on the disc. -/
theorem Solves.exists_differentiableOn_ae_eq_cexp_mul {t : ℝ} {u : RealTracePair p}
    (hu : Solves t u) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧
      pairValue u =ᵐ[volume.restrict D] fun z ↦ Complex.exp (-(t : ℂ) * conj z) * h z := by
  have h0 := (solves_zero_iff _).1 ((solves_iff_solves_zero_gaugeEquiv t u).1 hu)
  obtain ⟨v, hv, hval⟩ := h0.exists_differentiableOn_ae_eq
  let h : ℂ → ℂ := fun z ↦ Complex.exp (-(t : ℂ) * z) * v z
  refine ⟨h, (differentiable_id.const_mul (-(t : ℂ))).cexp.differentiableOn.mul hv, ?_⟩
  filter_upwards [hval, pairValue_gaugeEquiv t u] with z hz ha
  have hrecover : pairValue u z = weight (-t) z • v z := by
    rw [← hz, ha]
    exact (weight_neg_smul_weight_smul t z _).symm
  rw [hrecover, Complex.real_smul, ofReal_weight_neg, mul_assoc]

/-- The constant real section one, with zero imaginary component. -/
def constantOne : RealTracePair p := ⟨W1p.const 1, 0⟩

theorem constantOne_fst : (constantOne (p := p)).1 = W1p.const 1 :=
  (rfl)

theorem coe_constantOne_snd : ((constantOne (p := p)).2 : W1p volume D p) = 0 :=
  (rfl)

/-- The section `constantOne` has complex value one almost everywhere. -/
theorem pairValue_constantOne :
    pairValue (constantOne (p := p)) =ᵐ[volume.restrict D] fun _ ↦ (1 : ℂ) := by
  filter_upwards [W1p.value_const_ae (mu := volume) (Omega := D) (p := p) 1,
    W1p.value_zero_ae (mu := volume) (Omega := D) (p := p)] with z hz him
  rw [pairValue_apply, constantOne_fst, coe_constantOne_snd, hz, him]
  simp

/-- The constant real section one solves the unperturbed equation. -/
theorem solves_zero_constantOne : Solves 0 (constantOne (p := p)) := by
  have hc : HasWeakConjWirtingerDerivOn volume D (fun _ ↦ (1 : ℂ)) 0 :=
    (hasWeakConjWirtingerDerivOn_zero_iff_of_contDiffOn
      (μ := volume) (Ω := D) (u := fun _ ↦ (1 : ℂ)) contDiffOn_const).2 (differentiableOn_const 1)
  exact (solves_zero_iff _).2 (hc.congr_ae (pairValue_constantOne (p := p)).symm)

/-- For every `t`, the weak equation `\bar∂u + t * u = 0` has the nonzero real Sobolev solution
`exp (-2 * t * z.re)`, the inverse gauge of the constant section one. -/
theorem exists_nonzero_solves (t : ℝ) : ∃ u : RealTracePair p, u ≠ 0 ∧ Solves t u ∧
    pairValue u =ᵐ[volume.restrict D] fun z : ℂ ↦ ((Real.exp (-2 * t * z.re) : ℝ) : ℂ) := by
  let u := (gaugeEquiv (p := p) t).symm constantOne
  have hval :
      pairValue u =ᵐ[volume.restrict D] fun z : ℂ ↦ ((Real.exp (-2 * t * z.re) : ℝ) : ℂ) := by
    filter_upwards [pairValue_gaugeEquiv_symm t (constantOne (p := p)),
      pairValue_constantOne (p := p)] with z hz ho
    simpa only [u, ho, Complex.real_smul, mul_one, ofReal_one, neg_mul] using hz
  refine ⟨u, ?_, (solves_iff_solves_zero_gaugeEquiv t u).2 ?_, hval⟩
  · intro hz
    have hv := (hz ▸ hval).symm.trans (pairValue_zero (p := p))
    obtain ⟨z, h⟩ := hv.exists
    exact (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact solves_zero_constantOne

end Exponent

end TauCeti.DiscRealTraceGauge
