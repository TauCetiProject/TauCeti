/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc
import TauCeti.Analysis.Complex.Euclidean.Plane
import TauCeti.Analysis.Complex.Wirtinger.CompactPerturbationExamples
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# The real-trace Sobolev gauge for the disc

The imaginary component belongs to the zero-boundary submodule, the Sobolev closure of compactly
supported smooth functions. At finite exponents this submodule is the kernel of the unit-circle
trace. At exponent infinity the submodule is strictly smaller than the class of Sobolev functions
whose continuous representatives vanish on the circle.

Multiplication by the real positive weight `exp (2 * t * z.re)` is an automorphism of the domain
and reduces the weak
equation `\bar∂u + t * u = 0` to the unperturbed equation. Weyl's lemma gives the antiholomorphic
exponential times a holomorphic function.

For `t = 1`, the positive real function `exp (-2 * z.re)` solves the weak equation, and the
constant section one leaves the kernel.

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
  have he := HasDerivAt.comp_hasFDerivAt_of_eq (𝕜 := ℝ) (𝕜' := ℝ)
    (f := fun z : ℂ ↦ 2 * t * z.re) z (Real.hasDerivAt_exp (2 * t * z.re)) hd rfl
  rw [show weight t = Real.exp ∘ (fun z : ℂ ↦ 2 * t * z.re) from rfl]
  simpa only [weight, smul_smul, Function.comp_apply, mul_comm (Real.exp (2 * t * z.re))]
    using he.fderiv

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

private theorem weight_mul_neg (t : ℝ) (z : ℂ) : weight (-t) z * weight t z = 1 := by
  rw [weight, weight, ← Real.exp_add]
  convert Real.exp_zero using 1
  ring_nf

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
  W1p.contDiffSMulL (weight t) (contDiff_weight t) (weight_bounds t).choose_spec.1
    (weight_bounds t).choose_spec.2.1 (weight_bounds t).choose_spec.2.2

private theorem gaugeComponent_mem (t : ℝ) {u : W1p volume D p}
    (hu : u ∈ w1p0Submodule volume D p) :
    gaugeComponentL t u ∈ w1p0Submodule volume D p := by
  rw [gaugeComponentL, W1p.contDiffSMulL_apply]
  exact W1p.contDiffSMul_mem_w1p0Submodule (contDiff_weight t) (weight_bounds t).choose_spec.1
    (weight_bounds t).choose_spec.2.1 (weight_bounds t).choose_spec.2.2 hu

private def gaugeL (t : ℝ) : RealTracePair p →L[ℝ] RealTracePair p :=
  (gaugeComponentL t).prodMap
    (((gaugeComponentL t).comp (w1p0Submodule volume D p).subtypeL).codRestrict _
      (fun u ↦ gaugeComponent_mem t u.property))

private theorem value_gaugeComponentL (t : ℝ) (u : W1p volume D p) :
    W1p.value (gaugeComponentL t u) =ᵐ[volume.restrict D] fun z ↦ weight t z * W1p.value u z := by
  rw [gaugeComponentL, W1p.contDiffSMulL_apply]
  exact W1p.value_contDiffSMul_ae (contDiff_weight t) (weight_bounds t).choose_spec.1
    (weight_bounds t).choose_spec.2.1 (weight_bounds t).choose_spec.2.2 u

private theorem gaugeComponentL_neg_apply (t : ℝ) (u : W1p volume D p) :
    gaugeComponentL (-t) (gaugeComponentL t u) = u := by
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [value_gaugeComponentL (-t) (gaugeComponentL t u),
    value_gaugeComponentL t u] with z houter hinner
  rw [houter, hinner, ← mul_assoc, weight_mul_neg, one_mul]

private theorem gaugeL_neg_apply (t : ℝ) (u : RealTracePair p) :
    gaugeL (-t) (gaugeL t u) = u :=
  Prod.ext (gaugeComponentL_neg_apply t u.1)
    (Subtype.ext (gaugeComponentL_neg_apply t u.2.val))

/-- Multiplication by the real weight `exp (2 * t * z.re)` preserves the condition
that the imaginary component belongs to `W^{1,p}_0`. The bounded inverse uses `-t`. -/
def gaugeEquiv (t : ℝ) : RealTracePair p ≃L[ℝ] RealTracePair p where
  __ := (gaugeL (p := p) t).toLinearMap
  invFun := gaugeL (p := p) (-t)
  left_inv := gaugeL_neg_apply t
  right_inv u := by
    change gaugeL t (gaugeL (-t) u) = u
    simpa only [neg_neg] using gaugeL_neg_apply (-t) u
  continuous_toFun := (gaugeL (p := p) t).continuous
  continuous_invFun := (gaugeL (p := p) (-t)).continuous

private theorem pairValue_gaugeL (t : ℝ) (u : RealTracePair p) :
    pairValue (gaugeL t u) =ᵐ[volume.restrict D] fun z ↦ weight t z • pairValue u z := by
  filter_upwards [value_gaugeComponentL t u.1, value_gaugeComponentL t u.2.val] with z hr hi
  change ((W1p.value (gaugeComponentL t u.1) z : ℝ) : ℂ) +
    ((W1p.value (gaugeComponentL t u.2.val) z : ℝ) : ℂ) * I = _
  rw [hr, hi, pairValue, Complex.real_smul, ofReal_mul, ofReal_mul, mul_add, mul_assoc]

/-- The forward gauge multiplies the complex value by the positive real exponential. -/
theorem pairValue_gaugeEquiv (t : ℝ) (u : RealTracePair p) :
    pairValue (gaugeEquiv t u) =ᵐ[volume.restrict D]
      fun z ↦ Real.exp (2 * t * z.re) • pairValue u z :=
  pairValue_gaugeL t u

/-- The inverse gauge uses the opposite parameter. -/
theorem pairValue_gaugeEquiv_symm (t : ℝ) (u : RealTracePair p) :
    pairValue ((gaugeEquiv (p := p) t).symm u) =ᵐ[volume.restrict D]
      fun z ↦ Real.exp (-(2 * t * z.re)) • pairValue u z := by
  change pairValue (gaugeL (-t) u) =ᵐ[volume.restrict D] _
  simpa only [weight, mul_neg, neg_mul] using pairValue_gaugeL (-t) u

/-- The weak equation `\bar∂u + t * u = 0` on the disc. -/
def Solves (t : ℝ) (u : RealTracePair p) : Prop :=
  HasWeakConjWirtingerDerivOn volume D (pairValue u) (fun z ↦ -(t : ℂ) * pairValue u z)

private theorem hasWeakConjWirtingerDerivOn_weight_smul {u g : ℂ → ℂ}
    {du : ℂ → ℂ →L[ℝ] ℂ} (hu : HasWeakFDerivOn volume D u du)
    (hg : HasWeakConjWirtingerDerivOn volume D u g) (t : ℝ) :
    HasWeakConjWirtingerDerivOn volume D (fun z ↦ weight t z • u z)
      (fun z ↦ weight t z • (g z + (t : ℂ) * u z)) := by
  have h := (hu.contDiff_smul (contDiff_weight t)).hasWeakConjWirtingerDerivOn
  refine h.congr_ae_deriv ?_
  filter_upwards [hu.hasWeakConjWirtingerDerivOn.ae_eq hg] with z hz
  rw [← hz]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, fderiv_weight,
    Complex.reCLM_apply, Complex.one_re, Complex.I_re, smul_eq_mul, Complex.real_smul,
    ofReal_mul, ofReal_ofNat, ofReal_zero, ofReal_one]
  ring_nf

/-- The real gauge conjugates the perturbed weak equation to the unperturbed equation. -/
theorem solves_iff_gaugeEquiv (t : ℝ) (u : RealTracePair p) :
    Solves t u ↔ Solves 0 (gaugeEquiv t u) := by
  change Solves t u ↔ Solves 0 (gaugeL t u)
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
      rw [hz, smul_smul, weight_mul_neg, one_smul]
    refine (h.congr_ae hback).congr_ae_deriv ?_
    filter_upwards [hval] with z hz
    rw [hz, ofReal_neg]
    simp only [ofReal_zero, neg_zero, zero_mul, zero_add, Complex.real_smul]
    have he := congrArg (fun a : ℝ ↦ (a : ℂ)) (weight_mul_neg t z)
    rw [ofReal_mul, ofReal_one] at he
    linear_combination (-(t : ℂ) * pairValue u z) * he

private def realPlane : ℂ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
  Complex.equivRealProdL2.toAffineIsometryEquiv

private theorem unitDisc_eq_preimage :
    (unitDisc : Set (WithLp 2 (ℝ × ℝ))) = realPlane.symm ⁻¹' (D : Set ℂ) := by
  rw [coe_unitDisc, coe_unitBallOpens]
  ext x
  change x ∈ ball 0 1 ↔ Complex.equivRealProdL2.symm x ∈ ball 0 1
  simp only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]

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

/-- A solution agrees almost everywhere with `exp (-t * conj z) * h z` for a holomorphic `h`. -/
theorem exists_holomorphic_factor {t : ℝ} {u : RealTracePair p} (hu : Solves t u) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧
      pairValue u =ᵐ[volume.restrict D] fun z ↦ Complex.exp (-(t : ℂ) * conj z) * h z := by
  have h0 : HasWeakConjWirtingerDerivOn volume D (pairValue (gaugeEquiv t u)) 0 := by
    simpa only [Solves, ofReal_zero, neg_zero, zero_mul, Pi.zero_def] using
      (solves_iff_gaugeEquiv t u).1 hu
  obtain ⟨v, hv, hval⟩ := h0.exists_differentiableOn_ae_eq
  let h : ℂ → ℂ := fun z ↦ Complex.exp (-(t : ℂ) * z) * v z
  refine ⟨h, (differentiable_id.const_mul (-(t : ℂ))).cexp.differentiableOn.mul hv, ?_⟩
  filter_upwards [hval, pairValue_gaugeEquiv t u] with z hz ha
  have hrecover : pairValue u z = weight (-t) z • v z := by
    rw [← hz, ha, smul_smul]
    exact Eq.symm (show (weight (-t) z * weight t z) • pairValue u z = pairValue u z by
      rw [weight_mul_neg, one_smul])
  rw [hrecover, Complex.real_smul, ofReal_weight_neg, mul_assoc]

private instance discFiniteMeasure : IsFiniteMeasure (volume.restrict (D : Set ℂ)) := by
  rw [coe_unitBallOpens]
  exact isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- The constant real section one, with zero imaginary component. -/
def constantOne : RealTracePair p := ⟨W1p.const 1, 0⟩

private theorem ae_value_zero :
    (W1p.value (0 : W1p volume D p) : ℂ → ℝ) =ᵐ[volume.restrict D] 0 := by
  rw [W1p.value_zero]
  exact Lp.coeFn_zero _ _ _

/-- The section `constantOne` has complex value one almost everywhere. -/
theorem pairValue_constantOne :
    pairValue (constantOne (p := p)) =ᵐ[volume.restrict D] fun _ ↦ (1 : ℂ) := by
  filter_upwards [W1p.value_const_ae (mu := volume) (Omega := D) (p := p) 1,
    ae_value_zero (p := p)] with z hz him
  change (W1p.value (W1p.const 1 : W1p volume D p) z : ℂ) +
    (W1p.value (0 : W1p volume D p) z : ℂ) * I = _
  simp only [Pi.zero_apply] at him
  rw [hz, him]
  simp

private theorem pairValue_zero :
    pairValue (0 : RealTracePair p) =ᵐ[volume.restrict D] 0 := by
  filter_upwards [ae_value_zero (p := p)] with z hz
  change (W1p.value (0 : W1p volume D p) z : ℂ) +
    (W1p.value (0 : W1p volume D p) z : ℂ) * I = _
  simp only [Pi.zero_apply] at hz ⊢
  rw [hz]
  simp

/-- The constant real section one solves the unperturbed equation. -/
theorem solves_zero_constantOne : Solves 0 (constantOne (p := p)) := by
  have hc : HasWeakConjWirtingerDerivOn volume D (fun _ ↦ (1 : ℂ)) 0 := by
    exact (hasWeakConjWirtingerDerivOn_zero_iff_of_contDiffOn
      (μ := volume) (Ω := D) (u := fun _ ↦ (1 : ℂ)) contDiffOn_const).2 (differentiableOn_const 1)
  simpa only [Solves, ofReal_zero, neg_zero, zero_mul, Pi.zero_def] using
    hc.congr_ae (pairValue_constantOne (p := p)).symm

private theorem disc_measure_ne_zero : volume.restrict (D : Set ℂ) ≠ 0 := by
  rw [coe_unitBallOpens]
  intro h
  exact (isOpen_ball.measure_pos volume (nonempty_ball.2 one_pos)).ne'
    (Measure.restrict_eq_zero.1 h)

/-- The constant real section one fails the equation `\bar∂u + u = 0`. -/
theorem not_solves_one_constantOne : ¬ Solves 1 (constantOne (p := p)) := by
  intro h
  let : NeZero (volume.restrict (D : Set ℂ)) := ⟨disc_measure_ne_zero⟩
  have he := (solves_zero_constantOne (p := p)).ae_eq h
  have hval : ∀ᵐ _ ∂volume.restrict (D : Set ℂ), (0 : ℂ) = -1 := by
    filter_upwards [he, pairValue_constantOne (p := p)] with z hz hval
    simp [hval] at hz
  obtain ⟨_, hz⟩ := hval.exists
  norm_num at hz

/-- The perturbed equation has the nonzero real Sobolev solution `exp (-2 * z.re)`. -/
theorem exists_nonzero_solves_one : ∃ u : RealTracePair p, u ≠ 0 ∧ Solves 1 u ∧
    pairValue u =ᵐ[volume.restrict D] fun z : ℂ ↦ ((Real.exp (-2 * z.re) : ℝ) : ℂ) := by
  let u := (gaugeEquiv (p := p) 1).symm constantOne
  have hval : pairValue u =ᵐ[volume.restrict D] fun z : ℂ ↦ ((Real.exp (-2 * z.re) : ℝ) : ℂ) := by
    filter_upwards [pairValue_gaugeEquiv_symm 1 (constantOne (p := p)),
      pairValue_constantOne (p := p)] with z hz ho
    simpa only [u, ho, Complex.real_smul, mul_one, ofReal_one, neg_mul] using hz
  refine ⟨u, ?_, (solves_iff_gaugeEquiv 1 u).2 ?_, hval⟩
  · intro hz
    let : NeZero (volume.restrict (D : Set ℂ)) := ⟨disc_measure_ne_zero⟩
    have hv := (hz ▸ hval).symm.trans (pairValue_zero (p := p))
    obtain ⟨z, h⟩ := hv.exists
    exact (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h
  · change Solves 0 (gaugeEquiv 1 ((gaugeEquiv (p := p) 1).symm constantOne))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact solves_zero_constantOne

/-- At finite exponents the nonzero exponential solution has zero imaginary frontier trace. -/
theorem exists_nonzero_solves_one_frontier (hp : p ≠ (⊤ : ℝ≥0∞)) :
    ∃ u : RealTracePair p, u ≠ 0 ∧ Solves 1 u ∧
      (pairValue u =ᵐ[volume.restrict D] fun z : ℂ ↦ ((Real.exp (-2 * z.re) : ℝ) : ℂ)) ∧
      frontierTraceL hp u.2.val = 0 := by
  obtain ⟨u, hu, hs, hv⟩ := exists_nonzero_solves_one (p := p)
  exact ⟨u, hu, hs, hv, (mem_w1p0Submodule_iff_frontierTraceL_eq_zero hp u.2.val).1 u.2.property⟩

end Exponent

end TauCeti.DiscRealTraceGauge
