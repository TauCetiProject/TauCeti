/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Hilbert transforms of one-sided functions

This file computes the pointwise Hilbert transform `H f (x) = π⁻¹ p.v. ∫ f(y) / (x - y) dy` of two
functions supported on the half-line `[0, ∞)`, as statements `TauCeti.HasHilbertTransformAt`:

| `f (t)` | `H f (x)` | |
| --- | --- | --- |
| `1_{t ≥ 0} e^{-a t}` | `π⁻¹ e^{-a x} Ei (a x)` | `a > 0`, `x ≠ 0` |
| `1_{t ≥ 0} e^{-a t}` | `-π⁻¹ e^{a |x|} E₁ (a |x|)` | `a > 0`, `x < 0` |
| `1_{t ≥ 0} / (1 + t)` | `log |x| / (π (1 + x))` | `x ≠ 0`, `x ≠ -1` |

Here `Ei = TauCeti.Real.expIntegralEi` and `E₁ = TauCeti.expIntegralE 1`.

For the one-sided exponential, the substitution `s = a (x - y)` turns every truncated integral into
`π⁻¹ e^{-a x}` times the integral of `eˢ / s` over `{s ≤ a x, |s| > a ε}`
(`TauCeti.hilbertTruncated_indicator_exp_neg`). As `ε → 0⁺` these integrals tend to the principal
value `⨍_{-∞}^{a x} eˢ / s ds`, which is `Ei (a x)` (DLMF 6.2.5). For `x < 0` the integral is
absolutely convergent, and `Ei (-u) = -E₁ (u)` (DLMF 6.2.6) gives the second form.

For the one-sided reciprocal, the partial fraction identity

`1 / ((x - y) (1 + y)) = (1 + x)⁻¹ (1 / (x - y) + 1 / (1 + y))`

gives the antiderivative `(1 + x)⁻¹ (log |1 + y| - log |x - y|)` of the integrand on `y ≥ 0`,
which tends to `0` at infinity. For `x < 0` the truncations are eventually the absolutely
convergent integral over `[0, ∞)`; for `x > 0` they are `π⁻¹ (1 + x)⁻¹` times
`log x + log (1 + x - ε) - log (1 + x + ε)`. At `x = -1` the integral is
`-π⁻¹ ∫_0^∞ (1 + t)⁻² dt = -π⁻¹`, while the formula reads `0` by the convention for division by
zero; at `x = 0` the principal value does not exist.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (5.99)–(5.100),
  p. 269, and (5.111), p. 271.
* NIST *Digital Library of Mathematical Functions*, §6.2(i), <https://dlmf.nist.gov/6.2>.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace TauCeti

variable {a x : ℝ}

/-! ### The one-sided exponential -/

/-- **The truncated Hilbert transform of the one-sided exponential.** For `a > 0` and every `ε`,
the substitution `s = a (x - y)` writes the truncation of `1_{t ≥ 0} e^{-a t}` at `x` as
`π⁻¹ e^{-a x}` times the integral of `eˢ / s` over `{s | a ε < |s|, s ≤ a x}`. -/
theorem hilbertTruncated_indicator_exp_neg (ha : 0 < a) (ε x : ℝ) :
    hilbertTruncated ((Ici 0).indicator fun t ↦ Real.exp (-a * t)) ε x =
      Real.pi⁻¹ * Real.exp (-a * x) *
        ∫ s in {s : ℝ | a * ε < |s|} ∩ Iic (a * x), Real.exp s / s := by
  -- the centred integrand, written as a function of `a t` for the substitution below
  have hfun : (fun t : ℝ ↦ (Real.pi * t)⁻¹ • (Ici 0).indicator (fun t ↦ Real.exp (-a * t)) (x - t))
      = (Iic x).indicator fun t ↦
        Real.pi⁻¹ * Real.exp (-a * x) * (a * (Real.exp (a * t) / (a * t))) := by
    ext t
    by_cases ht : t ≤ x
    · rw [indicator_of_mem (show x - t ∈ Ici 0 from sub_nonneg.2 ht),
        indicator_of_mem (show t ∈ Iic x from ht), smul_eq_mul, mul_div_assoc',
        mul_div_mul_left _ _ ha.ne', mul_inv, show -a * (x - t) = -a * x + a * t by ring,
        Real.exp_add]
      ring
    · rw [indicator_of_notMem (show x - t ∉ Ici 0 from fun h ↦ ht (sub_nonneg.1 h)),
        indicator_of_notMem (show t ∉ Iic x from ht), smul_zero]
  -- the image of the region of integration under `t ↦ a t`
  have hset : a • ({t : ℝ | ε < |t|} ∩ Iic x) = {s : ℝ | a * ε < |s|} ∩ Iic (a * x) := by
    ext s
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne', smul_eq_mul]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic, abs_mul, abs_inv, abs_of_pos ha]
    rw [← mul_lt_mul_iff_of_pos_left ha, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
      ← mul_le_mul_iff_of_pos_left ha, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [hilbertTruncated_eq_integral_hilbertKernel, hfun, setIntegral_indicator measurableSet_Iic,
    integral_const_mul, integral_const_mul]
  have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun s : ℝ ↦ Real.exp s / s)
    ({t : ℝ | ε < |t|} ∩ Iic x) ha
  simp only [smul_eq_mul, Module.finrank_self, pow_one, hset] at hscale
  rw [hscale, mul_inv_cancel_left₀ ha.ne']

/-- **The Hilbert transform of the one-sided exponential**: for `a > 0` and `x ≠ 0`,
`H [1_{t ≥ 0} e^{-a t}] (x) = π⁻¹ e^{-a x} Ei (a x)`. For `x > 0` the principal value is needed;
for `x < 0` the defining integral converges absolutely
(`TauCeti.hasHilbertTransformAt_indicator_exp_neg_of_neg` gives the form with `E₁`). -/
theorem hasHilbertTransformAt_indicator_exp_neg (ha : 0 < a) (hx : x ≠ 0) :
    HasHilbertTransformAt ((Ici 0).indicator fun t ↦ Real.exp (-a * t))
      (Real.pi⁻¹ * Real.exp (-a * x) * Real.expIntegralEi (a * x)) x := by
  have hδ : Tendsto (fun ε ↦ a * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos ha hε)
  rw [hasHilbertTransformAt_iff_tendsto]
  simp only [hilbertTruncated_indicator_exp_neg ha]
  refine (((Real.tendsto_expIntegralEi (mul_ne_zero ha.ne' hx)).comp hδ).const_mul _).congr
    fun ε ↦ ?_
  -- the truncated region and the region of DLMF 6.2.5 differ by the two points `± a ε`
  have hS : {s : ℝ | a * ε < |s|} ∩ Iic (a * x) = Iic (a * x) \ Icc (-(a * ε)) (a * ε) := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic, Set.mem_sdiff, mem_Icc]
    rw [← abs_le, not_le, and_comm]
  rw [Function.comp_apply, hS, setIntegral_congr_set (EventuallyEqSet.rfl.diff Ioo_ae_eq_Icc)]

/-- **The Hilbert transform of the one-sided exponential to the left of the jump**: for `a > 0`
and `x < 0`, `H [1_{t ≥ 0} e^{-a t}] (x) = -π⁻¹ e^{a |x|} E₁ (a |x|)`. -/
theorem hasHilbertTransformAt_indicator_exp_neg_of_neg (ha : 0 < a) (hx : x < 0) :
    HasHilbertTransformAt ((Ici 0).indicator fun t ↦ Real.exp (-a * t))
      (-Real.pi⁻¹ * Real.exp (a * |x|) * (expIntegralE 1 (a * |x| : ℝ)).re) x := by
  have hE := congrArg Complex.re
    (Real.ofReal_expIntegralEi_neg_eq_neg_expIntegralE_one (mul_pos ha (abs_pos.2 hx.ne)))
  rw [Complex.ofReal_re, Complex.neg_re, abs_of_neg hx, mul_neg, neg_neg] at hE
  convert hasHilbertTransformAt_indicator_exp_neg ha hx.ne using 1
  rw [hE, abs_of_neg hx, mul_neg, neg_mul a x]
  ring

/-! ### The one-sided reciprocal -/

/-- The antiderivative `(1 + x)⁻¹ (log |1 + y| - log |x - y|)` of `(x - y)⁻¹ (1 + y)⁻¹`, away from
`y = -1` and `y = x`. -/
private theorem hasDerivAt_log_one_add_sub_log_sub (hx : x ≠ -1) {y : ℝ} (hy₁ : 1 + y ≠ 0)
    (hy : x - y ≠ 0) :
    HasDerivAt (fun y ↦ (1 + x)⁻¹ * (Real.log (1 + y) - Real.log (x - y)))
      ((x - y)⁻¹ * (1 + y)⁻¹) y := by
  have hx₁ : 1 + x ≠ 0 := fun h ↦ hx (by linarith)
  have h₁ : HasDerivAt (fun y ↦ Real.log (1 + y)) (1 + y)⁻¹ y := by
    simpa using ((hasDerivAt_id y).const_add 1).log hy₁
  have h₂ : HasDerivAt (fun y ↦ Real.log (x - y)) (-(x - y)⁻¹) y := by
    simpa [neg_div] using ((hasDerivAt_id y).const_sub x).log hy
  refine ((h₁.sub h₂).const_mul (1 + x)⁻¹).congr_deriv ?_
  field_simp
  ring

/-- The antiderivative `(1 + x)⁻¹ (log |1 + y| - log |x - y|)` tends to `0` at infinity. -/
private theorem tendsto_log_one_add_sub_log_sub (x : ℝ) :
    Tendsto (fun y ↦ (1 + x)⁻¹ * (Real.log (1 + y) - Real.log (x - y))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_log_comp_add_sub_log 1).sub
    (Real.tendsto_log_comp_add_sub_log (-x))).const_mul (1 + x)⁻¹
  rw [sub_zero, mul_zero] at h
  refine h.congr fun y ↦ ?_
  rw [← Real.log_neg_eq_log (x - y), neg_sub, add_comm y 1, ← sub_eq_add_neg]
  ring

/-- The integral of `(x - y)⁻¹ (1 + y)⁻¹` over `(b, ∞)`, for `b` to the right of `x` and `-1`. -/
private theorem integrableOn_Ioi_inv_sub_mul_inv_one_add_and_integral (hx : x ≠ -1) {b : ℝ}
    (hb : -1 < b) (hxb : x < b) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ * (1 + y)⁻¹) (Ioi b) ∧
      ∫ y in Ioi b, (x - y)⁻¹ * (1 + y)⁻¹ =
        -((1 + x)⁻¹ * (Real.log (1 + b) - Real.log (x - b))) := by
  have hderiv : ∀ y ∈ Ici b, HasDerivAt (fun y ↦ (1 + x)⁻¹ * (Real.log (1 + y) -
      Real.log (x - y))) ((x - y)⁻¹ * (1 + y)⁻¹) y := fun y (hy : b ≤ y) ↦
    hasDerivAt_log_one_add_sub_log_sub hx (by linarith) (by linarith)
  have hneg : ∀ y ∈ Ioi b, (x - y)⁻¹ * (1 + y)⁻¹ ≤ 0 := fun y (hy : b < y) ↦
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (by linarith)) (inv_nonneg.2 (by linarith))
  refine ⟨integrableOn_Ioi_deriv_of_nonpos' hderiv hneg (tendsto_log_one_add_sub_log_sub x), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg (tendsto_log_one_add_sub_log_sub x),
    zero_sub]

/-- The truncated Hilbert transform of `1_{t ≥ 0} / (1 + t)` at `x` is `π⁻¹` times the integral of
`(x - y)⁻¹ (1 + y)⁻¹` over `{y ≥ 0 | ε < |x - y|}`. -/
private theorem hilbertTruncated_indicator_inv_one_add (ε x : ℝ) :
    hilbertTruncated ((Ici 0).indicator fun t ↦ (1 + t)⁻¹) ε x =
      Real.pi⁻¹ * ∫ y in {y : ℝ | ε < |x - y|} ∩ Ici 0, (x - y)⁻¹ * (1 + y)⁻¹ := by
  have hfun : (fun y ↦ (x - y)⁻¹ • (Ici 0).indicator (fun t ↦ (1 + t)⁻¹) y) =
      (Ici 0).indicator fun y ↦ (x - y)⁻¹ * (1 + y)⁻¹ := by
    ext y
    by_cases hy : y ∈ Ici 0 <;> simp [hy]
  rw [hilbertTruncated_def, hfun, setIntegral_indicator measurableSet_Ici, smul_eq_mul]

/-- To the left of the jump, the truncations of `1_{t ≥ 0} / (1 + t)` at `x` are, for `ε < -x`,
the absolutely convergent integral `π⁻¹ ∫_0^∞ (x - y)⁻¹ (1 + y)⁻¹ dy = log |x| / (π (1 + x))`. -/
private theorem hilbertTruncated_indicator_inv_one_add_of_neg (hx : x < 0) (hx₁ : x ≠ -1) {ε : ℝ}
    (hε : ε < -x) :
    hilbertTruncated ((Ici 0).indicator fun t ↦ (1 + t)⁻¹) ε x =
      Real.log x / (Real.pi * (1 + x)) := by
  have hx₁' : 1 + x ≠ 0 := fun h ↦ hx₁ (by linarith)
  have hS : {y : ℝ | ε < |x - y|} ∩ Ici 0 = Ici 0 := by
    refine inter_eq_right.2 fun y (hy : 0 ≤ y) ↦ ?_
    rw [mem_ofPred_eq, abs_of_neg (by linarith)]
    linarith
  rw [hilbertTruncated_indicator_inv_one_add, hS, integral_Ici_eq_integral_Ioi,
    (integrableOn_Ioi_inv_sub_mul_inv_one_add_and_integral hx₁ neg_one_lt_zero hx).2]
  simp only [add_zero, Real.log_one, sub_zero]
  field_simp
  ring

/-- To the right of the jump, for `0 < ε < x`, the truncation of `1_{t ≥ 0} / (1 + t)` at `x` is
`π⁻¹ (1 + x)⁻¹ (log (1 + x - ε) - log (1 + x + ε) + log x)`: the region of integration is
`[0, x - ε) ∪ (x + ε, ∞)`. -/
private theorem hilbertTruncated_indicator_inv_one_add_of_pos (hx₁ : x ≠ -1) {ε : ℝ}
    (hε₀ : 0 < ε) (hεx : ε < x) :
    hilbertTruncated ((Ici 0).indicator fun t ↦ (1 + t)⁻¹) ε x =
      Real.pi⁻¹ * ((1 + x)⁻¹ * (Real.log (1 + (x - ε)) - Real.log (1 + (x + ε))) +
        (1 + x)⁻¹ * Real.log x) := by
  have hS : {y : ℝ | ε < |x - y|} ∩ Ici 0 = Ico 0 (x - ε) ∪ Ioi (x + ε) := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_union, mem_Ico, mem_Ioi, lt_abs]
    constructor
    · rintro ⟨h | h, hy⟩
      · exact Or.inl ⟨hy, by linarith⟩
      · exact Or.inr (by linarith)
    · rintro (⟨hy, h⟩ | h)
      · exact ⟨Or.inl (by linarith), hy⟩
      · exact ⟨Or.inr (by linarith), by linarith⟩
  have hderiv : ∀ y ∈ uIcc 0 (x - ε), HasDerivAt (fun y ↦ (1 + x)⁻¹ * (Real.log (1 + y) -
      Real.log (x - y))) ((x - y)⁻¹ * (1 + y)⁻¹) y := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    exact hasDerivAt_log_one_add_sub_log_sub hx₁ (by linarith [hy.1]) (by linarith [hy.2])
  have hcont : ContinuousOn (fun y ↦ (x - y)⁻¹ * (1 + y)⁻¹) (Icc 0 (x - ε)) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦
      (show (0 : ℝ) < x - y by linarith [hy.2]).ne').mul
      ((continuousOn_const.add continuousOn_id).inv₀ fun y hy ↦
        (show (0 : ℝ) < 1 + y by linarith [hy.1]).ne')
  have hleft : ∫ y in Ico 0 (x - ε), (x - y)⁻¹ * (1 + y)⁻¹ =
      (1 + x)⁻¹ * (Real.log (1 + (x - ε)) - Real.log (x - (x - ε))) -
        (1 + x)⁻¹ * (Real.log (1 + 0) - Real.log (x - 0)) := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc (by linarith))]
  obtain ⟨hint, hright⟩ :=
    integrableOn_Ioi_inv_sub_mul_inv_one_add_and_integral hx₁ (b := x + ε) (by linarith)
      (by linarith)
  have hdisj : Disjoint (Ico 0 (x - ε)) (Ioi (x + ε)) :=
    disjoint_left.2 fun y h₁ (h₂ : x + ε < y) ↦ by linarith [h₁.2]
  rw [hilbertTruncated_indicator_inv_one_add, hS, setIntegral_union hdisj measurableSet_Ioi
    (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self) hint, hleft, hright, sub_sub_cancel,
    show x - (x + ε) = -ε by ring, Real.log_neg_eq_log, add_zero, sub_zero, Real.log_one,
    zero_sub]
  ring

/-- **The Hilbert transform of the one-sided reciprocal**: for `x ≠ 0` and `x ≠ -1`,
`H [1_{t ≥ 0} / (1 + t)] (x) = log |x| / (π (1 + x))`. For `x > 0` the principal value is needed;
for `x < 0` the defining integral converges absolutely. -/
theorem hasHilbertTransformAt_indicator_inv_one_add (hx₀ : x ≠ 0) (hx₁ : x ≠ -1) :
    HasHilbertTransformAt ((Ici 0).indicator fun t ↦ (1 + t)⁻¹)
      (Real.log x / (Real.pi * (1 + x))) x := by
  have hx₁' : 1 + x ≠ 0 := fun h ↦ hx₁ (by linarith)
  rw [hasHilbertTransformAt_iff_tendsto]
  rcases hx₀.lt_or_gt with hneg | hpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hneg)] with ε hε
    exact (hilbertTruncated_indicator_inv_one_add_of_neg hneg hx₁ hε.2).symm
  · -- the truncations are a continuous function of `ε`, whose value at `0` is the claimed one
    let φ : ℝ → ℝ := fun ε ↦ Real.pi⁻¹ * ((1 + x)⁻¹ * (Real.log (1 + (x - ε)) -
      Real.log (1 + (x + ε))) + (1 + x)⁻¹ * Real.log x)
    have hφ : ContinuousAt φ 0 := by
      have h₀ : 1 + (x - 0) ≠ 0 := by simpa using hx₁'
      have h₀' : 1 + (x + 0) ≠ 0 := by simpa using hx₁'
      exact continuousAt_const.mul ((continuousAt_const.mul
        (((continuousAt_const.add (continuousAt_const.sub continuousAt_id)).log h₀).sub
          ((continuousAt_const.add (continuousAt_const.add continuousAt_id)).log h₀'))).add
        continuousAt_const)
    have hφ0 : φ 0 = Real.log x / (Real.pi * (1 + x)) := by
      simp only [φ, sub_zero, add_zero, sub_self, mul_zero, zero_add]
      field_simp
    rw [← hφ0]
    refine (hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    exact (hilbertTruncated_indicator_inv_one_add_of_pos hx₁ hε.1 hε.2).symm

end TauCeti
