/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei

/-!
# Hilbert transforms of one-sided functions

Two Hilbert transform pairs of functions supported on `[0, ∞)`, with the kernel `1 / (π (x - t))`
of `TauCeti.HasHilbertTransformAt`:

* the one-sided exponential: for `a > 0` and `x ≠ 0`,
  `H [e^{-a t} 1_{t ≥ 0}] (x) = π⁻¹ e^{-a x} Ei (a x)`, which for `x < 0` is
  `-π⁻¹ e^{a |x|} E₁ (a |x|)` (DLMF 6.2.6);
* the one-sided reciprocal: for `x ≠ 0, -1`, `H [1_{t ≥ 0} / (1 + t)] (x) = log x / (π (1 + x))`,
  where `Real.log x = log |x|`.

The point `x = 0` is excluded in both: there the truncated integrals tend to `-∞` (this is not
formalized here).

For the exponential, the substitution `s = a (t - x)` turns the truncated integral at `x` into
`-π⁻¹ e^{-a x}` times the integral of `e^{-s} / s` over `[-a x, ∞) \ (-a ε, a ε)`, whose limit
is the principal value `Ei (a x) = -⨍_{-a x}^∞ e^{-s} / s ds`
(`TauCeti.Real.tendsto_expIntegralEi_Ici`, DLMF 6.2.5). For the reciprocal,
`y ↦ (1 + x)⁻¹ (log (1 + y) - log (x - y))` is an antiderivative of `y ↦ 1 / ((x - y) (1 + y))`
(by the partial fractions
`1 / ((x - y) (1 + y)) = (1 + x)⁻¹ (1 / (x - y) + 1 / (1 + y))`); for `x < 0` the truncated
integrals are eventually constant, and for `x > 0` they are
`π⁻¹ (1 + x)⁻¹ (log (1 + x - ε) - log (1 + x + ε) + log x)`.

## Main results

* `TauCeti.hasHilbertTransformAt_indicator_exp_neg_of_ne_zero`: the one-sided exponential at
  every `x ≠ 0`, with the value `π⁻¹ e^{-a x} Ei (a x)`.
* `TauCeti.hasHilbertTransformAt_indicator_exp_neg`: the same, with the value written through
  `E₁` for `x < 0`.
* `TauCeti.hasHilbertTransformAt_indicator_inv_one_add`: the one-sided reciprocal.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (5.99)–(5.100),
  p. 269, and (5.111), p. 271.
* NIST *Digital Library of Mathematical Functions*, 6.2.5 and 6.2.6, <https://dlmf.nist.gov/6.2>.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The integrand of the truncated Hilbert integral of the one-sided exponential, after the
substitution `s = a (y - x)`, at every `y` off `{x - ε, x + ε, x}`. -/
private theorem mul_indicator_exp_neg_div_eq {a x ε y : ℝ} (ha : 0 < a)
    (hy : y ∉ ({x - ε, x + ε, x} : Set ℝ)) :
    a * (Ici (-(a * x)) \ Ioo (-(a * ε)) (a * ε)).indicator (fun s => Real.exp (-s) / s)
        (a * (y - x)) =
      -Real.exp (a * x) * {y : ℝ | ε < |x - y|}.indicator
        (fun y => (x - y)⁻¹ • (Ici (0 : ℝ)).indicator (fun t => Real.exp (-a * t)) y) y := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
  obtain ⟨hy₁, hy₂, hy₃⟩ := hy
  set T := Ici (-(a * x)) \ Ioo (-(a * ε)) (a * ε)
  have hne : |x - y| ≠ ε := fun h => by
    rcases (abs_eq (h ▸ abs_nonneg _)).1 h with h | h
    exacts [hy₁ (by linarith), hy₂ (by linarith)]
  have h1 : a * (y - x) ∈ Ici (-(a * x)) ↔ y ∈ Ici 0 := by
    simp only [mem_Ici]
    constructor <;> intro h <;> nlinarith
  have h2 : a * (y - x) ∈ Ioo (-(a * ε)) (a * ε) ↔ ¬ε < |x - y| := by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos ha, mul_lt_mul_iff_right₀ ha, abs_sub_comm,
      not_lt, lt_iff_le_and_ne, and_iff_left hne]
  by_cases hS : ε < |x - y|
  · rw [indicator_of_mem (show y ∈ {y : ℝ | ε < |x - y|} from hS)]
    by_cases h0 : y ∈ Ici 0
    · rw [indicator_of_mem (show a * (y - x) ∈ T from ⟨h1.2 h0, fun h => h2.1 h hS⟩),
        indicator_of_mem h0, smul_eq_mul, show -(a * (y - x)) = -a * y + a * x by ring,
        Real.exp_add]
      have hxy : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy₃)
      have hyx : y - x ≠ 0 := sub_ne_zero.2 hy₃
      field_simp
      ring
    · rw [indicator_of_notMem (show a * (y - x) ∉ T from fun h => h0 (h1.1 h.1)),
        indicator_of_notMem h0]
      simp
  · rw [indicator_of_notMem (show a * (y - x) ∉ T from fun h => h.2 (h2.2 hS)),
      indicator_of_notMem (show y ∉ {y : ℝ | ε < |x - y|} from hS)]
    simp

/-- The truncated Hilbert integral of the one-sided exponential, after the substitution
`s = a (y - x)`, for every real `ε`. -/
private theorem hilbertTruncated_indicator_exp_neg {a : ℝ} (ha : 0 < a) (x ε : ℝ) :
    hilbertTruncated ((Ici (0 : ℝ)).indicator fun t => Real.exp (-a * t)) ε x =
      π⁻¹ * Real.exp (-a * x) *
        -∫ s in Ici (-(a * x)) \ Ioo (-(a * ε)) (a * ε), Real.exp (-s) / s := by
  set T := Ici (-(a * x)) \ Ioo (-(a * ε)) (a * ε)
  -- the substitution `s = a (y - x)`
  have hsub : ∫ s in T, Real.exp (-s) / s =
      ∫ y, a * T.indicator (fun s => Real.exp (-s) / s) (a * (y - x)) := by
    rw [integral_const_mul, ← integral_indicator (measurableSet_Ici.diff measurableSet_Ioo),
      integral_sub_right_eq_self (fun y => T.indicator (fun s => Real.exp (-s) / s) (a * y)) x,
      Measure.integral_comp_mul_left, abs_inv, abs_of_pos ha, smul_eq_mul,
      mul_inv_cancel_left₀ ha.ne']
  -- the two integrands agree off the finite set `{x - ε, x + ε, x}`
  have hae := ((Set.toFinite ({x - ε, x + ε, x} : Set ℝ)).countable.ae_notMem volume).mono
    fun y hy => mul_indicator_exp_neg_div_eq (ε := ε) ha hy
  rw [hilbertTruncated_def, ← integral_indicator (measurableSet_lt measurable_const
    (by fun_prop)), hsub, integral_congr_ae hae, integral_const_mul, smul_eq_mul,
    show -a * x = -(a * x) by ring, Real.exp_neg]
  field_simp

/-- **The one-sided exponential at `x ≠ 0`.** For `a > 0` and `x ≠ 0`,
`H [e^{-a t} 1_{t ≥ 0}] (x) = π⁻¹ e^{-a x} Ei (a x)`. -/
theorem hasHilbertTransformAt_indicator_exp_neg_of_ne_zero {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x ≠ 0) :
    HasHilbertTransformAt ((Ici (0 : ℝ)).indicator fun t => Real.exp (-a * t))
      (π⁻¹ * Real.exp (-a * x) * Real.expIntegralEi (a * x)) x := by
  have hmul : Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero ha).ge
  rw [hasHilbertTransformAt_iff_tendsto]
  refine (((Real.tendsto_expIntegralEi_Ici (mul_ne_zero ha.ne' hx)).comp hmul).const_mul
    (π⁻¹ * Real.exp (-a * x))).congr' ?_
  exact Eventually.of_forall fun ε => (hilbertTruncated_indicator_exp_neg ha x ε).symm

/-- **The one-sided exponential** (King (5.99)–(5.100)). For `a > 0`,
`H [e^{-a t} 1_{t ≥ 0}] (x)` is `π⁻¹ e^{-a x} Ei (a x)` for `x > 0` and
`-π⁻¹ e^{a |x|} E₁ (a |x|)` for `x < 0`. -/
theorem hasHilbertTransformAt_indicator_exp_neg {a : ℝ} (ha : 0 < a) :
    (∀ x : ℝ, 0 < x → HasHilbertTransformAt ((Ici (0 : ℝ)).indicator fun t => Real.exp (-a * t))
      (π⁻¹ * Real.exp (-a * x) * Real.expIntegralEi (a * x)) x) ∧
    (∀ x : ℝ, x < 0 → HasHilbertTransformAt ((Ici (0 : ℝ)).indicator fun t => Real.exp (-a * t))
      (-π⁻¹ * Real.exp (a * |x|) * (expIntegralE 1 ((a * |x| : ℝ) : ℂ)).re) x) := by
  refine ⟨fun x hx => hasHilbertTransformAt_indicator_exp_neg_of_ne_zero ha hx.ne', fun x hx => ?_⟩
  have h := congrArg Complex.re
    (Real.ofReal_expIntegralEi_neg_eq_neg_expIntegralE_one (mul_pos ha (abs_pos.2 hx.ne)))
  rw [Complex.ofReal_re, Complex.neg_re] at h
  convert hasHilbertTransformAt_indicator_exp_neg_of_ne_zero ha hx.ne using 1
  rw [show a * x = -(a * |x|) by rw [abs_of_neg hx]; ring, h,
    show -a * x = a * |x| by rw [abs_of_neg hx]; ring]
  ring

/-! ### The one-sided reciprocal -/

/-- The antiderivative `y ↦ (1 + x)⁻¹ (log (1 + y) - log (x - y))` of
`y ↦ (x - y)⁻¹ (1 + y)⁻¹`, for `y ≠ -1, x` and `x ≠ -1`. -/
private theorem hasDerivAt_log_sub_log {x y : ℝ} (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0)
    (hxy : x - y ≠ 0) :
    HasDerivAt (fun y => (1 + x)⁻¹ * (Real.log (1 + y) - Real.log (x - y)))
      ((x - y)⁻¹ * (1 + y)⁻¹) y := by
  have h := ((((hasDerivAt_id' y).const_add 1).log hy).sub
    (((hasDerivAt_id' y).const_sub x).log hxy)).const_mul (1 + x)⁻¹
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The antiderivative tends to `0` at `+∞`. -/
private theorem tendsto_log_sub_log_atTop (x : ℝ) :
    Tendsto (fun y => (1 + x)⁻¹ * (Real.log (1 + y) - Real.log (x - y))) atTop (𝓝 0) := by
  have h := (Real.tendsto_log_comp_add_sub_log (1 + x)).comp
    (tendsto_atTop_add_const_right atTop (-x) tendsto_id)
  rw [← mul_zero (1 + x)⁻¹]
  refine (h.const_mul _).congr fun y => ?_
  simp only [Function.comp_apply, id_eq]
  rw [← Real.log_neg_eq_log (x - y), neg_sub, show y + -x + (1 + x) = 1 + y by ring,
    show y + -x = y - x by ring]

/-- The integral of `y ↦ (x - y)⁻¹ (1 + y)⁻¹` over `(a, ∞)`, for `x < a` and `-1 < a`: the
integrand is integrable there, and the integral is minus the antiderivative at `a`. -/
private theorem integral_Ioi_inv_sub_mul_inv_one_add {x a : ℝ} (hx : 1 + x ≠ 0) (ha : -1 < a)
    (hxa : x < a) :
    IntegrableOn (fun y => (x - y)⁻¹ * (1 + y)⁻¹) (Ioi a) ∧
      ∫ y in Ioi a, (x - y)⁻¹ * (1 + y)⁻¹ =
        -((1 + x)⁻¹ * (Real.log (1 + a) - Real.log (x - a))) := by
  have hd : ∀ y ∈ Ioi a, HasDerivAt (fun y => (1 + x)⁻¹ * (Real.log (1 + y) - Real.log (x - y)))
      ((x - y)⁻¹ * (1 + y)⁻¹) y := fun y (hy : a < y) =>
    hasDerivAt_log_sub_log hx (by linarith) (by linarith)
  have hc := (hasDerivAt_log_sub_log (y := a) hx (by linarith) (by linarith)).continuousAt
    |>.continuousWithinAt (s := Ici a)
  have hneg : ∀ y ∈ Ioi a, (x - y)⁻¹ * (1 + y)⁻¹ ≤ 0 := fun y (hy : a < y) =>
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (by linarith)) (inv_nonneg.2 (by linarith))
  exact ⟨integrableOn_Ioi_deriv_of_nonpos hc hd hneg (tendsto_log_sub_log_atTop x), by
    rw [integral_Ioi_of_hasDerivAt_of_nonpos hc hd hneg (tendsto_log_sub_log_atTop x), zero_sub]⟩

/-- The truncated Hilbert integral of the one-sided reciprocal is `π⁻¹` times the integral of
`y ↦ (x - y)⁻¹ (1 + y)⁻¹` over `{y ≥ 0 | ε < |x - y|}`. -/
private theorem hilbertTruncated_indicator_inv_one_add (ε x : ℝ) :
    hilbertTruncated ((Ici (0 : ℝ)).indicator fun t => (1 + t)⁻¹) ε x =
      π⁻¹ * ∫ y in {y : ℝ | ε < |x - y|} ∩ Ici 0, (x - y)⁻¹ * (1 + y)⁻¹ := by
  rw [hilbertTruncated_def, smul_eq_mul, ← setIntegral_indicator measurableSet_Ici]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop))
    fun y _ => ?_)
  by_cases hy : y ∈ Ici 0 <;> simp [hy]

/-- For `x < 0`, `x ≠ -1` and `ε < -x`, the truncated Hilbert integral of the one-sided
reciprocal at `x` is already `log x / (π (1 + x))`. -/
private theorem hilbertTruncated_indicator_inv_one_add_of_neg {x ε : ℝ} (hx : x < 0)
    (hx₁ : 1 + x ≠ 0) (hε : ε < -x) :
    hilbertTruncated ((Ici (0 : ℝ)).indicator fun t => (1 + t)⁻¹) ε x =
      Real.log x / (π * (1 + x)) := by
  have hset : {y : ℝ | ε < |x - y|} ∩ Ici 0 = Ici 0 := inter_eq_right.2 fun y (hy : 0 ≤ y) => by
    simp only [mem_ofPred_eq, abs_of_neg (show x - y < 0 by linarith)]
    linarith
  rw [hilbertTruncated_indicator_inv_one_add, hset, integral_Ici_eq_integral_Ioi,
    (integral_Ioi_inv_sub_mul_inv_one_add hx₁ (by norm_num) hx).2]
  simp only [add_zero, Real.log_one, zero_sub, sub_zero]
  field_simp

/-- For `0 < ε < x`, the truncated Hilbert integral of the one-sided reciprocal at `x` is
`π⁻¹ (1 + x)⁻¹ (log (1 + x - ε) - log (1 + x + ε) + log x)`. -/
private theorem hilbertTruncated_indicator_inv_one_add_of_pos {x ε : ℝ} (hε : 0 < ε)
    (hεx : ε < x) :
    hilbertTruncated ((Ici (0 : ℝ)).indicator fun t => (1 + t)⁻¹) ε x =
      π⁻¹ * (1 + x)⁻¹ * (Real.log (1 + x - ε) - Real.log (1 + x + ε) + Real.log x) := by
  set g : ℝ → ℝ := fun y => (x - y)⁻¹ * (1 + y)⁻¹
  have h1x : 1 + x ≠ 0 := by linarith
  -- the domain is `[0, x - ε) ∪ (x + ε, ∞)`
  have hset : {y : ℝ | ε < |x - y|} ∩ Ici 0 = Ico 0 (x - ε) ∪ Ioi (x + ε) := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_union, mem_Ico, mem_Ioi, lt_abs]
    constructor
    · rintro ⟨h | h, hy⟩
      · exact Or.inl ⟨hy, by linarith⟩
      · exact Or.inr (by linarith)
    · rintro (⟨hy, h⟩ | h)
      · exact ⟨Or.inl (by linarith), hy⟩
      · exact ⟨Or.inr (by linarith), by linarith⟩
  have hd : ∀ y ∈ uIcc 0 (x - ε), HasDerivAt
      (fun y => (1 + x)⁻¹ * (Real.log (1 + y) - Real.log (x - y))) (g y) y := fun y hy => by
    rw [uIcc_of_le (by linarith)] at hy
    exact hasDerivAt_log_sub_log h1x (by linarith [hy.1]) (by linarith [hy.2])
  have hgc : ContinuousOn g (Icc 0 (x - ε)) := fun y hy =>
    (((continuousAt_const.sub continuousAt_id).inv₀
      (sub_ne_zero.2 (ne_of_gt (by linarith [hy.2] : y < x)))).mul
      ((continuousAt_const.add continuousAt_id).inv₀
        (by linarith [hy.1] : (0 : ℝ) < 1 + y).ne')).continuousWithinAt
  have hR := integral_Ioi_inv_sub_mul_inv_one_add (a := x + ε) h1x (by linarith) (by linarith)
  rw [hilbertTruncated_indicator_inv_one_add, hset, setIntegral_union
    (Set.disjoint_left.2 fun y h1 (h2 : x + ε < y) => by linarith [h1.2]) measurableSet_Ioi
    ((hgc.integrableOn_Icc).mono_set Ico_subset_Icc_self) hR.1, hR.2,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hgc.intervalIntegrable_of_Icc (by linarith))]
  simp only [add_zero, Real.log_one, show x - (x - ε) = ε by ring,
    show x - (x + ε) = -ε by ring, Real.log_neg_eq_log]
  ring_nf

/-- **The one-sided reciprocal** (King (5.111)). For `x ≠ 0, -1`,
`H [1_{t ≥ 0} / (1 + t)] (x) = log x / (π (1 + x))`, where `Real.log x = log |x|` for `x < 0`. -/
theorem hasHilbertTransformAt_indicator_inv_one_add {x : ℝ} (hx₀ : x ≠ 0) (hx₁ : x ≠ -1) :
    HasHilbertTransformAt ((Ici (0 : ℝ)).indicator fun t => (1 + t)⁻¹)
      (Real.log x / (π * (1 + x))) x := by
  have h1x : 1 + x ≠ 0 := fun h => hx₁ (by linarith)
  rw [hasHilbertTransformAt_iff_tendsto]
  rcases hx₀.lt_or_gt with hneg | hpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hneg)] with ε hε
    exact (hilbertTruncated_indicator_inv_one_add_of_neg hneg h1x hε.2).symm
  set G : ℝ → ℝ := fun ε => π⁻¹ * (1 + x)⁻¹ *
    (Real.log (1 + x - ε) - Real.log (1 + x + ε) + Real.log x)
  have hG : ContinuousAt G 0 := by
    have h1 : ContinuousAt (fun ε => Real.log (1 + x - ε)) 0 :=
      (Real.continuousAt_log (by linarith)).comp (by fun_prop)
    have h2 : ContinuousAt (fun ε => Real.log (1 + x + ε)) 0 :=
      (Real.continuousAt_log (by linarith)).comp (by fun_prop)
    exact continuousAt_const.mul ((h1.sub h2).add continuousAt_const)
  have hG0 : G 0 = Real.log x / (π * (1 + x)) := by
    simp only [G, sub_zero, add_zero, sub_self, zero_add]
    field_simp
  rw [← hG0]
  refine (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  exact (hilbertTruncated_indicator_inv_one_add_of_pos hε.1 hε.2).symm

end TauCeti
