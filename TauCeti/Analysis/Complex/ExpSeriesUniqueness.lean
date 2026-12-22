/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniqueness of the coefficients of exponential series and of series of complex powers

Let `a i` be distinct complex exponents, with an arbitrary index type. If a series
`∑ i, exp (a i * t) • c i` converges unconditionally for `t` in a nonempty open real interval and
the exponents with `c i ≠ 0` have only finitely many imaginary parts, then its sum on the interval
determines every `c i`. The same holds for `∑ i, x ^ a i • c i`. The condition on imaginary parts
holds when the exponents are real, and when they lie in finitely many classes modulo `ℤ`
(`TauCeti.finite_image_im_of_forall_exists_add_intCast`). There is no condition on the real parts:
they may accumulate, and need not be bounded below.

The condition on imaginary parts cannot be omitted. Up to a null set, an open disc with centre `z`
and radius `1` is a disjoint union of closed discs with centres `z i ≠ z` and radii `r i`. By the
mean value property, `exp (z * t) = ∑ i, r i ^ 2 * exp (z i * t)` for every `t`.

## Main results

* `TauCeti.eq_of_hasSum_cexp_smul`, `TauCeti.eq_zero_of_hasSum_cexp_smul`: uniqueness of the
  coefficients of an exponential series.
* `TauCeti.eq_of_hasSum_cpow_smul`, `TauCeti.eq_zero_of_hasSum_cpow_smul`: uniqueness of the
  coefficients of a series of complex powers.

## Proof

For scalar coefficients the convergence is absolute. As the imaginary parts of the exponents are
bounded, the series converges to a holomorphic function on a vertical strip, and if it vanishes on
a real interval then it vanishes on the strip. Suppose that some coefficient is nonzero, and choose
`k` with `c k ≠ 0` and `(a k).im` minimal. Divide by `exp (a k * z)` and average over the segment
from `σ` to `σ + T * I`. As `T → ∞`, only the term with index `k` survives, so `c k = 0`.
-/

public section

open Complex Filter Function Set Topology
open scoped Real

namespace TauCeti

variable {ι : Type*}

/-- The average of `t ↦ exp (ν * t)` over `[0, T]` has norm at most `1` if `ν.re ≤ 0`. -/
private theorem norm_average_cexp_le {ν : ℂ} (hν : ν.re ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (ν * t)‖ ≤ 1 := by
  obtain rfl | hT := hT.eq_or_lt
  · simp
  have h : ‖∫ t in (0 : ℝ)..T, cexp (ν * t)‖ ≤ 1 * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hT.le] at ht
    simpa [norm_exp] using mul_nonpos_of_nonpos_of_nonneg hν ht.1.le
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT]
  simpa [abs_of_pos hT] using h

/-- The averages of `t ↦ exp (ν * t)` over `[0, T]` tend to `0` as `T → ∞` if `ν.re ≤ 0` and
`ν ≠ 0`. -/
private theorem tendsto_average_cexp {ν : ℂ} (hν : ν.re ≤ 0) (hν0 : ν ≠ 0) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (ν * t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖ν‖))
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [integral_exp_mul_complex hν0, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hT.le,
    norm_div]
  gcongr
  have h : ‖cexp (ν * T)‖ ≤ 1 := by
    simpa [norm_exp] using mul_nonpos_of_nonpos_of_nonneg hν hT.le
  calc ‖cexp (ν * T) - cexp (ν * (0 : ℝ))‖ ≤ ‖cexp (ν * T)‖ + ‖cexp (ν * (0 : ℝ))‖ :=
        norm_sub_le _ _
    _ ≤ 2 := by simp only [ofReal_zero, mul_zero, Complex.exp_zero, norm_one]; linarith

/-- If `∑ i, d i * exp (ν i * t)` vanishes for all `t ≥ 0`, where `d` is absolutely summable, no
`ν i` has positive real part and `ν i = 0` only for `i = k`, then `d k = 0`. -/
private theorem eq_zero_of_tsum_mul_cexp_eq_zero {d ν : ι → ℂ} {k : ι}
    (hd : Summable (‖d ·‖)) (hre : ∀ i, (ν i).re ≤ 0) (hν : ∀ i, ν i = 0 ↔ i = k)
    (h : ∀ t : ℝ, 0 ≤ t → ∑' i, d i * cexp (ν i * t) = 0) : d k = 0 := by
  classical
  have hbound (i : ι) {t : ℝ} (ht : 0 ≤ t) : ‖d i * cexp (ν i * t)‖ ≤ ‖d i‖ := by
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simpa [norm_exp] using mul_nonpos_of_nonpos_of_nonneg (hre i) ht
  -- the average of the sum is the sum of the averages, and it vanishes
  have hzero : ∀ᶠ T : ℝ in atTop,
      ∑' i, d i * ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (ν i * t)) = 0 := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hmem {t : ℝ} (ht : t ∈ uIoc 0 T) : 0 ≤ t := by
      rw [uIoc_of_le hT] at ht
      exact ht.1.le
    -- integrate termwise over the support of `d`, which is countable
    have : Countable (support d) := hd.of_norm.countable_support.to_subtype
    have hsum {t : ℝ} (ht : 0 ≤ t) : HasSum (fun i : support d ↦ d i * cexp (ν i * t)) 0 :=
      (hasSum_subtype_iff_of_support_subset (support_mul_subset_left _ _)).2
        (h t ht ▸ (hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound · ht)).of_norm.hasSum)
    have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := 0) (b := T)
      (F := fun (i : support d) (t : ℝ) ↦ d i * cexp (ν i * t)) (fun i _ ↦ ‖d i‖)
      (fun i ↦ (by fun_prop : Continuous fun t : ℝ ↦ d i * cexp (ν i * t)).aestronglyMeasurable)
      (fun i ↦ .of_forall fun t ht ↦ hbound i (hmem ht))
      (.of_forall fun _ _ ↦ hd.subtype _) intervalIntegrable_const
      (.of_forall fun t ht ↦ hsum (hmem ht))
    rw [← tsum_subtype_eq_of_support_subset (support_mul_subset_left _ _)]
    simpa [mul_left_comm] using (hs.mul_left (T : ℂ)⁻¹).tsum_eq
  have hlim : Tendsto
      (fun T : ℝ ↦ ∑' i, d i * ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (ν i * t)))
      atTop (𝓝 (∑' i, d i * if i = k then 1 else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hd (fun i ↦ .const_mul _ ?_) ?_
    · split_ifs with hi
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with T hT
        simp [(hν i).2 hi, hT]
      · exact tendsto_average_cexp (hre i) (mt (hν i).1 hi)
    · filter_upwards [eventually_ge_atTop 0] with T hT i
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_average_cexp_le (hre i) hT)
  simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun _ ↦ Eq.symm))

/-- If `∑ i, exp (a i * t) * c i` converges at the real points `r` and `s`, and the imaginary parts
of the exponents are bounded, then its sum is holomorphic on the strip `r < z.re < s`. -/
private theorem differentiableOn_tsum_cexp_mul {a c : ι → ℂ} {r s M : ℝ}
    (hM : ∀ i, |(a i).im| ≤ M) (hr : Summable fun i ↦ cexp (a i * r) * c i)
    (hs : Summable fun i ↦ cexp (a i * s) * c i) :
    DifferentiableOn ℂ (fun z ↦ ∑' i, cexp (a i * z) * c i) (re ⁻¹' Ioo r s) := by
  intro z hz
  -- near `z` the terms are dominated by their values at `r` and `s`
  let U : Set ℂ := re ⁻¹' Ioo r s ∩ {w | |w.im| < |z.im| + 1}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_lt continuous_im.abs continuous_const)
  suffices DifferentiableOn ℂ (fun z ↦ ∑' i, cexp (a i * z) * c i) U from
    (this.differentiableAt (hU.mem_nhds ⟨hz, lt_add_one |z.im|⟩)).differentiableWithinAt
  refine differentiableOn_tsum_of_summable_norm
    ((hr.norm.add hs.norm).mul_left (Real.exp (M * (|z.im| + 1)))) (fun i ↦ by fun_prop) hU
    fun i w ⟨⟨hrw, hws⟩, hw⟩ ↦ ?_
  have him : -((a i).im * w.im) ≤ M * (|z.im| + 1) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hM i) hw.le (abs_nonneg _) ((abs_nonneg _).trans (hM i))
  have hre : Real.exp ((a i).re * w.re) ≤ Real.exp ((a i).re * r) + Real.exp ((a i).re * s) := by
    rcases le_total 0 (a i).re with h0 | h0
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hws.le h0)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hrw.le h0)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  simp only [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [← add_mul, ← mul_assoc, sub_eq_neg_add, Real.exp_add]
  gcongr

/-- An exponential series with scalar coefficients that vanishes on a real interval has zero
coefficients, if the exponents are distinct and have finitely many imaginary parts. -/
private theorem eq_zero_of_hasSum_cexp_mul {a c : ι → ℂ} {r s : ℝ} (hrs : r < s)
    (ha : InjOn a (support c)) (him : ((fun i ↦ (a i).im) '' support c).Finite)
    (h : ∀ t ∈ Ioo r s, HasSum (fun i ↦ cexp (a i * t) * c i) 0) : c = 0 := by
  by_contra hc
  obtain ⟨r', hr, hrs'⟩ := exists_between hrs
  obtain ⟨s', hr', hs⟩ := exists_between hrs'
  obtain ⟨σ, hσ⟩ := exists_between hr'
  have h' : ∀ t ∈ Ioo r s, HasSum (fun i : support c ↦ cexp (a i * t) * c i) 0 := fun t ht ↦
    (hasSum_subtype_iff_of_support_subset (support_mul_subset_right _ _)).2 (h t ht)
  obtain ⟨_, ⟨k, hk, rfl⟩, hmin⟩ := him.exists_minimal ((support_nonempty_iff.2 hc).image _)
  obtain ⟨M, hM⟩ := (him.image abs).bddAbove
  -- the sum vanishes on a vertical strip, by the identity theorem
  have hdiff := differentiableOn_tsum_cexp_mul (a := fun i : support c ↦ a i)
    (fun i ↦ hM (mem_image_of_mem _ (mem_image_of_mem _ i.property)))
    (h' r' ⟨hr, hrs'⟩).summable (h' s' ⟨hr.trans hr', hs⟩).summable
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] σ) (𝓝[≠] (σ : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ ht ↦ ofReal_inj.not.2 ht
  have hreal0 : ∀ᶠ t : ℝ in 𝓝[≠] σ, ∑' i : support c, cexp (a i * t) * c i = 0 := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hσ)] with t ht
    exact (h' t ⟨hr.trans ht.1, ht.2.trans hs⟩).tsum_eq
  have hstrip := (hdiff.analyticOnNhd (isOpen_Ioo.preimage continuous_re))
    |>.eqOn_zero_of_preconnected_of_frequently_eq_zero
      ((convex_Ioo r' s').is_linear_preimage reLm.isLinear).isPreconnected (z₀ := (σ : ℂ)) hσ
      (hreal.frequently hreal0.frequently)
  have hline (t : ℝ) : ∑' i : support c, cexp (a i * (σ + t * I)) * c i = 0 :=
    hstrip (show ((σ : ℂ) + t * I).re ∈ Ioo r' s' by simpa using hσ)
  -- isolate the term with index `k`
  have hd := eq_zero_of_tsum_mul_cexp_eq_zero (ι := support c) (k := (⟨k, hk⟩ : support c))
    (d := fun i ↦ cexp (a i * σ) * c i) (ν := fun i ↦ (a i - a k) * I)
    (h' σ ⟨hr.trans hσ.1, hσ.2.trans hs⟩).summable.norm
    (fun i ↦ by
      have := le_of_not_gt fun hlt ↦ hlt.not_ge (hmin (mem_image_of_mem _ i.property) hlt.le)
      simpa using this)
    (fun i ↦ by simp [sub_eq_zero, ha.eq_iff i.property hk, Subtype.ext_iff])
    (fun t _ ↦ by
      rw [← mul_zero (cexp (-(a k * (t * I)))), ← hline t, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      rw [mul_right_comm, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
      ring_nf)
  exact hk (by simpa using hd)

/-- If the exponents `a i`, for `i ∈ s`, lie in finitely many classes modulo `ℤ`, then they have
finitely many imaginary parts. -/
theorem finite_image_im_of_forall_exists_add_intCast {a : ι → ℂ} {s : Set ι} {D : Set ℂ}
    (hD : D.Finite) (h : ∀ i ∈ s, ∃ d ∈ D, ∃ n : ℤ, a i = d + n) :
    ((fun i ↦ (a i).im) '' s).Finite := by
  refine (hD.image im).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨d, hd, n, hn⟩ := h i hi
  exact ⟨d, hd, by simp [hn]⟩

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [SeparatingDual ℂ E]
  {a : ι → ℂ} {b c : ι → E} {r s : ℝ}

/-- **Uniqueness of the coefficients of an exponential series.** Two series
`∑ i, exp (a i * t) • b i` and `∑ i, exp (a i * t) • c i` with the same sum for all `t` in a
nonempty open real interval have the same coefficients, if the exponents that occur are distinct
and have finitely many imaginary parts. -/
theorem eq_of_hasSum_cexp_smul {f : ℝ → E} (hrs : r < s) (ha : InjOn a (support b ∪ support c))
    (him : ((fun i ↦ (a i).im) '' (support b ∪ support c)).Finite)
    (hb : ∀ t ∈ Ioo r s, HasSum (fun i ↦ cexp (a i * t) • b i) (f t))
    (hc : ∀ t ∈ Ioo r s, HasSum (fun i ↦ cexp (a i * t) • c i) (f t)) : b = c := by
  funext i
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
  have hsub : support (fun i ↦ φ (b i) - φ (c i)) ⊆ support b ∪ support c := by
    intro j hj
    by_contra hj'
    simp_all
  refine sub_eq_zero.1 (congrFun (eq_zero_of_hasSum_cexp_mul hrs (ha.mono hsub)
    (him.subset (image_mono hsub)) fun t ht ↦ ?_) i)
  simpa [Function.comp_def, mul_sub] using
    ((hb t ht).map φ φ.continuous).sub ((hc t ht).map φ φ.continuous)

/-- An exponential series `∑ i, exp (a i * t) • c i` that vanishes on a nonempty open real interval
has zero coefficients, if the exponents that occur are distinct and have finitely many imaginary
parts. -/
theorem eq_zero_of_hasSum_cexp_smul (hrs : r < s) (ha : InjOn a (support c))
    (him : ((fun i ↦ (a i).im) '' support c).Finite)
    (h : ∀ t ∈ Ioo r s, HasSum (fun i ↦ cexp (a i * t) • c i) 0) : c = 0 :=
  eq_of_hasSum_cexp_smul (f := 0) hrs (by simpa using ha) (by simpa using him) h
    fun t _ ↦ by simp

/-- **Uniqueness of the coefficients of a series of complex powers.** Two series
`∑ i, x ^ a i • b i` and `∑ i, x ^ a i • c i` with the same sum for all `x` in a nonempty open real
interval have the same coefficients, if the exponents that occur are distinct and have finitely
many imaginary parts. The powers are principal, also for negative `x`. -/
theorem eq_of_hasSum_cpow_smul {f : ℝ → E} (hrs : r < s) (ha : InjOn a (support b ∪ support c))
    (him : ((fun i ↦ (a i).im) '' (support b ∪ support c)).Finite)
    (hb : ∀ x ∈ Ioo r s, HasSum (fun i ↦ (x : ℂ) ^ a i • b i) (f x))
    (hc : ∀ x ∈ Ioo r s, HasSum (fun i ↦ (x : ℂ) ^ a i • c i) (f x)) : b = c := by
  wlog hs : 0 < s generalizing b c f r s
  · -- on a negative interval, substitute `x = -y`, which rescales the coefficients
    have hsupp (d : ι → E) : support (fun i ↦ cexp (π * I * a i) • d i) = support d := by
      ext i
      simp [Complex.exp_ne_zero]
    have hpow {y : ℝ} (hy : y ∈ Ioo (-s) (-r)) (i : ι) :
        ((-y : ℝ) : ℂ) ^ a i = (y : ℂ) ^ a i * cexp (π * I * a i) := by
      rw [ofReal_cpow_of_nonpos (by linarith [hy.1]), ofReal_neg, neg_neg]
    have hmem {y : ℝ} (hy : y ∈ Ioo (-s) (-r)) : -y ∈ Ioo r s :=
      ⟨lt_neg.1 hy.2, neg_lt.1 hy.1⟩
    have h := this (f := fun y ↦ f (-y))
      (b := fun i ↦ cexp (π * I * a i) • b i) (c := fun i ↦ cexp (π * I * a i) • c i)
      (neg_lt_neg hrs) (by simpa only [hsupp] using ha)
      (by simpa only [hsupp] using him)
      (fun y hy ↦ by simpa only [smul_smul, ← hpow hy] using hb _ (hmem hy))
      (fun y hy ↦ by simpa only [smul_smul, ← hpow hy] using hc _ (hmem hy)) (by linarith)
    exact funext fun i ↦ smul_right_injective E (Complex.exp_ne_zero _) (congrFun h i)
  -- on an interval that contains positive numbers, substitute `x = exp t`
  obtain ⟨p, hp, hps⟩ := exists_between (max_lt hrs hs)
  obtain ⟨hrp, hp0⟩ := max_lt_iff.1 hp
  have hmem {t : ℝ} (ht : t ∈ Ioo (Real.log p) (Real.log s)) : Real.exp t ∈ Ioo r s :=
    ⟨hrp.trans ((Real.log_lt_iff_lt_exp hp0).1 ht.1), (Real.lt_log_iff_exp_lt hs).1 ht.2⟩
  have hexp (t : ℝ) (i : ι) : ((Real.exp t : ℝ) : ℂ) ^ a i = cexp (a i * t) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos t).ne'),
      ← ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
  exact eq_of_hasSum_cexp_smul (f := fun t ↦ f (Real.exp t)) (Real.log_lt_log hp0 hps) ha him
    (fun t ht ↦ by simpa only [hexp] using hb _ (hmem ht))
    (fun t ht ↦ by simpa only [hexp] using hc _ (hmem ht))

/-- A series of complex powers `∑ i, x ^ a i • c i` that vanishes on a nonempty open real interval
has zero coefficients, if the exponents that occur are distinct and have finitely many imaginary
parts. -/
theorem eq_zero_of_hasSum_cpow_smul (hrs : r < s) (ha : InjOn a (support c))
    (him : ((fun i ↦ (a i).im) '' support c).Finite)
    (h : ∀ x ∈ Ioo r s, HasSum (fun i ↦ (x : ℂ) ^ a i • c i) 0) : c = 0 :=
  eq_of_hasSum_cpow_smul (f := 0) hrs (by simpa using ha) (by simpa using him) h
    fun x _ ↦ by simp

end TauCeti
