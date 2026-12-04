/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mean oscillation about the average

On a set `s` of finite measure, the `L¹` deviation of an integrable `f` from its average
`f_s = ⨍_s f` is at most twice its deviation from any constant `c`:

`∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖`,

and for `1 ≤ γ` the `γ`-th powers satisfy `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ`; the former is
the case `γ = 1` of the latter. Divided by `μ s`, the same comparison holds for the means:

`⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`.

These are the Bochner-integral forms of the `Lᵖ` comparison `TauCeti.eLpNorm_sub_setAverage_le`.
Its lower-integral form `∫⁻_s ‖f - f_s‖^γ ≤ 2^γ ∫⁻_s ‖f - c‖^γ` needs only measurability of `f`,
not integrability: if `f` is not integrable on `s`, its right side is infinite. The `L²`
analogue, with factor `4`, is `TauCeti.setIntegral_norm_sub_setAverage_sq_le`. Jensen's
inequality `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ` is recorded alongside. In a real inner product space the
average is the best constant for the square deviation, with no loss, and this also holds for the
averaged square deviation: `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²`.

Taking for `c` the average `f'_s` of `f` under a larger measure `ν' ≥ μ`, and enlarging the
measure on the right, compares the mean oscillations under the two measures:
`∫⁻_s ‖f - f_s‖ₑ^γ dμ ≤ 2^γ ∫⁻_s ‖f - f'_s‖ₑ^γ dν'`, with no integrability assumption.

In a real inner product space, the square mean oscillation about the average on a subset `t ⊆ s`
is at most the `L²` mass on `s`: `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. On balls of a finite-dimensional
space with an additive Haar measure, the averaged form is
`⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `t ≤ R`, with `d` the dimension,
and in any normed space of values the `γ`-th powers satisfy the same bound up to the factor `2^γ`.
If `H = Hh + Hw` on `B(c, R)`, the `L^γ` mean oscillation of `H` on `B(c, t)` is controlled by
that of `Hh` and by `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`.

## Main results

* `TauCeti.setIntegral_norm_sub_setAverage_le_two_mul`: `∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖`.
* `TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul`,
  `TauCeti.setLIntegral_enorm_sub_setAverage_le_two_mul`:
  `∫⁻_s ‖f - f_s‖^γ ≤ 2^γ ∫⁻_s ‖f - c‖^γ` for `1 ≤ γ`, and its case `γ = 1`, for measurable `f`.
* `TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul`:
  `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for `1 ≤ γ`.
* `TauCeti.setLIntegral_restrict_enorm_sub_setAverage_le_two_mul`: restricting the measure to any
  set `Ω` costs at most a factor `2`, `∫_{s ∩ Ω} ‖f - f_{s ∩ Ω}‖ ≤ 2 ∫_s ‖f - f_s‖`, with no
  integrability or finiteness assumption.
* `TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_of_le`: for `1 ≤ p` and measures `ν ≤ ν'`,
  `∫⁻_s ‖f - f_{s,ν}‖ₑ^p dν ≤ 2^p ∫⁻_s ‖f - f_{s,ν'}‖ₑ^p dν'`, with no integrability assumption.
* `TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow`: Jensen's inequality
  `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ` for `γ ≥ 1`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le`: `⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ`
  for `γ ≥ 1`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq`:
  `⨍_s ‖f - f_s‖² ≤ ⨍_s ‖f - c‖²` in a real inner product space.
* `TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset`:
  `∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²` for `t ⊆ s`.
* `TauCeti.setAverage_norm_sub_setAverage_sq_le_mul`:
  `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖² ≤ (R / t)^d ⨍_{B(c, R)} ‖g‖²` for `‖g‖²` integrable on
  `B(c, R)` and `0 ≤ t ≤ R`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_mul`: for `1 ≤ γ`, `‖g‖^γ` integrable on
  `B(c, R)` and `0 ≤ t ≤ R`, `⨍_{B(c, t)} ‖g - g_{B(c, t)}‖^γ ≤ 2^γ (R / t)^d ⨍_{B(c, R)} ‖g‖^γ`.
* `TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add`: the `L^γ` mean oscillation of a
  sum `H = Hh + Hw` on `B(c, t)` is at most `2^γ 2^(γ - 1)` times that of `Hh` plus
  `(R / t)^d ⨍_{B(c, R)} ‖Hw‖^γ`, for `0 ≤ t ≤ R`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s : Set X}

/-- **The `L^γ` mean oscillation about the average.** On a set `s` of finite measure, for
`1 ≤ γ`, `∫_s ‖f - f_s‖^γ ≤ 2^γ ∫_s ‖f - c‖^γ` for every constant `c` with `‖f - c‖^γ` integrable
on `s`, where `f_s` is the average of `f` over `s`. -/
theorem setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ} (hγ : 1 ≤ γ)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F)
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ∫ x in s, ‖f x - c‖ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫_s ‖g‖^γ` is the real part of `‖g‖_{L^γ(s)}^γ`, the `L¹` norm of `‖g‖^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      eLpNorm (fun x ↦ ‖g x‖ ^ γ) 1 (μ.restrict s) =
          eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ ∧
        ∫ x in s, ‖g x‖ ^ γ ∂μ = (eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ).toReal :=
    fun g hg ↦ by
      have h := eLpNorm_norm_rpow (p := 1) g hg hγ0
      rw [one_mul] at h
      refine ⟨h, ?_⟩
      have hm := (hg.norm.aemeasurable.pow_const γ).aestronglyMeasurable
      rw [← h, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)]
  have ha := hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const)
  have hc := hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const)
  -- The `Lᵖ` comparison at `p = γ`, raised to the power `γ`.
  have h := ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le (μ := μ) (f := f) hs
    (p := ENNReal.ofReal γ) (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le] at h
  have hfin : eLpNorm (fun x ↦ f x - c) (ENNReal.ofReal γ) (μ.restrict s) ^ γ ≠ ⊤ := by
    rw [← hc.1]
    exact (memLp_one_iff_integrable.2 hfc).eLpNorm_ne_top
  rw [ha.2, hc.2]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  simp

/-- **The `L^γ` mean oscillation about the average, in lower integrals.** On a set `s` of finite
measure, for `1 ≤ γ` and every constant `c`, `∫⁻_s ‖f - f_s‖^γ ≤ 2^γ ∫⁻_s ‖f - c‖^γ`, where `f_s`
is the average of `f` over `s`. Only measurability of `f` is needed: when `f` is not integrable
on `s`, the right side is infinite. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ}
    (hγ : 1 ≤ γ) (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ^ γ ∂μ ≤ 2 ^ γ * ∫⁻ x in s, ‖f x - c‖ₑ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫⁻_s ‖g‖^γ` is `‖g‖_{L^γ(s)}^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      ∫⁻ x in s, ‖g x‖ₑ ^ γ ∂μ = eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ := fun g hg ↦ by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hγ0).ne' ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hγ0.le, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hγ0]
  rw [hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const),
    hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const),
    ← ENNReal.mul_rpow_of_nonneg _ _ hγ0.le]
  exact ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le hs
    (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le

/-- **The `L¹` mean oscillation about the average, in lower integrals.** On a set `s` of finite
measure, `∫⁻_s ‖f - f_s‖ ≤ 2 ∫⁻_s ‖f - c‖` for every constant `c`, where `f_s` is the average of
`f` over `s`. Only measurability of `f` is needed. -/
theorem setLIntegral_enorm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ∫⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  simpa using setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf c

/-- **The `L¹` mean oscillation about the average.** On a set `s` of finite measure,
`∫_s ‖f - f_s‖ ≤ 2 ∫_s ‖f - c‖` for every constant `c`, where `f_s` is the average of `f` over
`s`. -/
theorem setIntegral_norm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ)
    (c : F) : ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ∂μ ≤ 2 * ∫ x in s, ‖f x - c‖ ∂μ := by
  simpa using setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf.aestronglyMeasurable
    c (by simp_rw [Real.rpow_one]; exact (hf.sub (integrableOn_const hs)).norm)

omit [CompleteSpace F] in
private theorem setAverage_eq_zero_of_not_completeSpace_and_integrableOn
    (h : ¬ (CompleteSpace F ∧ IntegrableOn f s μ)) : ⨍ x in s, f x ∂μ = 0 := by
  rcases not_and_or.1 h with hC | hf
  · rw [average, integral_of_not_completeSpace hC]
  · rw [setAverage_eq, integral_undef hf, smul_zero]

omit [CompleteSpace F] in
/-- **Restricting the measure costs at most a factor `2` in the mean oscillation.** For any set
`Ω`, the oscillation of `f` on `s` for `μ.restrict Ω`, about its average for `μ.restrict Ω`, is at
most twice its oscillation on `s` for `μ`, about its average for `μ`:
`∫_{s ∩ Ω} ‖f - f_{s ∩ Ω}‖ ≤ 2 ∫_s ‖f - f_s‖`. -/
theorem setLIntegral_restrict_enorm_sub_setAverage_le_two_mul (Ω : Set X) :
    ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω ≤
      2 * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  by_cases hint : (CompleteSpace F ∧ IntegrableOn f s μ) ∧ μ.restrict Ω s ≠ ⊤
  · -- The average over `s` for `μ.restrict Ω` is at least as good a constant as the one for `μ`.
    obtain ⟨⟨_, hint⟩, hfin⟩ := hint
    have hle : (μ.restrict Ω).restrict s ≤ μ.restrict s :=
      Measure.restrict_mono subset_rfl Measure.restrict_le_self
    have hm : AEStronglyMeasurable f ((μ.restrict Ω).restrict s) :=
      hint.restrict.aestronglyMeasurable
    have h := eLpNorm_sub_setAverage_le (f := f) hfin le_rfl (⨍ z in s, f z ∂μ)
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y - _) (hm.sub aestronglyMeasurable_const),
      eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y - _)
        (hm.sub aestronglyMeasurable_const)] at h
    exact h.trans (by gcongr)
  · -- Otherwise the average over `s` for `μ` vanishes, and the one for `μ.restrict Ω` is at most
    -- the mean of `‖f‖` there.
    have hc : ⨍ z in s, f z ∂μ = 0 := by
      rcases not_and_or.1 hint with h | h
      · exact setAverage_eq_zero_of_not_completeSpace_and_integrableOn h
      · have hs : μ s = ⊤ :=
          top_unique ((not_ne_iff.1 h).symm.trans_le (Measure.restrict_apply_le _ _))
        simp [setAverage_eq, measureReal_def, hs]
    rw [hc]
    simp only [sub_zero]
    calc ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω
        ≤ ∫⁻ y in s, (‖f y‖ₑ + ‖⨍ z in s, f z ∂μ.restrict Ω‖ₑ) ∂μ.restrict Ω :=
          lintegral_mono fun _ ↦ eNorm_sub_le
      _ = ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω +
            ‖⨍ z in s, f z ∂μ.restrict Ω‖ₑ * μ.restrict Ω s := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω + ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω := by
          rw [mul_comm]
          gcongr
          exact measure_mul_enorm_setAverage_le _ _ _
      _ = 2 * ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω := (two_mul _).symm
      _ ≤ 2 * ∫⁻ y in s, ‖f y‖ₑ ∂μ := by
          gcongr
          exact Measure.restrict_le_self

/-- **The `p`-th power mean oscillation under a larger measure.** For `p ≥ 1` and measures
`ν ≤ ν'`, `∫⁻_s ‖f - f_{s,ν}‖ₑ^p dν ≤ 2^p ∫⁻_s ‖f - f_{s,ν'}‖ₑ^p dν'`, where `f_{s,ν}` is the
average of `f` over `s` with respect to `ν`: the average is within a factor `2^p` of the best
constant, and the deviation from a fixed constant only grows under the larger measure. No
measurability of `f` or `s` and no finiteness of the measures is needed. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le_of_le {ν ν' : Measure X} (hν : ν ≤ ν') {p : ℝ}
    (hp : 1 ≤ p) (s : Set X) :
    ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν ≤
      2 ^ p * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν'‖ₑ ^ p ∂ν' := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmono : ν.restrict s ≤ ν'.restrict s := Measure.restrict_mono subset_rfl hν
  set c := ⨍ z in s, f z ∂ν'
  -- The deviation from the constant `c` only grows under the larger measure.
  refine le_trans ?_ (by gcongr : 2 ^ p * ∫⁻ y in s, ‖f y - c‖ₑ ^ p ∂ν ≤ _)
  -- If both averages vanish, the factor `2 ^ p ≥ 1` suffices.
  have hzero (h0 : ⨍ z in s, f z ∂ν = 0) (hc0 : c = 0) :
      ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν ≤ 2 ^ p * ∫⁻ y in s, ‖f y - c‖ₑ ^ p ∂ν := by
    rw [h0, hc0]
    exact le_mul_of_one_le_left' (ENNReal.one_le_rpow one_le_two hp0)
  by_cases hm : AEStronglyMeasurable f (ν.restrict s)
  swap
  · -- `f` is integrable on `s` for neither measure, so both averages vanish.
    exact hzero (by rw [setAverage_eq, integral_undef fun h ↦ hm h.aestronglyMeasurable,
        smul_zero])
      (by simp only [c, setAverage_eq, integral_undef fun h ↦
        hm (h.aestronglyMeasurable.mono_measure hmono), smul_zero])
  by_cases hfin : ν s = ⊤
  · -- Averages over sets of infinite measure vanish.
    have hfin' : ν' s = ⊤ := top_unique (hfin ▸ Measure.le_iff'.1 hν _)
    exact hzero (by simp [setAverage_eq, measureReal_def, hfin])
      (by simp [c, setAverage_eq, measureReal_def, hfin'])
  -- The `Lᵖ` comparison with the constant `c`, raised to the power `p`.
  have hpow (g : X → F) (hg : AEStronglyMeasurable g (ν.restrict s)) :
      eLpNorm g (.ofReal p) (ν.restrict s) ^ p = ∫⁻ y in s, ‖g y‖ₑ ^ p ∂ν := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := p.toNNReal) (by simpa using hp0) hg
    rwa [Real.coe_toNNReal _ hp0.le] at h
  rw [← hpow (fun y ↦ f y - ⨍ z in s, f z ∂ν) (hm.sub aestronglyMeasurable_const),
    ← hpow (fun y ↦ f y - c) (hm.sub aestronglyMeasurable_const),
    ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  gcongr
  exact eLpNorm_sub_setAverage_le hfin (ENNReal.one_le_ofReal.2 hp) c

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- **Jensen's inequality for a power of a mean.** For `γ ≥ 1`, if `‖g‖ ^ γ` is integrable on
`s`, then `(⨍_s ‖g‖) ^ γ ≤ ⨍_s ‖g‖ ^ γ`. If `μ s` is `0` or `∞`, both averages are `0`. -/
theorem rpow_setAverage_norm_le_setAverage_norm_rpow {g : X → F} {γ : ℝ} (hγ : 1 ≤ γ)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) s μ) :
    (⨍ x in s, ‖g x‖ ∂μ) ^ γ ≤ ⨍ x in s, ‖g x‖ ^ γ ∂μ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have ha : 0 ≤ ⨍ x in s, ‖g x‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  have h1 := ENNReal.rpow_le_rpow (enorm_setAverage_le_setLAverage μ (fun x ↦ ‖g x‖) s) hγ0
  simp only [eNorm_norm, Real.eNorm_of_nonneg ha] at h1
  have h := h1.trans ((rpow_laverage_le_laverage_rpow (μ := μ.restrict s)
    (u := fun x ↦ ‖g x‖ₑ) hγ).trans_eq (ofReal_setAverage_norm_rpow hγ0 hg).symm)
  rw [ENNReal.ofReal_rpow_of_nonneg ha hγ0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (average_nonneg fun _ ↦ by positivity)).1 h

/-- **The `L^γ` mean oscillation about the average.** For `γ ≥ 1`,
`⨍_s ‖f - f_s‖ ^ γ ≤ 2 ^ γ ⨍_s ‖f - c‖ ^ γ` for every constant `c` with `‖f - c‖ ^ γ`
integrable on `s`, where `f_s` is the average of `f` over `s`. This is
`TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul` divided by `μ s`. -/
theorem setAverage_norm_sub_setAverage_rpow_le (hf : IntegrableOn f s μ) {γ : ℝ} (hγ : 1 ≤ γ)
    {c : F} (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ := by
  rcases eq_or_ne (μ s) ⊤ with hs | hs
  · simp [setAverage_eq, measureReal_def, hs]
  rw [setAverage_eq (f := fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ),
    setAverage_eq (f := fun x ↦ ‖f x - c‖ ^ γ), smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs hγ
    hf.aestronglyMeasurable c hfc) (inv_nonneg.2 measureReal_nonneg)

/-- In a real inner product space, the average of `g` over a set `s` of finite measure minimizes
the averaged square deviation: `⨍_s ‖g - g_s‖² ≤ ⨍_s ‖g - c‖²` for every constant `c`. -/
theorem setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} (hs : μ s ≠ ⊤)
    (hg : IntegrableOn g s μ) {c : E} (hgc : IntegrableOn (fun x ↦ ‖g x - c‖ ^ 2) s μ) :
    ⨍ x in s, ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2 ∂μ ≤ ⨍ x in s, ‖g x - c‖ ^ 2 ∂μ := by
  rw [setAverage_eq (f := fun x ↦ ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2),
    setAverage_eq (f := fun x ↦ ‖g x - c‖ ^ 2), smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs hg hgc) (by positivity)

/-- **The square mean oscillation on a subset is at most the `L²` mass.** In a real inner product
space, for `f` square integrable on a set `s` and `t ⊆ s` of finite measure, the square mean
oscillation of `f` about its average over `t` is at most the `L²` mass of `f` over `s`:
`∫_t ‖f - f_t‖² ≤ ∫_s ‖f‖²`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} {t : Set X}
    (hg : MemLp g 2 (μ.restrict s)) (hts : t ⊆ s) (ht : μ t ≠ ⊤) :
    ∫ x in t, ‖g x - ⨍ y in t, g y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  have h := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq ht
    (hg.integrableOn_of_subset one_le_two hts ht) (hg.integrableOn_norm_sub_sq_of_subset hts ht 0)
  simp only [sub_zero] at h
  exact h.trans (setIntegral_mono_set (hg.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hts))

omit [CompleteSpace F] in
/-- Variant of `setAverage_norm_sub_setAverage_rpow_le` without completeness or integrability,
when the comparison constant `c` vanishes whenever the Bochner average does. -/
private theorem setAverage_norm_sub_setAverage_rpow_le_of_eq_zero {γ : ℝ} (hγ : 1 ≤ γ) {c : F}
    (h0 : ¬ (CompleteSpace F ∧ IntegrableOn f s μ) → c = 0) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ := by
  by_cases h : CompleteSpace F ∧ IntegrableOn f s μ
  · obtain ⟨_, hf⟩ := h
    by_cases hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ
    · exact setAverage_norm_sub_setAverage_rpow_le hf hγ hfc
    rcases eq_or_ne (μ s) ⊤ with hs | hs
    · simp [setAverage_eq, measureReal_def, hs]
    -- Since `f - c = (f - f_s) + (f_s - c)` on a finite-measure set, `‖f - f_s‖ ^ γ` is not
    -- integrable either, so the left-hand average vanishes.
    have hfa : ¬ IntegrableOn (fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ) s μ := fun hfa ↦ hfc <|
      Integrable.mono'
        ((hfa.add (integrableOn_const (C := ‖(⨍ y in s, f y ∂μ) - c‖ ^ γ) hs)).const_mul
          (2 ^ (γ - 1)))
        ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.aemeasurable.pow_const
          γ).aestronglyMeasurable (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact (Real.rpow_le_rpow (norm_nonneg _)
              (by simpa only [sub_add_sub_cancel] using
                norm_add_le (f x - ⨍ y in s, f y ∂μ) ((⨍ y in s, f y ∂μ) - c))
              (zero_le_one.trans hγ)).trans
              (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
    rw [setAverage_eq, integral_undef hfa, smul_zero]
    exact mul_nonneg (by positivity) (average_nonneg fun _ ↦ by positivity)
  · rw [setAverage_eq_zero_of_not_completeSpace_and_integrableOn h, h0 h]
    exact le_mul_of_one_le_left (average_nonneg fun _ ↦ by positivity)
      (Real.one_le_rpow one_le_two (zero_le_one.trans hγ))

open Metric Module in
/-- **The trivial bound for the mean oscillation on a smaller ball.** In a finite-dimensional real
normed space with an additive Haar measure `μ`, the square mean oscillation of a function `g` with
values in a real inner product space, with `‖g‖²` integrable on `B(c, R)`, on `B(c, t)` is at most
`(R / t)^d` times the average of `‖g‖²` over `B(c, R)`, for `0 ≤ t ≤ R` and `d` the dimension. -/
theorem setAverage_norm_sub_setAverage_sq_le_mul {Y E : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Y → E} {c : Y} {t R : ℝ} (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (ball c R) μ)
    (ht : 0 ≤ t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ 2 ∂μ := by
  have hsub : ball c t ⊆ ball c R := ball_subset_ball htR
  have hle : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      ⨍ x in ball c t, ‖g x‖ ^ 2 ∂μ := by
    by_cases h : CompleteSpace E ∧ IntegrableOn g (ball c t) μ
    · obtain ⟨_, hgt⟩ := h
      simpa only [sub_zero] using
        setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne hgt
          (c := 0) (by simpa only [sub_zero] using hg.mono_set hsub)
    · simp [setAverage_eq_zero_of_not_completeSpace_and_integrableOn h]
  exact hle.trans (μ.setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall fun _ ↦ by positivity) ht hsub hg)

omit [CompleteSpace F] in
open Metric Module in
/-- **The trivial bound for the `L^γ` mean oscillation on a smaller ball.** In a finite-dimensional
real normed space with an additive Haar measure `μ`, for `1 ≤ γ` and `‖g‖^γ` integrable on
`B(c, R)`, the `L^γ` mean oscillation of `g` on `B(c, t)` is at most `2^γ (R / t)^d` times the
average of `‖g‖^γ` over `B(c, R)`, for `0 ≤ t ≤ R` and `d` the dimension. -/
theorem setAverage_norm_sub_setAverage_rpow_le_mul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {g : Y → F} {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {t R : ℝ}
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) (ball c R) μ) (ht : 0 ≤ t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ γ ∂μ := by
  have hle : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * ⨍ x in ball c t, ‖g x‖ ^ γ ∂μ := by
    simpa only [sub_zero] using
      setAverage_norm_sub_setAverage_rpow_le_of_eq_zero (c := 0) hγ fun _ ↦ rfl
  refine hle.trans ?_
  rw [mul_assoc]
  gcongr
  exact μ.setAverage_ball_le_div_pow_mul_setAverage_ball (.of_forall fun _ ↦ by positivity) ht
    (ball_subset_ball htR) hg

omit [CompleteSpace F] in
open Metric Module in
/-- **Comparison of mean oscillations in `L^γ` for a sum.** In a finite-dimensional real normed
space with an additive Haar measure `μ`, let `H = Hh + Hw` almost everywhere on `B(c, r)`, with
`Hh` and `Hw` in `L^γ(B(c, r))` and `γ ≥ 1`. Then for `0 ≤ ρ ≤ r` the mean oscillation of `H` in
`L^γ` on `B(c, ρ)` is at most `2^γ 2^(γ - 1)` times the sum of that of `Hh` and of
`(r / ρ)^d ⨍_{B(c, r)} ‖Hw‖^γ`, with `d` the dimension, and
`⨍_{B(c, r)} ‖Hh‖^γ ≤ 2^(γ - 1) (⨍_{B(c, r)} ‖H‖^γ + ⨍_{B(c, r)} ‖Hw‖^γ)`. -/
theorem setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    {H Hh Hw : Y → F} (hHh : MemLp Hh (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hHw : MemLp Hw (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hsplit : ∀ᵐ x ∂μ.restrict (ball c r), H x = Hh x + Hw x) :
    ⨍ y in ball c ρ, ‖H y - ⨍ z in ball c ρ, H z ∂μ‖ ^ γ ∂μ ≤
        2 ^ γ * (2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - ⨍ z in ball c ρ, Hh z ∂μ‖ ^ γ ∂μ) +
          (r / ρ) ^ finrank ℝ Y * ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ)) ∧
      ⨍ y in ball c r, ‖Hh y‖ ^ γ ∂μ ≤
        2 ^ (γ - 1) * ((⨍ y in ball c r, ‖H y‖ ^ γ ∂μ) + ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hH : MemLp H (ENNReal.ofReal γ) (μ.restrict (ball c r)) :=
    (hHh.add hHw).ae_eq (hsplit.mono fun _ h ↦ h.symm)
  have : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hrp : ∀ {g : Y → F}, MemLp g (ENNReal.ofReal γ) (μ.restrict (ball c r)) →
      IntegrableOn (fun x => ‖g x‖ ^ γ) (ball c r) μ := fun hg =>
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hg.aestronglyMeasurable).1 hg
  have hρsub : ball c ρ ⊆ ball c r := ball_subset_ball hρr
  set m := ⨍ y in ball c ρ, Hh y ∂μ
  -- Compare with the constant `m`, then split `H - m = (Hh - m) + Hw`.
  have hA1 := setAverage_norm_sub_setAverage_rpow_le_of_eq_zero (μ := μ) (s := ball c ρ) (f := H)
    (c := m) hγ fun h ↦ setAverage_eq_zero_of_not_completeSpace_and_integrableOn fun h' ↦
      h ⟨h'.1, IntegrableOn.mono_set (hH.integrable (by simpa using hγ)) hρsub⟩
  have hB1 : ⨍ y in ball c ρ, ‖H y - m‖ ^ γ ∂μ ≤
      2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - m‖ ^ γ ∂μ) + ⨍ y in ball c ρ, ‖Hw y‖ ^ γ ∂μ) :=
    setAverage_le_mul_add_of_ae_le ((hrp (hHh.sub (memLp_const m))).mono_set hρsub)
      ((hrp hHw).mono_set hρsub) (ae_of_all _ fun x => by positivity) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hsplit] with x hx
        have htri : ‖H x - m‖ ≤ ‖Hh x - m‖ + ‖Hw x‖ := by
          rw [hx]
          calc ‖Hh x + Hw x - m‖ = ‖(Hh x - m) + Hw x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
          (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
  have hC1 := μ.setAverage_ball_le_div_pow_mul_setAverage_ball (.of_forall fun x => by positivity)
    hρ hρsub (hrp hHw)
  refine ⟨hA1.trans (by gcongr; exact hB1.trans (by gcongr)),
    setAverage_le_mul_add_of_ae_le (hrp hH) (hrp hHw) (ae_of_all _ fun x => by positivity) ?_⟩
  filter_upwards [hsplit] with x hx
  have htri : ‖Hh x‖ ≤ ‖H x‖ + ‖Hw x‖ := by
    rw [hx]
    calc ‖Hh x‖ = ‖(Hh x + Hw x) - Hw x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
    (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ)

end TauCeti
