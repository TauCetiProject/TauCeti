/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A finite numeraire with an infinite expected logarithm

Let `Q` be the uniform law on `(0, 1)`, the null hypothesis, and let `P` be the law with density
`X x = 1 / (x (1 - log x) ^ 2)` with respect to `Q`, the alternative. The likelihood ratio `X` is a
*numeraire* for the null `{Q}`: it is an e-variable, and the integral of `Y / X` for `P` is at most
`P {X ≠ 0 ∧ X ≠ ∞} = 1` for every e-variable `Y`. It is finite everywhere. But its expected
logarithm for `P`, which is the relative entropy of `P` with respect to `Q`, is `∞`.

So the greatest expected logarithm of an e-variable may be infinite although the numeraire is
finite, and then maximizing the expected logarithm does not single out the numeraire: the e-variable
`X / 2` has the same expected logarithm `∞`, but it is not a numeraire, since the integral of
`X / (X / 2)` for `P` is `2`. The bound on ratios distinguishes the two.

The computations use the change of variables `x = exp (1 - u)`, for which `P` is the image of the
law with density `1 / u ^ 2` on `(1, ∞)`, and `log (X x) = u - 1 - 2 log u`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.InfiniteExpectedLog

/-- The null law: the uniform law on `(0, 1)`. -/
noncomputable def nullLaw : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The likelihood ratio `1 / (x (1 - log x) ^ 2)`. -/
noncomputable def ratio (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (x * (1 - Real.log x) ^ 2)⁻¹

/-- The alternative: the law with density `ratio` with respect to the uniform law on `(0, 1)`. -/
noncomputable def alternative : Measure ℝ := nullLaw.withDensity ratio

/-- The definition of the null law. -/
theorem nullLaw_def : nullLaw = volume.restrict (Ioo 0 1) := (rfl)

/-- The definition of the likelihood ratio. -/
theorem ratio_def (x : ℝ) : ratio x = ENNReal.ofReal (x * (1 - Real.log x) ^ 2)⁻¹ := (rfl)

/-- The definition of the alternative. -/
theorem alternative_def : alternative = nullLaw.withDensity ratio := (rfl)

instance : IsProbabilityMeasure nullLaw := ⟨by simp [nullLaw]⟩

@[fun_prop]
theorem measurable_ratio : Measurable ratio := by
  unfold ratio
  fun_prop

/-- The likelihood ratio is finite everywhere. -/
theorem ratio_ne_top (x : ℝ) : ratio x ≠ ∞ := ENNReal.ofReal_ne_top

/-- The likelihood ratio is positive on `(0, 1)`. -/
theorem ratio_ne_zero {x : ℝ} (hx : x ∈ Ioo 0 1) : ratio x ≠ 0 := by
  have hlog := Real.log_neg hx.1 hx.2
  have h : 0 < x * (1 - Real.log x) ^ 2 := mul_pos hx.1 (pow_pos (by linarith) 2)
  exact (ENNReal.ofReal_pos.2 (inv_pos.2 h)).ne'

/-- The likelihood ratio at `x = exp (1 - u)`. -/
private theorem ratio_exp_one_sub (u : ℝ) :
    ratio (Real.exp (1 - u)) = ENNReal.ofReal (Real.exp (1 - u) * u ^ 2)⁻¹ := by
  rw [ratio, Real.log_exp, sub_sub_cancel]

/-- The change of variables `x = exp (1 - u)` in an integral for the alternative. -/
theorem lintegral_alternative (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, F x ∂alternative =
      ∫⁻ u in Ioi 1, ENNReal.ofReal (u ^ 2)⁻¹ * F (Real.exp (1 - u)) := by
  have himage : (fun u ↦ Real.exp (1 - u)) '' Ioi 1 = Ioo 0 1 := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨1 - Real.log x, ?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (sub_neg.2 hu)⟩
    · exact mem_Ioi.2 (by linarith [Real.log_neg hx.1 hx.2])
    · simp [Real.exp_log hx.1]
  have hderiv (u : ℝ) : HasDerivAt (fun u ↦ Real.exp (1 - u)) (-Real.exp (1 - u)) u := by
    simpa using ((hasDerivAt_id u).const_sub 1).exp
  rw [alternative, lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_ratio
      (ae_of_all _ fun x ↦ (ratio_ne_top x).lt_top), nullLaw, ← himage,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) fun u _ v _ h ↦ by simpa using h]
  refine lintegral_congr fun u ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, ratio_exp_one_sub, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_neg, abs_of_pos (Real.exp_pos _), mul_inv, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

instance : IsProbabilityMeasure alternative := by
  constructor
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_alternative]
  simpa [setLIntegral_congr Ioi_ae_eq_Ici] using
    lintegral_Ici_ofReal_inv_pow_succ one_ne_zero one_pos

/-! ### The likelihood ratio is a numeraire -/

/-- The likelihood ratio is an e-variable for the null `{nullLaw}`. -/
theorem isEVar_ratio : IsEVar ratio {nullLaw} := by
  refine isEVar_singleton_iff.2 ⟨measurable_ratio, ?_⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← alternative_def, measure_univ]

/-- The integral of `Y / ratio` for the alternative is the integral of `Y` for the null law. -/
theorem lintegral_div_ratio (Y : ℝ → ℝ≥0∞) :
    ∫⁻ x, Y x / ratio x ∂alternative = ∫⁻ x, Y x ∂nullLaw := by
  rw [alternative, lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_ratio
    (ae_of_all _ fun x ↦ (ratio_ne_top x).lt_top), nullLaw_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  exact ENNReal.mul_div_cancel (ratio_ne_zero hx) (ratio_ne_top x)

/-- The likelihood ratio is positive and finite almost everywhere for the alternative. -/
theorem ae_ratio_ne : ∀ᵐ x ∂alternative, ratio x ≠ 0 ∧ ratio x ≠ ∞ := by
  rw [alternative_def]
  exact (ae_withDensity_iff measurable_ratio).2 (ae_of_all _ fun x hx ↦ ⟨hx, ratio_ne_top x⟩)

/-- The likelihood ratio is a numeraire for the null `{nullLaw}`: the integral of `Y / ratio` for
the alternative is at most `alternative {ratio ≠ 0 ∧ ratio ≠ ∞}` for every e-variable `Y`. -/
theorem lintegral_div_ratio_le {Y : ℝ → ℝ≥0∞} (hY : IsEVar Y {nullLaw}) :
    ∫⁻ x, Y x / ratio x ∂alternative ≤ alternative {x | ratio x ≠ 0 ∧ ratio x ≠ ∞} := by
  rw [lintegral_div_ratio, measure_congr (Filter.eventuallyEqSet_univ.2 ae_ratio_ne),
    measure_univ]
  exact hY.lintegral_le_one (mem_singleton _)

/-! ### Its expected logarithm is infinite -/

/-- The logarithm of a positive multiple of the likelihood ratio, in the variable `u` for which
`x = exp (1 - u)`. -/
private theorem log_mul_ratio_exp_one_sub {c u : ℝ} (hc : 0 < c) (hu : u ≠ 0) :
    ENNReal.log (ENNReal.ofReal c * ratio (Real.exp (1 - u))) =
      ((u - 1 - 2 * Real.log u + Real.log c : ℝ) : EReal) := by
  have hpos : 0 < (Real.exp (1 - u) * u ^ 2)⁻¹ := by positivity
  rw [ratio_exp_one_sub, ← ENNReal.ofReal_mul hc.le, ENNReal.log_ofReal_of_pos (mul_pos hc hpos),
    EReal.coe_eq_coe_iff, Real.log_mul hc.ne' hpos.ne', Real.log_inv,
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow]
  push_cast
  ring

/-- A lower bound for the logarithm of a multiple of the likelihood ratio, in the variable `u` for
which `x = exp (1 - u)`. -/
private theorem le_log_mul_ratio {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ((u / 2 - (2 * Real.log 4 - 1 - Real.log c) : ℝ) : EReal) ≤
      ENNReal.log (ENNReal.ofReal c * ratio (Real.exp (1 - u))) := by
  rw [log_mul_ratio_exp_one_sub hc hu.ne', EReal.coe_le_coe_iff]
  have h := Real.log_le_sub_one_of_pos (show 0 < u / 4 by positivity)
  rw [Real.log_div hu.ne' (by norm_num)] at h
  linarith

/-- The expected logarithm of every positive multiple of the likelihood ratio is infinite for the
alternative. -/
theorem erealIntegral_log_mul_ratio {c : ℝ} (hc : 0 < c) :
    erealIntegral alternative (fun x ↦ ENNReal.log (ENNReal.ofReal c * ratio x)) = ⊤ := by
  set K := 2 * Real.log 4 - 1 - Real.log c
  rw [erealIntegral_eq_top_iff, lintegral_alternative, lintegral_alternative]
  have hmass : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ 2)⁻¹ = 1 := by
    simpa using (lintegral_alternative fun _ ↦ 1).symm
  have hconst : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ 2)⁻¹ * ENNReal.ofReal K ≠ ∞ := by
    simp [lintegral_mul_const _ (show Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ 2)⁻¹ by fun_prop),
      hmass]
  constructor
  · -- For the law with density `1 / u ^ 2`, the integral of `u / 2` is infinite, and it is at most
    -- the sum of the integral of the positive part and of the constant `K`.
    have h : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (1 / 2 * u⁻¹) = ∞ :=
      (setLIntegral_congr Ioi_ae_eq_Ici).trans (lintegral_Ici_ofReal_mul_inv_eq_top one_half_pos 1)
    refine (ENNReal.add_eq_top.1 (top_unique (h.symm.trans_le ?_))).resolve_right hconst
    rw [← lintegral_add_right _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have : 0 < u := one_pos.trans hu
    rw [← mul_add, show 1 / 2 * u⁻¹ = (u ^ 2)⁻¹ * (u / 2 - K + K) by field_simp; ring,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine ENNReal.ofReal_add_le.trans ?_
    gcongr
    rw [← EReal.real_coe_toENNReal (u / 2 - K)]
    exact EReal.toENNReal_le_toENNReal (le_log_mul_ratio hc this)
  · refine ne_top_of_le_ne_top hconst (setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_)
    have : (0 : ℝ) < u := one_pos.trans hu
    gcongr
    rw [← EReal.real_coe_toENNReal K]
    refine EReal.toENNReal_le_toENNReal ?_
    refine (EReal.neg_le_neg_iff.2 (le_log_mul_ratio hc this)).trans ?_
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith

/-- The expected logarithm of the likelihood ratio, which is a numeraire and is finite everywhere,
is infinite. -/
theorem erealIntegral_log_ratio :
    erealIntegral alternative (fun x ↦ ENNReal.log (ratio x)) = ⊤ := by
  simpa using erealIntegral_log_mul_ratio one_pos

/-- The relative entropy of the alternative with respect to the null law is infinite. -/
theorem klDiv_alternative_nullLaw : klDiv alternative nullLaw = ∞ := by
  refine klDiv_of_not_integrable fun h ↦ ?_
  have hrn : ∀ᵐ x ∂alternative, alternative.rnDeriv nullLaw x = ratio x := by
    rw [alternative_def]
    exact (withDensity_absolutelyContinuous nullLaw ratio).ae_le
      (nullLaw.rnDeriv_withDensity measurable_ratio)
  have hlog : (fun x ↦ ((llr alternative nullLaw x : ℝ) : EReal)) =ᵐ[alternative]
      fun x ↦ ENNReal.log (ratio x) := by
    filter_upwards [hrn, ae_ratio_ne] with x hx hne
    simp only [llr_def, hx, ENNReal.log_pos_real hne.1 hne.2]
  have htop := erealIntegral_congr_ae hlog
  rw [erealIntegral_coe h, erealIntegral_log_ratio] at htop
  exact EReal.coe_ne_top _ htop

/-- The greatest expected logarithm of an e-variable for `{nullLaw}` is infinite. -/
theorem iSup_erealIntegral_log_eq_top :
    ⨆ (X : ℝ → ℝ≥0∞) (_ : IsEVar X {nullLaw}),
      erealIntegral alternative (fun x ↦ ENNReal.log (X x)) = ⊤ :=
  top_unique (erealIntegral_log_ratio.symm.trans_le (le_iSup₂_of_le ratio isEVar_ratio le_rfl))

/-! ### Another maximizer, which is not a numeraire -/

/-- Half of the likelihood ratio is an e-variable for `{nullLaw}`. -/
theorem isEVar_ratio_div_two : IsEVar (fun x ↦ ratio x / 2) {nullLaw} :=
  isEVar_ratio.mono (by fun_prop) fun _ ↦ ENNReal.half_le_self

/-- The expected logarithm of half of the likelihood ratio is infinite too, so it is the greatest
expected logarithm of an e-variable. -/
theorem erealIntegral_log_ratio_div_two :
    erealIntegral alternative (fun x ↦ ENNReal.log (ratio x / 2)) = ⊤ := by
  simpa [ENNReal.ofReal_inv_of_pos, div_eq_mul_inv, mul_comm] using
    erealIntegral_log_mul_ratio (c := 2⁻¹) (by norm_num)

/-- Half of the likelihood ratio is not a numeraire for `{nullLaw}`. -/
theorem not_forall_lintegral_div_ratio_div_two_le :
    ¬ ∀ Y, IsEVar Y {nullLaw} → ∫⁻ x, Y x / (ratio x / 2) ∂alternative ≤
      alternative {x | ratio x / 2 ≠ 0 ∧ ratio x / 2 ≠ ∞} := by
  intro h
  have h2 : ∫⁻ x, ratio x / (ratio x / 2) ∂alternative = 2 := by
    have hae : ∀ᵐ x ∂alternative, ratio x / (ratio x / 2) = 2 :=
      ae_ratio_ne.mono fun x hx ↦ ENNReal.div_div_cancel hx.1 hx.2
    simp [lintegral_congr_ae hae]
  have := (h ratio isEVar_ratio).trans prob_le_one
  rw [h2] at this
  exact absurd this (by norm_num)

end TauCeti.Examples.InfiniteExpectedLog
