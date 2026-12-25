/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.Probability.Independence.Symmetrization

/-!
# Fractional absolute moments from characteristic functions

For a finite real measure and `0 < q < 2`, the absolute moment of order `q` is determined by
the power-weighted integral of the difference between its total mass and the real part of its
characteristic function. The extended-real identity applies even when the moment is infinite;
it yields an exact integrability criterion and, in the finite case, a real integral formula.
These identities allow fractional moments to be computed directly from characteristic
functions without first finding a density.

In particular, the behaviour of the characteristic function at the origin decides which moments are
finite: if `μ(ℝ) - Re (charFun μ t) = O(|t| ^ α)` as `t → 0`, then every absolute moment of order
less than `α` is finite. If moreover `α > 1` and `charFun μ t - μ(ℝ) = O(|t| ^ α)`, then
`∫ x ∂μ = 0`.

The identities also give bounds that are uniform over families of measures: if the total mass minus
the real part of the characteristic function is at most `C t ^ p` on `(0, 1]`, then the moments
of order `0 < q < min p 2` are bounded in terms of `C`, `p`, `q` and the mass
(`TauCeti.lintegral_ofReal_abs_rpow_le_of_sub_re_charFun_le`). A similar bound on the modulus of the
characteristic function, which ignores translations, suffices when the measure gives mass bounded
below to a fixed interval `[-r, r]`
(`TauCeti.measure_mul_lintegral_rpow_eNorm_le_of_sq_sub_sq_norm_charFun_le`).

The normalization follows `TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos`, with the
characteristic kernel `exp (i t x)` rather than a Fourier kernel containing `2π`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace TauCeti

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ}

/-- Tonelli's identity for fractional absolute moments, allowing an infinite moment on either
side. The coefficient is strictly positive for `0 < q < 2`. -/
theorem lintegral_rpow_mul_sub_re_charFun (hq : 0 < q) (hq2 : q < 2) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ (-(q + 1)) * (μ.real univ - (charFun μ t).re)) =
      ENNReal.ofReal (π / (2 * Gamma (q + 1) * sin (π * q / 2))) *
        ∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂μ := by
  have hnonneg (t x : ℝ) : 0 ≤ 1 - cos (t * x) := sub_nonneg.mpr (cos_le_one _)
  have hinner (t : ℝ) (ht : 0 < t) :
      ∫⁻ x, ENNReal.ofReal (t ^ (-(q + 1)) * (1 - cos (t * x))) ∂μ =
        ENNReal.ofReal (t ^ (-(q + 1)) * (μ.real univ - (charFun μ t).re)) := by
    have hcos : Integrable (fun x : ℝ ↦ cos (t * x)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun x ↦ by simpa using abs_cos_le_one (t * x))
    have hint : Integrable (fun x : ℝ ↦ t ^ (-(q + 1)) * (1 - cos (t * x))) μ :=
      ((integrable_const (1 : ℝ)).sub hcos).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg (rpow_nonneg ht.le _) (hnonneg t x)),
      integral_const_mul, integral_sub (integrable_const _) hcos,
      integral_const, smul_eq_mul, mul_one, integral_cos_mul_eq_re_charFun t]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ENNReal.ofReal (t ^ (-(q + 1)) * (1 - cos (t * x))) ∂μ := by
      exact lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hinner t ht).symm)
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-(q + 1)) * (1 - cos (t * x)))) ∂μ :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, ENNReal.ofReal (|x| ^ q *
        (π / (2 * Gamma (q + 1) * sin (π * q / 2)))) ∂μ := by
      congr 1
      ext x
      simp_rw [mul_comm _ x]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_rpow_neg_mul_one_sub_cos hq hq2)]
      · exact congrArg ENNReal.ofReal (integral_Ioi_rpow_neg_mul_one_sub_cos hq hq2 x)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (rpow_nonneg ht.le _) (hnonneg x t)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]
      rw [lintegral_mul_const _ (by fun_prop)]
      exact mul_comm _ _

/-- A finite real measure has a fractional absolute moment exactly when the corresponding
power-weighted characteristic-function difference is integrable on the positive half-line. -/
theorem integrable_abs_rpow_iff_integrableOn_sub_re_charFun (hq : 0 < q) (hq2 : q < 2) :
    Integrable (fun x : ℝ ↦ |x| ^ q) μ ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-(q + 1)) *
        (μ.real univ - (charFun μ t).re)) (Ioi 0) := by
  have hc : 0 < π / (2 * Gamma (q + 1) * sin (π * q / 2)) :=
    div_pos pi_pos (mul_pos (mul_pos (by norm_num) (Gamma_pos_of_pos (by linarith)))
      (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])))
  have hn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ t ^ (-(q + 1)) * (μ.real univ - (charFun μ t).re) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg ht.le _)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_charFun_le _)))
  simp only [IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal (ae_of_all μ fun x ↦
    rpow_nonneg (abs_nonneg x) q), hasFiniteIntegral_iff_ofReal hn]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ q) μ := by fun_prop
  have hf : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(q + 1)) *
      (μ.real univ - (charFun μ t).re)) (volume.restrict (Ioi 0)) := by fun_prop
  simp only [hm, hf, true_and, lintegral_rpow_mul_sub_re_charFun hq hq2]
  simp only [ENNReal.mul_lt_top_iff, ENNReal.ofReal_lt_top, (ENNReal.ofReal_pos.mpr hc).ne',
    true_and, false_or]
  exact ⟨Or.inl, fun h ↦ h.elim id (fun hz ↦ by simp [hz])⟩

/-- The power-weighted integral of a finite measure's characteristic-function difference is
its fractional absolute moment times the cosine-kernel constant. -/
theorem integral_rpow_mul_sub_re_charFun (hq : 0 < q) (hq2 : q < 2)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ q) μ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(q + 1)) * (μ.real univ - (charFun μ t).re) =
      (π / (2 * Gamma (q + 1) * sin (π * q / 2))) * ∫ x, |x| ^ q ∂μ := by
  have hn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ t ^ (-(q + 1)) * (μ.real univ - (charFun μ t).re) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg ht.le _)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_charFun_le _)))
  have hc : 0 ≤ π / (2 * Gamma (q + 1) * sin (π * q / 2)) :=
    (div_pos pi_pos (mul_pos (mul_pos (by norm_num) (Gamma_pos_of_pos (by linarith)))
      (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])))).le
  have hm : 0 ≤ ∫ x, |x| ^ q ∂μ := integral_nonneg fun x ↦ rpow_nonneg (abs_nonneg x) q
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn) (mul_nonneg hc hm)).mp
  rw [ofReal_integral_eq_lintegral_ofReal
      ((integrable_abs_rpow_iff_integrableOn_sub_re_charFun hq hq2).mp hint) hn,
    ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all μ fun x ↦ rpow_nonneg (abs_nonneg x) q)]
  exact lintegral_rpow_mul_sub_re_charFun hq hq2

/-- If `μ(ℝ) - Re (charFun μ t) = O(|t| ^ α)` as `t → 0`, then the finite measure `μ` has absolute
moments of every order `0 ≤ q < α`. The moment of order `α` itself can be infinite, as for a Cauchy
law and `α = 1`. -/
theorem integrable_abs_rpow_of_isBigO_sub_re_charFun {α : ℝ} (hq : 0 ≤ q) (hqα : q < α)
    (h : (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝 0] fun t ↦ |t| ^ α) :
    Integrable (fun x : ℝ ↦ |x| ^ q) μ := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases lt_or_ge 2 α with hα | hα
  · -- For `α > 2` the hypothesis says that `μ` is carried by the origin.
    refine (integrable_zero _ _ _).congr ((ae_eq_zero_of_isBigO_sub_re_charFun hα h).mono
      fun x hx ↦ ?_)
    simp [hx, hq.ne']
  refine (integrable_abs_rpow_iff_integrableOn_sub_re_charFun hq (hqα.trans_le hα)).2 ?_
  -- The integral converges at `0` by hypothesis, and at `∞` since `charFun μ` is bounded.
  have hbdd : (fun t ↦ μ.real univ - (charFun μ t).re) =O[atTop] fun t ↦ t ^ (-0 : ℝ) := by
    refine .of_bound (2 * μ.real univ) (.of_forall fun t ↦ ?_)
    have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_charFun_le (μ := μ) t))
    rw [neg_zero, rpow_zero, norm_one, mul_one, norm_of_nonneg (by linarith)]
    linarith
  have h0 : (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝[>] 0] fun t ↦ t ^ (-(-α)) := by
    refine (h.mono nhdsWithin_le_nhds).congr' .rfl ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_of_pos ht, neg_neg]
  have hcont : Continuous fun t ↦ μ.real univ - (charFun μ t).re := by fun_prop
  simpa only [neg_add'] using mellin_convergent_of_isBigO_scalar (s := -q)
    (hcont.locallyIntegrable.locallyIntegrableOn _) hbdd (neg_neg_of_pos hq) h0
    (neg_lt_neg hqα)

/-- If `μ(ℝ) - Re (charFun μ t) = O(|t| ^ α)` as `t → 0` with `α > 1`, then the finite measure `μ`
has a first moment. -/
theorem integrable_id_of_isBigO_sub_re_charFun {α : ℝ} (hα : 1 < α)
    (h : (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝 0] fun t ↦ |t| ^ α) : Integrable id μ :=
  (integrable_norm_iff aestronglyMeasurable_id).1
    (by simpa using integrable_abs_rpow_of_isBigO_sub_re_charFun zero_le_one hα h)

/-- If `charFun μ t - μ(ℝ) = O(|t| ^ α)` as `t → 0` with `α > 1`, then the finite measure `μ` has
first moment `0`. The exponent `1` is not enough: `charFun (dirac 1) t - 1 = O(|t|)`. -/
theorem integral_id_eq_zero_of_isBigO_charFun_sub {α : ℝ} (hα : 1 < α)
    (h : (fun t ↦ charFun μ t - μ.real univ) =O[𝓝 0] fun t ↦ |t| ^ α) : ∫ x, x ∂μ = 0 := by
  have ho : (fun t : ℝ ↦ |t| ^ α) =o[𝓝 0] fun t ↦ t := by
    refine .of_abs_right ?_
    simpa using isLittleO_norm_rpow_norm_rpow_nhds_zero (E := ℝ) hα (by linarith)
  have h0 : HasDerivAt (charFun μ) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa [charFun_zero] using h.trans_isLittleO ho
  have hint := integrable_id_of_isBigO_sub_re_charFun hα h.sub_re_charFun
  simpa using (hasDerivAt_charFun_zero hint).unique h0

/-- **Fractional moments from a power bound at the origin.** If `μ` is a finite measure on `ℝ` with
`μ(ℝ) - Re (charFun μ t) ≤ C t ^ p` for `0 < t ≤ 1`, then for `0 < q < 2` with `q < p` its absolute
moment of order `q` is at most a constant, depending on `q` alone, times
`C / (p - q) + 2 μ(ℝ) / q`. The bound is the same for all measures with the same `C`, `p` and total
mass. -/
theorem lintegral_ofReal_abs_rpow_le_of_sub_re_charFun_le {p C : ℝ} (hq : 0 < q) (hq2 : q < 2)
    (hqp : q < p) (h : ∀ t ∈ Ioc (0 : ℝ) 1, μ.real univ - (charFun μ t).re ≤ C * t ^ p) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂μ ≤
      ENNReal.ofReal (2 * Gamma (q + 1) * sin (π * q / 2) / π *
        (C / (p - q) + 2 * μ.real univ / q)) := by
  have hsin : 0 < sin (π * q / 2) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hC : 0 ≤ C := by
    simpa using (sub_nonneg.2 ((Complex.re_le_norm _).trans (norm_charFun_le _))).trans
      (h 1 (by simp))
  -- Near `0` use the hypothesis, and on `(1, ∞)` the bound `μ(ℝ) - Re (charFun μ t) ≤ 2 μ(ℝ)`.
  have hnear := setLIntegral_Ioc_ofReal_rpow_mul_le (s := -(q + 1)) (by linarith) h
  have hfar := setLIntegral_Ioi_ofReal_rpow_mul_le (s := -(q + 1)) (p := 0)
    (C := 2 * μ.real univ) (f := fun t ↦ μ.real univ - (charFun μ t).re) (by linarith) one_pos
    fun t _ ↦ by
      rw [rpow_zero, mul_one]
      linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (norm_charFun_le (μ := μ) t))]
  rw [one_rpow, show -(q + 1) + p + 1 = p - q by ring, mul_one_div] at hnear
  rw [one_rpow, show -(q + 1) + 0 + 1 = -q by ring, neg_div_neg_eq, mul_one_div] at hfar
  have hsum := add_le_add hnear hfar
  rw [← lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_rpow_mul_sub_re_charFun hq hq2,
    ← ENNReal.ofReal_add (div_nonneg hC (by linarith)) (by positivity)] at hsum
  calc
    _ = ENNReal.ofReal (2 * Gamma (q + 1) * sin (π * q / 2) / π) *
        (ENNReal.ofReal (π / (2 * Gamma (q + 1) * sin (π * q / 2))) *
          ∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂μ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ pi_ne_zero,
        div_self (by positivity), ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      gcongr

/-- **Fractional moments from the modulus of the characteristic function.** If `μ` is a finite
measure on `ℝ` with `μ(ℝ)² - ‖charFun μ t‖² ≤ C t ^ p` for `0 < t ≤ 1`, then, for `0 < q < 2` with
`q < p`, its absolute moment of order `q`, multiplied by the mass of `{|x| ≤ r}`, is bounded in
terms of `C`, `p`, `q`, `r` and `μ(ℝ)` alone. The modulus does not see translations of `μ`; the mass
of `{|x| ≤ r}` does. If that mass is `0`, the bound says nothing. -/
theorem measure_mul_lintegral_rpow_eNorm_le_of_sq_sub_sq_norm_charFun_le {p C : ℝ}
    (hq : 0 < q) (hq2 : q < 2) (hqp : q < p)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, μ.real univ ^ 2 - ‖charFun μ t‖ ^ 2 ≤ C * t ^ p) (r : ℝ≥0∞) :
    μ {x | ‖x‖ₑ ≤ r} * ∫⁻ x, ‖x‖ₑ ^ q ∂μ ≤
      2 ^ (max q 1 - 1) * (ENNReal.ofReal (2 * Gamma (q + 1) * sin (π * q / 2) / π *
        (C / (p - q) + 2 * μ.real univ ^ 2 / q)) + μ {x | ‖x‖ₑ ≤ r} * μ univ * r ^ q) := by
  have hmass : ((μ.prod μ).map fun z ↦ z.1 - z.2).real univ = μ.real univ ^ 2 := by
    rw [map_measureReal_apply measurable_sub .univ, preimage_univ, ← univ_prod_univ,
      measureReal_prod_prod, sq]
  have hσ := lintegral_ofReal_abs_rpow_le_of_sub_re_charFun_le
    (μ := (μ.prod μ).map fun z ↦ z.1 - z.2) (C := C) hq hq2 hqp fun t ht ↦ by
      rw [Measure.charFun_map_sub_prod_self, hmass]
      exact_mod_cast h t ht
  rw [hmass, lintegral_map (by fun_prop) measurable_sub] at hσ
  have hsymm := (aestronglyMeasurable_id (μ := μ)).measure_mul_lintegral_rpow_eNorm_le_prod
    (μ := μ) id hq.le r
  simp only [id] at hsymm
  refine hsymm.trans ?_
  gcongr
  refine (lintegral_congr fun z ↦ ?_).trans_le hσ
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, norm_eq_abs]

end TauCeti
