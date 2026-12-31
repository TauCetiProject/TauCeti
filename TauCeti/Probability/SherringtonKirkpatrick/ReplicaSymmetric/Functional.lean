/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SherringtonKirkpatrick.ReplicaSymmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Prod.Nonneg
import TauCeti.MeasureTheory.Integral.Tanh
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.ScaleDerivative

/-!
# The replica-symmetric functional of the Sherrington–Kirkpatrick model

Let `β` be the inverse temperature of the Sherrington–Kirkpatrick model and `κ` the law of its
external field. The replica-symmetric functional is

`rsFunctional β κ q = log 2 + E log cosh (β z √q + h) + β² (1 - q)² / 4`,

where `z` is a standard Gaussian variable and `h` is independent of `z` with law `κ`. Its critical
points in `(0, 1)` are, for `β ≠ 0`, the solutions of the replica-symmetric equation
`q = E tanh² (β z √q + h)`, and at high temperature its value at the solution is the limit of the
free energy per spin.

The results on the derivative and the minimiser assume `E |h| < ∞`, and that `κ` is a probability
measure; `β` may have either sign, and `q` ranges over all real numbers. For `β ≠ 0` the functional
is strictly decreasing up to `rsOverlap β κ` and strictly increasing from there on, so
`rsOverlap β κ` is its only minimiser. If there is no field and `|β| > 1`, then `0` also solves the
equation, but it does not minimise the functional.

The moment assumption cannot be dropped there. If `E |h| = ∞`, then `E log cosh (β z √q + h) = ∞`;
the Bochner integral in the definition then has the value `0`, and for `β ≠ 0` the functional is
minimal at `q = 1`, which never solves the equation. It is still continuous, and strictly decreasing
up to `rsOverlap β κ`.

## Main definitions

* `TauCeti.SherringtonKirkpatrick.rsFunctional β κ q`: the replica-symmetric functional.

## Main results

* `TauCeti.SherringtonKirkpatrick.rsFunctional_of_not_integrable`: the value if `E |h| = ∞`.
* `TauCeti.SherringtonKirkpatrick.continuous_rsFunctional`: the functional is continuous, for every
  finite `κ`.
* `TauCeti.SherringtonKirkpatrick.hasDerivAt_rsFunctional`: for `q > 0` the derivative in `q` is
  `β² / 2 * (q - rsMap β κ q)`.
* `TauCeti.SherringtonKirkpatrick.strictAntiOn_rsFunctional`,
  `TauCeti.SherringtonKirkpatrick.strictMonoOn_rsFunctional`: monotonicity on the two sides of
  `rsOverlap β κ`.
* `TauCeti.SherringtonKirkpatrick.isMinOn_rsFunctional_iff`: for `β ≠ 0`, `rsOverlap β κ` is the
  only minimiser, on `[0, 1]` or on any other set that contains it.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic Examples*, Springer, 2011,
  (1.73) and Section 1.3.

The proof follows LML (<https://github.com/anhhuyalex/LML> at commit
fcfd23b5eee87aeff718481513e4153601193088, Apache 2.0), file
`LeanMachineLearning/SpinGlasses/Talagrand/GuerraReplicaSymmetric/SKFixedPointRS.lean`
(`hasDerivAt_rsFunctional`), which treats a constant field.
-/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.SherringtonKirkpatrick

/-- The replica-symmetric functional `log 2 + E log cosh (β z √q + h) + β² (1 - q)² / 4`, where `z`
is a standard Gaussian variable and the field `h` has law `κ`, independently of `z`. -/
def rsFunctional (β : ℝ) (κ : Measure ℝ) (q : ℝ) : ℝ :=
  log 2 + ∫ h, ∫ z, log (cosh (β * z * √q + h)) ∂gaussianReal 0 1 ∂κ + β ^ 2 / 4 * (1 - q) ^ 2

variable {β q : ℝ} {κ : Measure ℝ}

theorem rsFunctional_def (β : ℝ) (κ : Measure ℝ) (q : ℝ) :
    rsFunctional β κ q =
      log 2 + ∫ h, ∫ z, log (cosh (β * z * √q + h)) ∂gaussianReal 0 1 ∂κ +
        β ^ 2 / 4 * (1 - q) ^ 2 :=
  (rfl)

/-- For `q ≤ 0` the Gaussian variable drops out. -/
theorem rsFunctional_of_nonpos (hq : q ≤ 0) :
    rsFunctional β κ q = log 2 + ∫ h, log (cosh h) ∂κ + β ^ 2 / 4 * (1 - q) ^ 2 := by
  simp [rsFunctional_def, sqrt_eq_zero_of_nonpos hq]

/-- At infinite temperature the functional does not depend on `q`. -/
@[simp]
theorem rsFunctional_zero_left : rsFunctional 0 κ q = log 2 + ∫ h, log (cosh h) ∂κ := by
  simp [rsFunctional_def]

/-- Without external field, `rsFunctional` contains a single Gaussian average. -/
theorem rsFunctional_dirac_zero (β q : ℝ) :
    rsFunctional β (.dirac 0) q =
      log 2 + ∫ z, log (cosh (β * z * √q)) ∂gaussianReal 0 1 + β ^ 2 / 4 * (1 - q) ^ 2 := by
  simp [rsFunctional_def]

/-- `rsFunctional` with one integral over the pair of the field and the Gaussian variable. -/
theorem rsFunctional_eq_integral_prod (β : ℝ) (κ : Measure ℝ) (q : ℝ) :
    rsFunctional β κ q =
      log 2 + ∫ p, log (cosh (β * p.2 * √q + p.1)) ∂κ.prod (gaussianReal 0 1) +
        β ^ 2 / 4 * (1 - q) ^ 2 := by
  have hz : Integrable (fun z : ℝ ↦ β * z * √q) (gaussianReal 0 1) := by
    simpa using ((integrable_pow_gaussianReal 0 1 1).const_mul β).mul_const √q
  have hm : Measurable fun p : ℝ × ℝ ↦ log (cosh (β * p.2 * √q + p.1)) := by fun_prop
  rw [rsFunctional_def, integral_prod_of_nonneg hm.aestronglyMeasurable
    (.of_forall fun _ ↦ log_nonneg (one_le_cosh _))
    (.of_forall fun x ↦ (hz.add (integrable_const x)).log_cosh)]

section IsFiniteMeasure

variable [IsFiniteMeasure κ]

/-- The Gaussian average in `rsFunctional`, as a function of the standard deviation `w = β √q`. -/
private theorem hasDerivAt_integral_log_cosh (hκ : Integrable id κ) (w : ℝ) :
    HasDerivAt (fun w ↦ ∫ p, log (cosh (p.1 + w * p.2)) ∂κ.prod (gaussianReal 0 1))
      (w * ∫ p, 1 / cosh (p.1 + w * p.2) ^ 2 ∂κ.prod (gaussianReal 0 1)) w :=
  Probability.hasDerivAt_integral_comp_add_mul_gaussianReal (X := id) (C := 1)
    hasDerivAt_log_cosh hasDerivAt_tanh
    (fun y ↦ by
      rw [← one_sub_tanh_sq, norm_of_nonneg (by linarith [tanh_sq_lt_one y])]
      linarith [sq_nonneg (tanh y)])
    aemeasurable_id hκ.log_cosh
    (.of_bound (continuous_tanh.comp_aestronglyMeasurable hκ.aestronglyMeasurable) 1
      (.of_forall fun h ↦ (abs_tanh_lt_one h).le)) w

/-- `rsFunctional` in terms of the standard deviation `β √q`. -/
private theorem rsFunctional_eq_comp (β : ℝ) (κ : Measure ℝ) (q : ℝ) :
    rsFunctional β κ q =
      log 2 + ∫ p, log (cosh (p.1 + β * √q * p.2)) ∂κ.prod (gaussianReal 0 1) +
        β ^ 2 / 4 * (1 - q) ^ 2 := by
  have (p : ℝ × ℝ) : p.1 + β * √q * p.2 = β * p.2 * √q + p.1 := by ring
  simp only [rsFunctional_eq_integral_prod, this]

/-- If `E |h| = ∞`, then `log cosh (β z √q + h)` is not integrable, so its Bochner integral has the
value `0` and only the elementary terms of `rsFunctional` remain. -/
theorem rsFunctional_of_not_integrable (hκ : ¬Integrable id κ) (β q : ℝ) :
    rsFunctional β κ q = log 2 + β ^ 2 / 4 * (1 - q) ^ 2 := by
  rw [rsFunctional_eq_comp, integral_undef fun h ↦ hκ ?_, add_zero]
  have hz : Integrable (fun p : ℝ × ℝ ↦ β * √q * p.2) (κ.prod (gaussianReal 0 1)) := by
    simpa using ((integrable_pow_gaussianReal 0 1 1).const_mul (β * √q)).comp_snd κ
  have hsum := (integrable_log_cosh_iff (by fun_prop)).1 h
  refine (Integrable.comp_fst_iff (ν := gaussianReal 0 1) (IsProbabilityMeasure.ne_zero _)).1 ?_
  exact (hsum.sub hz).congr (.of_forall fun p ↦ by simp)

/-- The replica-symmetric functional is continuous on `ℝ`. No moment of `κ` is assumed; see
`rsFunctional_of_not_integrable`. -/
theorem continuous_rsFunctional (β : ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ] :
    Continuous (rsFunctional β κ) := by
  by_cases hκ : Integrable id κ
  · have hcont := continuous_iff_continuousAt.2 fun w ↦
      (hasDerivAt_integral_log_cosh hκ w).continuousAt
    rw [funext (rsFunctional_eq_comp β κ)]
    exact (continuous_const.add (hcont.comp (continuous_const.mul continuous_sqrt))).add
      (by fun_prop)
  · rw [funext (rsFunctional_of_not_integrable hκ β)]
    fun_prop

end IsFiniteMeasure

variable [IsProbabilityMeasure κ]

/-- **Derivative of the replica-symmetric functional**, for `E |h| < ∞` and `q > 0`. If `β ≠ 0`, it
vanishes exactly at the solutions of the replica-symmetric equation `q = rsMap β κ q`. -/
theorem hasDerivAt_rsFunctional (β : ℝ) (hκ : Integrable id κ) (hq : 0 < q) :
    HasDerivAt (rsFunctional β κ) (β ^ 2 / 2 * (q - rsMap β κ q)) q := by
  have hsqrt : √q ≠ 0 := (sqrt_pos.2 hq).ne'
  have hw : HasDerivAt (fun q ↦ β * √q) (β * (1 / (2 * √q))) q :=
    (hasDerivAt_sqrt hq.ne').const_mul β
  have hsq : HasDerivAt (fun q ↦ β ^ 2 / 4 * (1 - q) ^ 2) (β ^ 2 / 4 * (2 * (1 - q) * -1)) q := by
    simpa using (((hasDerivAt_id q).const_sub 1).pow 2).const_mul (β ^ 2 / 4)
  have hI : ∫ p, 1 / cosh (p.1 + β * √q * p.2) ^ 2 ∂κ.prod (gaussianReal 0 1) =
      1 - rsMap β κ q := by
    have (p : ℝ × ℝ) : p.1 + β * √q * p.2 = β * p.2 * √q + p.1 := by ring
    simp only [← one_sub_tanh_sq]
    rw [integral_sub (integrable_const 1) (AEMeasurable.integrable_tanh_pow (by fun_prop) 2),
      rsMap_eq_integral_prod]
    simp [this]
  rw [funext (rsFunctional_eq_comp β κ)]
  refine ((((hasDerivAt_integral_log_cosh hκ _).comp q hw).const_add (log 2)).add
    hsq).congr_deriv ?_
  rw [hI]
  field_simp
  ring

/-- For `β ≠ 0` the replica-symmetric functional is strictly decreasing up to the replica-symmetric
overlap. No moment of `κ` is assumed. -/
theorem strictAntiOn_rsFunctional (hβ : β ≠ 0) :
    StrictAntiOn (rsFunctional β κ) (Iic (rsOverlap β κ)) := by
  obtain ⟨hr, hr₁⟩ := rsOverlap_mem_Ico β κ
  by_cases hκ : Integrable id κ
  swap
  · intro x _ y hy hxy
    rw [mem_Iic] at hy
    rw [rsFunctional_of_not_integrable hκ, rsFunctional_of_not_integrable hκ]
    gcongr
    linarith
  rw [← Iic_union_Icc_eq_Iic hr]
  refine StrictAntiOn.union (c := 0) (fun x hx y hy hxy ↦ ?_) ?_ isGreatest_Iic (isLeast_Icc hr)
  · rw [mem_Iic] at hx hy
    rw [rsFunctional_of_nonpos hx, rsFunctional_of_nonpos hy]
    gcongr
    linarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_rsFunctional β κ).continuousOn
      fun q hq ↦ ?_
    rw [interior_Icc] at hq
    rw [(hasDerivAt_rsFunctional β hκ hq.1).deriv]
    exact mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.2 (self_lt_rsMap_iff.2 ⟨hq.2, fun h ↦ absurd h hq.1.ne'⟩))

/-- For `β ≠ 0` and `E |h| < ∞` the replica-symmetric functional is strictly increasing from the
replica-symmetric overlap on. -/
theorem strictMonoOn_rsFunctional (hβ : β ≠ 0) (hκ : Integrable id κ) :
    StrictMonoOn (rsFunctional β κ) (Ici (rsOverlap β κ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_rsFunctional β κ).continuousOn
    fun q hq ↦ ?_
  rw [interior_Ici] at hq
  rw [(hasDerivAt_rsFunctional β hκ ((rsOverlap_mem_Ico β κ).1.trans_lt hq)).deriv]
  exact mul_pos (by positivity) (sub_pos.2 (rsMap_lt_self_iff.2 hq))

/-- For `β ≠ 0` and `E |h| < ∞` the replica-symmetric functional is smaller at the replica-symmetric
overlap than at every other real `q`. -/
theorem rsFunctional_rsOverlap_lt (hβ : β ≠ 0) (hκ : Integrable id κ) (hq : q ≠ rsOverlap β κ) :
    rsFunctional β κ (rsOverlap β κ) < rsFunctional β κ q := by
  rcases hq.lt_or_gt with h | h
  · exact strictAntiOn_rsFunctional hβ h.le self_mem_Iic h
  · exact strictMonoOn_rsFunctional hβ hκ self_mem_Ici h.le h

/-- If `E |h| < ∞`, the replica-symmetric overlap minimises the replica-symmetric functional over
all real `q`. -/
theorem rsFunctional_rsOverlap_le (β : ℝ) (hκ : Integrable id κ) (q : ℝ) :
    rsFunctional β κ (rsOverlap β κ) ≤ rsFunctional β κ q := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  rcases eq_or_ne q (rsOverlap β κ) with rfl | hq
  · rfl
  · exact (rsFunctional_rsOverlap_lt hβ hκ hq).le

/-- **The minimiser of the replica-symmetric functional.** For `β ≠ 0` and `E |h| < ∞`, the
replica-symmetric overlap is the only minimiser on `[0, 1]`, or on any other set `s` that contains
it. -/
theorem isMinOn_rsFunctional_iff (hβ : β ≠ 0) (hκ : Integrable id κ) {s : Set ℝ}
    (hs : rsOverlap β κ ∈ s) :
    IsMinOn (rsFunctional β κ) s q ↔ q = rsOverlap β κ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hq
    exact (isMinOn_iff.1 h _ hs).not_gt (rsFunctional_rsOverlap_lt hβ hκ hq)
  · rintro rfl
    exact isMinOn_iff.2 fun q _ ↦ rsFunctional_rsOverlap_le β hκ q

end TauCeti.SherringtonKirkpatrick
