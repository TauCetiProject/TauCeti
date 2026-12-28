/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.TimeIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.BrownianMotion.Vector.HeatKernel
import TauCeti.Probability.BrownianMotion.Vector.NegativeMoment
import TauCeti.Probability.BrownianMotion.Vector.PointPolar
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Process.Exit.Exhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.TimeAverage

/-!
# The Newtonian kernel along Brownian motion is a strict local martingale

Let `W` be a Brownian motion relative to a filtration, all of whose paths are continuous, in a real
inner-product space of dimension `d ≥ 3`, and let `x ≠ 0`. The process `‖x + W t‖ ^ (2 - d)` is a
local martingale, but not a martingale. In dimension three it is the inverse of the radial (Bessel)
process `‖x + W t‖`: a nonnegative local martingale whose mean tends to zero.

The proof uses no stochastic integral. The Newtonian kernel is a multiple of the integral of the
heat kernel `K_s` over all times `s > 0`, and for `a > 0`
`2 ∫_a^∞ K_s (x + W t) ds + ∫_0^t K_a (x + W r) dr` is the conditional expectation of
`∫_0^∞ K_a (x + W r) dr` given the events known at time `t`. So it is a martingale. Stopped when
the path first comes within a given distance `ρ > 0` of the origin, it converges to a multiple of
the stopped kernel as `a → 0`, uniformly over the sample points and over every bounded interval of
times. Almost surely the path avoids the origin, and then these stopping times tend to infinity as
`ρ → 0`.

That the process is not a martingale does not depend on the filtration, and needs neither the
continuity of the paths nor `x ≠ 0`: the mean of a martingale is constant.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownian.martingale_stopIndicator_norm_add_rpow`: for `d ≥ 3`
  and continuous paths, the process `‖x + W t‖ ^ (2 - d)` stopped when the path first comes within
  the distance `ρ > 0` of the origin is a martingale.
* `TauCeti.Probability.IsFilteredPreBrownian.locally_martingale_norm_add_rpow`: for `d ≥ 3`,
  `x ≠ 0` and continuous paths, the process `‖x + W t‖ ^ (2 - d)` is a local martingale. The case
  `d = 3`, for the process `‖x + W t‖⁻¹`, is
  `TauCeti.Probability.IsFilteredPreBrownian.locally_martingale_inv_norm_add`.
* `TauCeti.Probability.IsPreBrownian.not_martingale_norm_add_rpow_neg`: for `s > 0` and `d ≥ 1`, the
  process `‖x + W t‖ ^ (-s)` is not a martingale for any filtration. The case `s = d - 2` with
  `d ≥ 3` is `TauCeti.Probability.IsPreBrownian.not_martingale_norm_add_rpow`, and the case `s = 1`
  is `TauCeti.Probability.IsPreBrownian.not_martingale_inv_norm_add`.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter V, §2 and Chapter XI, §1.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {W : ℝ≥0 → Ω → E}

/-- The process `2 ∫_a^∞ K_s (x + W t) ds + ∫_0^t K_a (x + W r) dr`, a smoothed multiple of the
Newtonian kernel along the path with its compensator. -/
private noncomputable def potential (W : ℝ≥0 → Ω → E) (a : ℝ) (x : E) (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 * (∫ s in Ioi a, heatKernel s (x + W t ω)) +
    ∫ r in (0 : ℝ)..t, heatKernel a (x + W r.toNNReal ω)

section Potential

variable {a : ℝ} (hE : 2 < Module.finrank ℝ E) (ha : 0 < a) (x : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hE ha in
/-- In dimension at least three, the heat kernel at the times `a + (r - T) / 2` is integrable over
`r > T` if `a > 0`. -/
private theorem integrableOn_heatKernel_add_half (T : ℝ) :
    IntegrableOn (fun r ↦ heatKernel (a + (r - T) / 2) x) (Ioi T) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff _ T one_half_pos).2
    (integrableOn_Ioi_comp_add_right_iff (c := a - T / 2).2
      (by simpa [div_eq_inv_mul] using integrableOn_heatKernel_Ioi hE ha x))
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only
  congr 1
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The integral of the heat kernel at the times `a + (r - T) / 2` over `r > T` is twice its
integral over the times after `a`. -/
private theorem setIntegral_heatKernel_add_half (T : ℝ) :
    ∫ r in Ioi T, heatKernel (a + (r - T) / 2) x = 2 * ∫ s in Ioi a, heatKernel s x := by
  have h := integral_comp_add_mul_left_Ioi' (fun s ↦ heatKernel s x) T (a - T / 2) one_half_pos
  rw [show a - T / 2 + 1 / 2 * T = a by ring, smul_eq_mul] at h
  rw [← h, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only
  congr 1
  ring

variable (hW : IsFilteredPreBrownian ℱ W P) (hWc : ∀ ω, Continuous (W · ω))
include hE ha hW

omit [FiniteDimensional ℝ E] in
/-- In dimension at least three, for `a > 0`, the integral `∫_a^∞ K_s (x + W t) ds` is integrable at
every time `t`. -/
private theorem integrable_setIntegral_heatKernel_Ioi (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioi a, heatKernel s (x + W t ω)) P := by
  have := hW.isProbabilityMeasure
  have hc : Continuous fun y : E ↦ ∫ s in Ioi a, heatKernel s (x + y) :=
    (continuous_integral_heatKernel_Ioi hE ha).comp (by fun_prop)
  refine .of_bound (hc.measurable.comp hW.adapted.measurable).aestronglyMeasurable
    (∫ s in Ioi a, heatKernel s (0 : E)) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    (heatKernel_pos (ha.trans hs) _).le)]
  exact setIntegral_mono_on (integrableOn_heatKernel_Ioi hE ha _)
    (integrableOn_heatKernel_Ioi hE ha _) measurableSet_Ioi fun s hs ↦
      heatKernel_le_heatKernel_of_norm_le (ha.trans hs) (by simp)

include hWc

/-- In dimension at least three, the heat kernel `K_a` along the path `x + W` is integrable over
all times and sample points together. -/
private theorem integrable_uncurry_heatKernel :
    Integrable (fun p : ℝ × Ω ↦ heatKernel a (x + W p.1.toNNReal p.2))
      ((volume.restrict (Ioi 0)).prod P) := by
  have := hW.isProbabilityMeasure
  have hWm : Measurable fun p : ℝ × Ω ↦ W p.1.toNNReal p.2 :=
    (measurable_uncurry_of_continuous_of_measurable (u := W) hWc
      fun _ ↦ hW.adapted.measurable).comp
      (by fun_prop : Measurable fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2))
  have hF : Measurable fun p : ℝ × Ω ↦ heatKernel a (x + W p.1.toNNReal p.2) :=
    (contDiff_heatKernel a (k := 0)).continuous.measurable.comp (hWm.const_add x)
  refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨.of_forall fun r ↦
    integrable_heatKernel_comp ha
      ((hW.adapted.measurable (i := r.toNNReal)).const_add x).aestronglyMeasurable, ?_⟩
  refine (integrableOn_heatKernel_add_half hE ha x 0).congr_fun (fun r (hr : 0 < r) ↦ ?_)
    measurableSet_Ioi
  have h0 := integral_congr_ae (hW.condExp_heatKernel_add (zero_le (a := r.toNNReal)) ha x)
  rw [integral_condExp (ℱ.le 0)] at h0
  simp only [Real.norm_of_nonneg (heatKernel_pos ha _).le]
  rw [h0, integral_congr_ae (g := fun _ ↦ heatKernel (a + (r - 0) / 2) x)]
  · simp
  · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    simp [hω, hr.le]

/-- On an event known at time `t`, the integral of `K_a (x + W r)` over the times `r > t` has the
same mean as `2 ∫_a^∞ K_s (x + W t) ds`. -/
private theorem setIntegral_setIntegral_heatKernel_Ioi (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, (∫ r in Ioi (t : ℝ), heatKernel a (x + W r.toNNReal ω)) ∂P =
      ∫ ω in A, (2 * ∫ s in Ioi a, heatKernel s (x + W t ω)) ∂P := by
  have := hW.isProbabilityMeasure
  have hF := (integrable_uncurry_heatKernel hE ha x hW hWc).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set volume (Ioi_subset_Ioi t.coe_nonneg))
      (Measure.restrict_le_self (s := A)))
  -- the same function after conditioning on the events known at time `t`
  have hmean (r : ℝ) (hr : (t : ℝ) < r) :
      ∫ ω in A, heatKernel a (x + W r.toNNReal ω) ∂P =
        ∫ ω in A, heatKernel (a + (r - t) / 2) (x + W t ω) ∂P := by
    have hr' : t ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le hr.le
    rw [← setIntegral_condExp (ℱ.le t) (integrable_heatKernel_comp ha
      (hW.adapted.measurable.const_add x).aestronglyMeasurable) hA]
    have h := hW.condExp_heatKernel_add hr' ha x
    rw [Real.coe_toNNReal r (t.coe_nonneg.trans hr.le)] at h
    exact integral_congr_ae (ae_restrict_of_ae h)
  have hG : Integrable (fun p : ℝ × Ω ↦ heatKernel (a + (p.1 - t) / 2) (x + W t p.2))
      ((volume.restrict (Ioi (t : ℝ))).prod (P.restrict A)) := by
    have hWt : Measurable (W t) := hW.adapted.measurable
    have hGm : Measurable fun p : ℝ × Ω ↦ heatKernel (a + (p.1 - t) / 2) (x + W t p.2) := by
      simp only [heatKernel_apply]
      fun_prop
    refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (t : ℝ) < r)
      exact integrable_heatKernel_comp (by linarith) (hWt.const_add x).aestronglyMeasurable
    · refine hF.norm.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (t : ℝ) < r)
      simp only [Real.norm_of_nonneg (heatKernel_pos ha _).le,
        Real.norm_of_nonneg (heatKernel_pos (show 0 < a + (r - t) / 2 by linarith) _).le]
      exact hmean r hr
  rw [integral_integral_swap (f := fun ω (r : ℝ) ↦ heatKernel a (x + W r.toNNReal ω))
      (μ := P.restrict A) hF.swap,
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hmean r hr,
    integral_integral_swap (f := fun r ω ↦ heatKernel (a + (r - t) / 2) (x + W t ω)) hG]
  exact integral_congr_ae (.of_forall fun ω ↦ setIntegral_heatKernel_add_half _ _)

/-- In dimension at least three, for `a > 0`, the process `potential W a x` is a martingale. -/
private theorem martingale_potential : Martingale (potential W a x) ℱ P := by
  have := hW.isProbabilityMeasure
  have hF := integrable_uncurry_heatKernel hE ha x hW hWc
  have hcU : Continuous fun y : E ↦ ∫ s in Ioi a, heatKernel s (x + y) :=
    (continuous_integral_heatKernel_Ioi hE ha).comp (by fun_prop)
  have hprog : IsStronglyProgressive ℱ fun t ω ↦ heatKernel a (x + W t ω) :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ ((contDiff_heatKernel a (k := 0)).continuous.comp
        (continuous_const.add continuous_id)).stronglyMeasurable.comp_measurable (hW.adapted t))
      fun ω ↦ (contDiff_heatKernel a (k := 0)).continuous.comp (continuous_const.add (hWc ω))
  have hadp : StronglyAdapted ℱ (potential W a x) := fun t ↦
    ((hcU.stronglyMeasurable.comp_measurable (hW.adapted t)).const_mul 2).add
      (hprog.stronglyAdapted_timeIntegral t)
  have hsec := hF.prod_left_ae
  -- the process is the conditional expectation of the integral over all times
  have hint := integrable_setIntegral_heatKernel_Ioi hE ha x hW
  have hint' (t : ℝ≥0) :
      Integrable (fun ω ↦ ∫ r in (0 : ℝ)..t, heatKernel a (x + W r.toNNReal ω)) P := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (hF.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set volume Ioc_subset_Ioi_self) le_rfl)).integral_prod_right
  have key (t : ℝ≥0) := ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hF.integral_prod_right
    (fun A _ _ ↦ (((hint t).const_mul 2).add (hint' t)).integrableOn) (fun A hA _ ↦ ?_)
    (hadp t).aestronglyMeasurable
  · exact (martingale_condExp _ ℱ P).congr hadp fun t ↦ (key t).symm
  · have hsplit : ∀ᵐ ω ∂P.restrict A, ∫ r in Ioi (0 : ℝ), heatKernel a (x + W r.toNNReal ω) =
        (∫ r in (0 : ℝ)..t, heatKernel a (x + W r.toNNReal ω)) +
          ∫ r in Ioi (t : ℝ), heatKernel a (x + W r.toNNReal ω) := by
      filter_upwards [ae_restrict_of_ae hsec] with ω hω
      replace hω : IntegrableOn (fun r : ℝ ↦ heatKernel a (x + W r.toNNReal ω)) (Ioi 0) := hω
      exact (intervalIntegral.integral_interval_add_Ioi hω
        (hω.mono_set (Ioi_subset_Ioi t.coe_nonneg))).symm
    have hrest : Integrable (fun ω ↦ ∫ r in Ioi (t : ℝ), heatKernel a (x + W r.toNNReal ω)) P :=
      (hF.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set volume (Ioi_subset_Ioi t.coe_nonneg))
        le_rfl)).integral_prod_right
    rw [integral_congr_ae hsplit, integral_add' ((hint t).const_mul 2).integrableOn
      (hint' t).integrableOn, integral_add (hint' t).integrableOn hrest.integrableOn,
      setIntegral_setIntegral_heatKernel_Ioi hE ha x hW hWc t hA, add_comm]

/-- In dimension at least three, for `a > 0`, the process `potential W a x` stopped at a stopping
time is a martingale. -/
private theorem martingale_stopIndicator_potential {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : Martingale (stopIndicator τ (potential W a x)) ℱ P := by
  have := hW.isProbabilityMeasure
  have hc (ω : Ω) : Continuous (potential W a x · ω) := by
    have hXc : Continuous fun t ↦ x + W t ω := continuous_const.add (hWc ω)
    have hK : Continuous fun r : ℝ ↦ heatKernel a (x + W r.toNNReal ω) :=
      (contDiff_heatKernel _ (k := 0)).continuous.comp (hXc.comp continuous_real_toNNReal)
    exact (((continuous_integral_heatKernel_Ioi hE ha).comp hXc).const_mul 2).add
      ((intervalIntegral.continuous_primitive (fun _ _ ↦ hK.intervalIntegrable _ _) 0).comp
        NNReal.continuous_coe)
  have hm := martingale_potential hE ha x hW hWc
  exact hm.stopIndicator (hm.stronglyAdapted.isStronglyProgressive_of_continuous hc)
    (.of_forall fun ω ↦ (hc ω).isRightContinuous) hτ

end Potential

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Suppose that a path `f` satisfies `‖y‖ ≤ ‖f u‖` for `u ≤ v`, where `y ≠ 0` and
`v ≤ t`. Then `2 ∫_a^∞ K_s (f v) ds + ∫_0^v K_a (f r) dr` differs from `2 ∫_0^∞ K_s (f v) ds` by at
most `2 ∫_0^a K_s y ds + t K_a y`, in dimension at least three. -/
private theorem abs_potential_sub_le (hE : 2 < Module.finrank ℝ E) {f : ℝ≥0 → E}
    {a : ℝ} (ha : 0 < a) {y : E} (hy : y ≠ 0) {t v : ℝ≥0} (hvt : v ≤ t)
    (hle : ∀ u ≤ v, ‖y‖ ≤ ‖f u‖) :
    |2 * (∫ s in Ioi a, heatKernel s (f v)) + (∫ r in (0 : ℝ)..v, heatKernel a (f r.toNNReal)) -
        2 * ∫ s in Ioi 0, heatKernel s (f v)| ≤
      2 * (∫ s in Ioc 0 a, heatKernel s y) + t * heatKernel a y := by
  have hfv : f v ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hy).trans_le (hle v le_rfl))
  have hi := integrableOn_heatKernel_Ioi_zero hE hfv
  have h1 : ∫ s in Ioi 0, heatKernel s (f v) =
      (∫ s in Ioc 0 a, heatKernel s (f v)) + ∫ s in Ioi a, heatKernel s (f v) := by
    rw [← intervalIntegral.integral_of_le ha.le]
    exact (intervalIntegral.integral_interval_add_Ioi hi
      (hi.mono_set (Ioi_subset_Ioi ha.le))).symm
  have h2 : 0 ≤ ∫ s in Ioc 0 a, heatKernel s (f v) :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ (heatKernel_pos hs.1 _).le
  have h3 : ∫ s in Ioc 0 a, heatKernel s (f v) ≤ ∫ s in Ioc 0 a, heatKernel s y :=
    setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
      ((integrableOn_heatKernel_Ioi_zero hE hy).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun s hs ↦ heatKernel_le_heatKernel_of_norm_le hs.1 (hle v le_rfl)
  have h4 : 0 ≤ ∫ r in (0 : ℝ)..v, heatKernel a (f r.toNNReal) :=
    intervalIntegral.integral_nonneg v.coe_nonneg fun r _ ↦ (heatKernel_pos ha _).le
  have h5 : ∫ r in (0 : ℝ)..v, heatKernel a (f r.toNNReal) ≤ v * heatKernel a y := by
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := heatKernel a y) fun r hr ↦ ?_).trans_eq (by simp [mul_comm]))
    rw [uIoc_of_le v.coe_nonneg] at hr
    rw [Real.norm_of_nonneg (heatKernel_pos ha _).le]
    exact heatKernel_le_heatKernel_of_norm_le ha (hle _ (Real.toNNReal_le_iff_le_coe.2 hr.2))
  have h6 : (v : ℝ) * heatKernel a y ≤ t * heatKernel a y :=
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hvt) (heatKernel_pos ha y).le
  rw [h1, abs_le]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `y ≠ 0`, in dimension at least three, `2 ∫_0^a K_s y ds + t K_a y` tends to zero along
`a = 1 / (k + 1)`. -/
private theorem tendsto_error (hE : 2 < Module.finrank ℝ E) {y : E} (hy : y ≠ 0) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ 2 * (∫ s in Ioc 0 (1 / (k + 1 : ℝ)), heatKernel s y) +
      t * heatKernel (1 / (k + 1 : ℝ)) y) atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩
  have h1 := (((integrableOn_heatKernel_Ioi_zero hE hy).mono_set
    Ioc_subset_Ioi_self).tendsto_integral_Ioc_nhdsGT (T := 1) one_pos).comp hk
  simpa using (h1.const_mul 2).add (((tendsto_heatKernel_nhdsGT_zero hy).comp hk).const_mul t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Let the path `x + W` be stopped when it first comes within the distance `‖y‖ > 0` of the
origin. In dimension at least three, the stopped process `potential W a x` differs at time `t` from
the stopped integral `2 ∫_0^∞ K_s (x + W t) ds`, written as a power of the norm, by at most
`2 ∫_0^a K_s y ds + t K_a y`. -/
private theorem norm_stopIndicator_potential_sub_le (hWc : ∀ ω, Continuous (W · ω))
    (hE : 2 < Module.finrank ℝ E) (x : E) {y : E} (hy : y ≠ 0) {a : ℝ} (ha : 0 < a) (t : ℝ≥0)
    (ω : Ω) :
    ‖stopIndicator
        (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (closedBall 0 ‖y‖) 0)
        (potential W a x) t ω -
      stopIndicator
        (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (closedBall 0 ‖y‖) 0)
        (fun t ω ↦ 2 * (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 - 1) /
          (4 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
            ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ))) t ω‖ ≤
      2 * (∫ s in Ioc 0 a, heatKernel s y) + t * heatKernel a y := by
  have hXc : Continuous fun t ↦ x + W t ω := continuous_const.add (hWc ω)
  rw [stopIndicator_apply, stopIndicator_apply]
  split_ifs with h0
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top
      (min_le_left (t : WithTop ℝ≥0)
        (Function.hittingAfter (fun t ↦ x + W t ω) (closedBall 0 ‖y‖) 0)))
    have hle (v : ℝ≥0) (hv : v ≤ u) : ‖y‖ ≤ ‖x + W v ω‖ := by
      have hstart := Function.notMem_of_lt_hittingAfter le_rfl h0
      simpa using hXc.le_dist_of_le_hittingAfter_closedBall (Y := fun t ω ↦ x + W t ω) zero_le
        (not_le.1 hstart).le ((WithTop.coe_le_coe.2 hv).trans (hu ▸ min_le_right _ _))
    rw [← hu, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, Real.norm_eq_abs,
      ← integral_heatKernel_Ioi_zero hE]
    exact abs_potential_sub_le hE ha hy (WithTop.coe_le_coe.1 (hu ▸ min_le_left _ _)) hle
  · rw [sub_zero, norm_zero]
    exact add_nonneg (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioc
      fun s hs ↦ (heatKernel_pos hs.1 _).le))
      (mul_nonneg t.coe_nonneg (heatKernel_pos ha y).le)

namespace IsFilteredPreBrownian

omit [FiniteDimensional ℝ E] in
/-- **The Newtonian kernel along Brownian motion stopped near the origin.** Let `W` be a
pre-Brownian motion relative to `ℱ` with continuous paths in dimension `d ≥ 3`, and let `ρ > 0`. The
process `‖x + W t‖ ^ (2 - d)`, stopped when the path first comes within the distance `ρ` of the
origin, is a martingale. Here `stopIndicator` makes the stopped process zero if
`‖x + W 0‖ ≤ ρ`. -/
theorem martingale_stopIndicator_norm_add_rpow (hW : IsFilteredPreBrownian ℱ W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hE : 2 < Module.finrank ℝ E) (x : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Martingale (stopIndicator
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (closedBall 0 ρ) 0)
      fun t ω ↦ ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ)) ℱ P := by
  have := hW.isProbabilityMeasure
  have : FiniteDimensional ℝ E := .of_finrank_pos (two_pos.trans hE)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (two_pos.trans hE)
  obtain ⟨y, rfl⟩ := exists_norm_eq E hρ.le
  have hy : y ≠ 0 := norm_pos_iff.1 hρ
  have hd : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  have hXa : Adapted ℱ fun t ω ↦ x + W t ω := fun t ↦ (hW.adapted t).const_add x
  have hXc (ω : Ω) : Continuous fun t ↦ x + W t ω := continuous_const.add (hWc ω)
  have hτ := hXa.isStoppingTime_hittingAfter_of_isClosed hXc
    (isClosed_closedBall (x := (0 : E)) (ε := ‖y‖)) 0
  have hbound {a : ℝ} (ha : 0 < a) := norm_stopIndicator_potential_sub_le hWc hE x hy ha
  set c : ℝ := Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 - 1) /
    (4 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2))
  have hc0 : 0 < c := div_pos (Real.Gamma_pos_of_pos (by linarith)) (by positivity)
  set τ : Ω → WithTop ℝ≥0 :=
    fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (closedBall 0 ‖y‖) 0
  have hk (k : ℕ) : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  have hN (k : ℕ) := martingale_stopIndicator_potential hE (hk k) x hW hWc hτ
  have hadp : StronglyAdapted ℱ (stopIndicator τ fun t ω ↦
      2 * (c * ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ))) := by
    have hXp := hXa.stronglyAdapted.isStronglyProgressive_of_continuous hXc
    have hm : Measurable fun z : E ↦ 2 * (c * ‖z‖ ^ (2 - Module.finrank ℝ E : ℝ)) := by fun_prop
    exact (isStable_iff_stopIndicator.1 ℱ.isStable_isStronglyProgressive _
      (fun t ↦ hm.stronglyMeasurable.comp_measurable (hXp t).measurable) τ hτ).stronglyAdapted
  -- the limit is a multiple of the stopped power of the norm
  have hY : stopIndicator τ (fun t ω ↦ ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ)) =
      (2 * c)⁻¹ • stopIndicator τ fun t ω ↦
        2 * (c * ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ)) := by
    rw [← stopIndicator_const_smul]
    congr 1
    ext t ω
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hY]
  refine Martingale.smul _ (martingale_of_tendsto_eLpNorm_one hN hadp fun t ↦ ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal (tendsto_error hE hy t)) (fun _ ↦ zero_le) fun k ↦ ?_
  exact (eLpNorm_le_of_ae_bound (((hN k).integrable t).aestronglyMeasurable.sub
    hadp.stronglyMeasurable.aestronglyMeasurable)
    (.of_forall fun ω ↦ hbound (hk k) t ω)).trans (by simp)

omit [FiniteDimensional ℝ E] in
/-- **The Newtonian kernel along Brownian motion is a local martingale.** Let `W` be a pre-Brownian
motion relative to `ℱ` with continuous paths in dimension `d ≥ 3`. For a starting point `x ≠ 0`,
the process `‖x + W t‖ ^ (2 - d)` is a local martingale. -/
theorem locally_martingale_norm_add_rpow (hW : IsFilteredPreBrownian ℱ W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hE : 2 < Module.finrank ℝ E) {x : E} (hx : x ≠ 0) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ
      (fun t ω ↦ ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ)) P := by
  have hXc (ω : Ω) : Continuous fun t ↦ x + W t ω := continuous_const.add (hWc ω)
  have hXa : Adapted ℱ fun t ω ↦ x + W t ω := fun t ↦ (hW.adapted t).const_add x
  refine locally_iff_stopIndicator.2 ⟨fun n ω ↦ Function.hittingAfter (fun t ↦ x + W t ω)
    (closedBall 0 (1 / (n + 1 : ℝ))) 0,
    { isStoppingTime := fun n ↦
        hXa.isStoppingTime_hittingAfter_of_isClosed hXc isClosed_closedBall 0
      tendsto_top := ?_
      mono := ?_ },
    fun n ↦ ?_⟩
  · -- a path which avoids the origin keeps a positive distance from it up to every finite time
    filter_upwards [IsBrownian.ae_forall_add_ne ⟨hW.toIsPreBrownian, .of_forall hWc⟩ hE.le hx]
      with ω hω
    have h := (hXc ω).tendsto_hittingAfter_compl (X := fun t ω ↦ x + W t ω)
      (U := fun n : ℕ ↦ (closedBall 0 (1 / (n + 1 : ℝ)))ᶜ)
      (fun n ↦ isClosed_closedBall.isOpen_compl)
      (fun m n hmn ↦ compl_subset_compl.2 (closedBall_subset_closedBall (by gcongr))) fun t ↦ ?_
    · simpa only [compl_compl] using h
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (hω t))
      exact ⟨n, by simpa using hn⟩
  · refine .of_forall fun ω m n hmn ↦ Function.hittingAfter_set_antitone _ _ ?_
    exact closedBall_subset_closedBall (by gcongr)
  · exact hW.martingale_stopIndicator_norm_add_rpow hWc hE x (by positivity)

omit [FiniteDimensional ℝ E] in
/-- **The inverse of the three-dimensional Bessel process is a local martingale.** For a
pre-Brownian motion `W` relative to `ℱ` with continuous paths in dimension three and `x ≠ 0`, the
process `‖x + W t‖⁻¹` is a local martingale. -/
theorem locally_martingale_inv_norm_add (hW : IsFilteredPreBrownian ℱ W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hE : Module.finrank ℝ E = 3) {x : E} (hx : x ≠ 0) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ ‖x + W t ω‖⁻¹) P := by
  have h := hW.locally_martingale_norm_add_rpow hWc (by omega) hx
  norm_num [hE, Real.rpow_neg_one] at h
  exact h

end IsFilteredPreBrownian

namespace IsPreBrownian

omit [FiniteDimensional ℝ E] in
/-- **Negative powers of the radius of Brownian motion are not martingales.** Let `W` be a
pre-Brownian motion in positive dimension, and let `s > 0`. Then the process `‖x + W t‖ ^ (-s)` is
not a martingale for any filtration `ℱ`, whatever the starting point `x`. -/
theorem not_martingale_norm_add_rpow_neg (hW : IsPreBrownian W P)
    (hE : 0 < Module.finrank ℝ E) {s : ℝ} (hs : 0 < s) (x : E) :
    ¬ Martingale (fun t ω ↦ ‖x + W t ω‖ ^ (-s)) ℱ P := by
  intro h
  have := hW.isProbabilityMeasure
  have : FiniteDimensional ℝ E := .of_finrank_pos hE
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  -- a power of order at least the dimension is not integrable
  have hsE : s < Module.finrank ℝ E :=
    neg_lt_neg_iff.1 ((hW.integrable_norm_add_rpow_iff x one_ne_zero).1 (h.integrable 1))
  have hlim := (hW.tendstoUniformly_integral_norm_add_rpow_neg hs hsE).tendsto_at x
  have hconst (t : ℝ≥0) : ∫ ω, ‖x + W t ω‖ ^ (-s) ∂P = ‖x‖ ^ (-s) := by
    rw [← setIntegral_univ, ← h.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ,
      setIntegral_univ, integral_congr_ae (g := fun _ ↦ ‖x‖ ^ (-s))]
    · simp
    · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      simp [hω]
  -- the constant mean is zero, so the process vanishes at time one, but `x + W 1` does not
  simp only [hconst] at hlim
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) (h.integrable 1)).1
    ((hconst 1).trans (tendsto_nhds_unique tendsto_const_nhds hlim))
  have h2 : ∀ᵐ ω ∂P, W 1 ω ≠ -x :=
    hW.hasLaw_eval_one.ae (stdGaussian_absolutelyContinuous_volume.ae_le (volume.ae_ne (-x)))
  obtain ⟨ω, h3, h4⟩ := (h1.and h2).exists
  exact (Real.rpow_pos_of_pos
    (norm_pos_iff.2 fun h5 ↦ h4 (eq_neg_of_add_eq_zero_right h5)) _).ne' h3

omit [FiniteDimensional ℝ E] in
/-- **The Newtonian kernel along Brownian motion is not a martingale.** For a pre-Brownian motion
`W` in dimension `d ≥ 3`, the process `‖x + W t‖ ^ (2 - d)` is not a martingale for any filtration
`ℱ`, whatever the starting point `x`. -/
theorem not_martingale_norm_add_rpow (hW : IsPreBrownian W P)
    (hE : 2 < Module.finrank ℝ E) (x : E) :
    ¬ Martingale (fun t ω ↦ ‖x + W t ω‖ ^ (2 - Module.finrank ℝ E : ℝ)) ℱ P := by
  have hd : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  simpa only [neg_sub] using hW.not_martingale_norm_add_rpow_neg
    (by omega) (s := Module.finrank ℝ E - 2) (by linarith) x

omit [FiniteDimensional ℝ E] in
/-- **The inverse of the radius of Brownian motion is not a martingale.** For a pre-Brownian motion
`W` in positive dimension, and in particular in dimension three, the process `‖x + W t‖⁻¹` is not a
martingale for any filtration `ℱ`, whatever the starting point `x`. -/
theorem not_martingale_inv_norm_add (hW : IsPreBrownian W P)
    (hE : 0 < Module.finrank ℝ E) (x : E) :
    ¬ Martingale (fun t ω ↦ ‖x + W t ω‖⁻¹) ℱ P := by
  simpa only [Real.rpow_neg_one] using
    hW.not_martingale_norm_add_rpow_neg hE one_pos x

end IsPreBrownian

end TauCeti.Probability
