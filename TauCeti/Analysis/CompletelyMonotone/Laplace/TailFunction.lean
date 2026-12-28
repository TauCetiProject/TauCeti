/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.Interval

/-!
# The tail function of a measure on `ℝ≥0`

For a measure `μ` on `ℝ≥0`, the *tail function* `tailFn μ x = μ((x, ∞))` is a real function of a
real threshold `x`; it is the complement of the mass function `massFunction μ x = μ([0, x])`, so for
a finite measure the two add up to the total mass. For the law `F` of a nonnegative random variable
`X`, `tailFn F x = P(X > x)`.

The Laplace transform of a finite measure is determined by its tail through
`μ(ℝ≥0) - μ̂(t) = t ∫₀^∞ μ((v, ∞)) e^{-tv} dv`. For a regularly varying tail, this identity gives
the Abelian estimate `TauCeti.tendsto_one_sub_laplaceTransform_div_tailFn` in
`TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction`.

## Main definitions

* `TauCeti.tailFn μ x`: the real mass `μ.real {p | x < p}` of `(x, ∞)`.

## Main results

* `TauCeti.massFunction_add_tailFn`: `massFunction μ x + tailFn μ x = μ.real univ` for finite `μ`.
* `TauCeti.antitone_tailFn`, `TauCeti.continuousWithinAt_tailFn`: the tail of a finite measure
  is nonincreasing and right-continuous.
* `TauCeti.measurable_tailFn`, `TauCeti.tendsto_tailFn_atTop`: every tail function is measurable
  and tends to zero at `∞`.
* `TauCeti.locallyIntegrable_tailFn`: the tail of a finite measure is locally integrable.
* `TauCeti.laplaceTransform_eq_sub_mul_integral_tailFn`: the Laplace transform in terms of the
  tail.
* `TauCeti.setIntegral_rpow_le_mul_integral_tailFn`: the layer-cake bound
  `∫_{u ≤ y} u ^ t dμ ≤ t ∫₀^y z ^ (t - 1) μ((z, ∞)) dz` for a truncated moment of order `t > 0`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, volume II,
  second edition, Wiley, 1971, §XIII.5.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- The tail of a measure on `ℝ≥0`, viewed as a function on `ℝ`: the real mass of `(x, ∞)`. It
equals the total mass for negative thresholds; an infinite mass gives zero by the convention for
`Measure.real`. -/
def tailFn (μ : Measure ℝ≥0) (x : ℝ) : ℝ :=
  μ.real {p : ℝ≥0 | x < p}

/-- The defining formula for the tail function at a real threshold. -/
theorem tailFn_def (μ : Measure ℝ≥0) (x : ℝ) : tailFn μ x = μ.real {p : ℝ≥0 | x < p} :=
  (rfl)

/-- The tail function is the right-tail mass of the pushforward to `ℝ`. -/
theorem tailFn_eq_map_real_Ioi (μ : Measure ℝ≥0) (x : ℝ) :
    tailFn μ x = (μ.map ((↑) : ℝ≥0 → ℝ)).real (Ioi x) := by
  rw [map_measureReal_apply measurable_coe_nnreal_real measurableSet_Ioi]
  rfl

/-- The tail function at a nonnegative threshold is the mass of the corresponding open ray. -/
@[simp]
theorem tailFn_coe (μ : Measure ℝ≥0) (x : ℝ≥0) : tailFn μ x = μ.real (Ioi x) := by
  simp [tailFn, Ioi]

/-- At a negative threshold, the tail function is the total mass. -/
@[simp]
theorem tailFn_of_neg (μ : Measure ℝ≥0) {x : ℝ} (hx : x < 0) : tailFn μ x = μ.real univ := by
  have he : {p : ℝ≥0 | x < p} = univ := eq_univ_of_forall fun p ↦ hx.trans_le p.coe_nonneg
  rw [tailFn_def, he]

/-- The tail function is nonnegative. -/
theorem tailFn_nonneg (μ : Measure ℝ≥0) (x : ℝ) : 0 ≤ tailFn μ x :=
  measureReal_nonneg

/-- For a finite measure, the mass function and the tail function add up to the total mass. -/
theorem massFunction_add_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    massFunction μ x + tailFn μ x = μ.real univ := by
  have hc : {p : ℝ≥0 | x < p} = {p : ℝ≥0 | (p : ℝ) ≤ x}ᶜ := by
    ext p
    simp
  rw [massFunction_def, tailFn_def, hc, measureReal_add_measureReal_compl
    (measurableSet_le measurable_coe_nnreal_real measurable_const)]

/-- For a finite measure, the tail function is the total mass minus the mass function. -/
theorem tailFn_eq_sub_massFunction (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    tailFn μ x = μ.real univ - massFunction μ x := by
  rw [← massFunction_add_tailFn μ x, add_sub_cancel_left]

/-- The zero measure has zero tail. -/
@[simp]
theorem tailFn_zero_measure (x : ℝ) : tailFn 0 x = 0 := by
  simp [tailFn]

/-- A point mass at `p` lies in `(x, ∞)` exactly for the thresholds `x < p`, so the endpoint is
excluded. -/
@[simp]
theorem tailFn_dirac (p : ℝ≥0) (x : ℝ) :
    tailFn (Measure.dirac p) x = if x < (p : ℝ) then 1 else 0 := by
  simp [tailFn, Set.indicator_apply]

/-- The tail function of a finite measure is at most its total mass. -/
theorem tailFn_le_measureReal_univ (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    tailFn μ x ≤ μ.real univ := by
  rw [tailFn_eq_sub_massFunction]
  exact sub_le_self _ (massFunction_nonneg μ x)

/-- The tail function of a finite measure is nonincreasing. -/
theorem antitone_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Antitone (tailFn μ) := by
  intro x y hxy
  simp only [tailFn_eq_sub_massFunction]
  exact sub_le_sub_left (monotone_massFunction μ hxy) _

/-- Every tail function is measurable, even when infinite masses are replaced by zero by the
real-mass convention. -/
@[fun_prop]
theorem measurable_tailFn (μ : Measure ℝ≥0) : Measurable (tailFn μ) := by
  have hm : Antitone (fun x : ℝ ↦ μ {p : ℝ≥0 | x < p}) :=
    fun _ _ hxy ↦ measure_mono (fun _ hp ↦ hxy.trans_lt hp)
  have he : tailFn μ = fun x : ℝ ↦ (μ {p : ℝ≥0 | x < p}).toReal :=
    funext fun x ↦ by rw [tailFn_def, measureReal_def]
  rw [he]
  exact hm.measurable.ennreal_toReal

/-- The tail function of a finite measure is locally integrable, since it is nonincreasing. -/
theorem locallyIntegrable_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    LocallyIntegrable (tailFn μ) :=
  (antitone_tailFn μ).locallyIntegrable

/-- The tail function of a finite measure is continuous from the right, including at atoms. -/
theorem continuousWithinAt_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (tailFn μ) (Ici x) x := by
  rw [show tailFn μ = fun y ↦ μ.real univ - massFunction μ y from
    funext (tailFn_eq_sub_massFunction μ)]
  exact (continuousWithinAt_massFunction μ x).const_sub (μ.real univ)

/-- Every tail function tends to zero at `∞`, since every right tail of the pushforward
to `ℝ` does. -/
theorem tendsto_tailFn_atTop (μ : Measure ℝ≥0) : Tendsto (tailFn μ) atTop (𝓝 0) :=
  (μ.map ((↑) : ℝ≥0 → ℝ)).tendsto_measureReal_Ioi_atTop.congr fun x ↦
    (tailFn_eq_map_real_Ioi μ x).symm

/-- **The Laplace transform in terms of the tail.** For a finite measure `μ` and `t > 0`,
`μ̂(t) = μ(ℝ≥0) - t ∫₀^∞ μ((v, ∞)) e^{-tv} dv`. -/
theorem laplaceTransform_eq_sub_mul_integral_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    laplaceTransform μ t =
      μ.real univ - t * ∫ v in Ioi (0 : ℝ), tailFn μ v * Real.exp (-(t * v)) := by
  have hexp : IntegrableOn (fun v ↦ Real.exp (-(t * v))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0
  have hint : ∫ v in Ioi (0 : ℝ), Real.exp (-(t * v)) = t⁻¹ := by
    simpa only [neg_mul] using integral_Ioi_exp_neg_mul ht.le
  rw [laplaceTransform_eq_mul_integral_massFunction ht (integrable_exp_neg_mul μ ht.le)]
  simp only [tailFn_eq_sub_massFunction, sub_mul]
  rw [integral_sub (hexp.const_mul _)
      (integrableOn_massFunction_mul_exp_neg_mul ht (integrable_exp_neg_mul μ ht.le)),
    integral_const_mul, hint, mul_sub, mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one,
    sub_sub_cancel]

/-- For `t > 0`, `z ↦ z ^ (t - 1) μ((z, ∞))` is integrable on every `(0, x]`. -/
theorem integrableOn_rpow_mul_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ}
    (ht : 0 < t) (x : ℝ) : IntegrableOn (fun z ↦ z ^ (t - 1) * tailFn μ z) (Ioc 0 x) :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < t - 1)).1.mul_bdd
    (measurable_tailFn μ).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (tailFn_nonneg μ z)]
      exact tailFn_le_measureReal_univ μ z)

/-- **The layer-cake bound for a truncated moment.** For a finite measure `μ` on `ℝ≥0`, `t > 0` and
`y ≥ 0`, `∫_{u ≤ y} u ^ t dμ ≤ t ∫_0^y z ^ (t - 1) μ((z, ∞)) dz`. -/
theorem setIntegral_rpow_le_mul_integral_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂μ ≤
      t * ∫ z in 0..y, z ^ (t - 1) * tailFn μ z := by
  set S : Set ℝ≥0 := {u | (u : ℝ) ≤ y}
  have hS : MeasurableSet S := measurableSet_le measurable_coe_nnreal_real measurable_const
  set f : ℝ≥0 → ℝ := S.indicator fun u ↦ (u : ℝ) ^ t
  have hf_nn : ∀ u, 0 ≤ f u :=
    fun u ↦ indicator_nonneg (fun u _ ↦ Real.rpow_nonneg u.coe_nonneg t) u
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound
      ((measurable_coe_nnreal_real.pow_const t).indicator hS).aestronglyMeasurable (y ^ t)
      (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ S
    · simp only [f, indicator_of_mem hu]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg u.coe_nonneg t)]
      exact Real.rpow_le_rpow u.coe_nonneg hu ht.le
    · simp only [f, indicator_of_notMem hu, norm_zero]; positivity
  -- `{z ^ t < f u}` only contains points `u` with `z < u ≤ y`.
  have hsub : ∀ z, 0 < z → {u | z ^ t < f u} ⊆ {u : ℝ≥0 | z < u ∧ (u : ℝ) ≤ y} := by
    intro z hz u (hu : z ^ t < f u)
    by_cases huS : u ∈ S
    · simp only [f, indicator_of_mem huS] at hu
      exact ⟨(Real.rpow_lt_rpow_iff hz.le u.coe_nonneg ht).1 hu, huS⟩
    · simp only [f, indicator_of_notMem huS] at hu
      exact absurd hu (not_lt.2 (Real.rpow_nonneg hz.le t))
  have hset : Ioi (0 : ℝ) ∩ Ioc 0 y = Ioc 0 y := inter_eq_right.2 Ioc_subset_Ioi_self
  rw [← integral_indicator hS, hf_int.integral_eq_integral_meas_lt (ae_of_all _ hf_nn),
    ← integral_comp_rpow_Ioi (fun s ↦ μ.real {u | s < f u}) ht.ne',
    intervalIntegral.integral_of_le hy, ← integral_const_mul, ← hset,
    ← setIntegral_indicator measurableSet_Ioc]
  refine integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z (hz : 0 < z) ↦
      smul_nonneg (mul_nonneg (abs_nonneg t) (Real.rpow_nonneg hz.le _)) measureReal_nonneg))
    (IntegrableOn.integrable_indicator ((integrableOn_rpow_mul_tailFn μ ht y).const_mul t)
      measurableSet_Ioc).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z (hz : 0 < z) ↦ ?_))
  simp only [smul_eq_mul, abs_of_pos ht]
  by_cases hzy : z ≤ y
  · rw [indicator_of_mem (show z ∈ Ioc 0 y from ⟨hz, hzy⟩), ← mul_assoc, tailFn_def]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono (s₂ := {u : ℝ≥0 | z < u}) fun u hu ↦ (hsub z hz hu).1) (by positivity)
  · have hempty : {u | z ^ t < f u} = ∅ :=
      eq_empty_of_subset_empty fun u hu ↦ hzy ((hsub z hz hu).1.le.trans (hsub z hz hu).2)
    rw [indicator_of_notMem (fun h : z ∈ Ioc 0 y ↦ hzy h.2), hempty, measureReal_empty, mul_zero]

end TauCeti
