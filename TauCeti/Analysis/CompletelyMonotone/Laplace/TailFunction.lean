/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.LayerCake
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
* `TauCeti.tailFn_map_natCast`: the tail function of a measure carried by the natural numbers.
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
open scoped ENNReal NNReal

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

/-- The tail function of a measure carried by the natural numbers is the mass of the integers
beyond the integer part of the threshold. -/
theorem tailFn_map_natCast (μ : Measure ℕ) {x : ℝ} (hx : 0 ≤ x) :
    tailFn (μ.map (Nat.cast : ℕ → ℝ≥0)) x = μ.real (Ioi ⌊x⌋₊) := by
  rw [tailFn_def, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_lt measurable_const measurable_coe_nnreal_real)]
  congr 1
  ext n
  simp [Nat.floor_lt hx]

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

/-- The inverse tail is nondecreasing up to any threshold with positive tail.
If the lower tail mass is infinite, its real value is zero. -/
theorem inv_tailFn_le {F : Measure ℝ≥0} {a b : ℝ} (hb : 0 < tailFn F b) (hab : a ≤ b) :
    (tailFn F a)⁻¹ ≤ (tailFn F b)⁻¹ := by
  by_cases ha : F {p : ℝ≥0 | a < p} = ⊤
  · rw [tailFn_def, measureReal_def, ha, ENNReal.toReal_top, inv_zero]
    exact (inv_pos.mpr hb).le
  exact inv_anti₀ hb (measureReal_mono (fun _ hp ↦ hab.trans_lt hp) ha)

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

/-- An inverse power of the tail divided by the squared threshold is integrable on a bounded
interval away from zero if the tail is positive at the right endpoint. -/
theorem integrableOn_inv_tailFn_pow_div_sq {F : Measure ℝ≥0} (n : ℕ) {y b : ℝ}
    (hy : 0 < y) (hT : 0 < tailFn F b) :
    IntegrableOn (fun z ↦ (tailFn F z)⁻¹ ^ n / z ^ 2) (Ioc y b) := by
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (M := (tailFn F b)⁻¹ ^ n / y ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hn := inv_nonneg.mpr (tailFn_nonneg F z)
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hn _) (sq_nonneg _))]
  exact div_le_div₀ (pow_nonneg (inv_pos.mpr hT).le _)
    (pow_le_pow_left₀ hn (inv_tailFn_le hT hz.2) n)
    (by positivity) (pow_le_pow_left₀ hy.le hz.1.le 2)

/-- Integrating the inverse-tail weight from `y` to at least `2 * y` captures at least a
quarter of the inverse tail power at `y` divided by `y`. -/
theorem inv_tailFn_pow_div_le_four_mul_setIntegral {F : Measure ℝ≥0} (n : ℕ) {y b : ℝ}
    (hT : 0 < tailFn F b) (hy : 0 < y) (hb : 2 * y ≤ b) :
    (tailFn F y)⁻¹ ^ n / y ≤
      4 * ∫ z in Ioc y b, (tailFn F z)⁻¹ ^ n / z ^ 2 := by
  have hi := integrableOn_inv_tailFn_pow_div_sq n hy hT
  have hn (z : ℝ) := pow_nonneg (inv_nonneg.mpr (tailFn_nonneg F z)) n
  calc
    _ = 4 * ((tailFn F y)⁻¹ ^ n / (2 * y) ^ 2 * volume.real (Ioc y (2 * y))) := by
      rw [Real.volume_real_Ioc_of_le (by linarith)]
      field_simp
      ring
    _ ≤ 4 * ∫ z in Ioc y (2 * y), (tailFn F z)⁻¹ ^ n / z ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
        (fun z hz ↦ ?_) (hi.mono_set (Ioc_subset_Ioc_right hb))
      have hz' := hy.trans hz.1
      refine div_le_div₀ (hn z) (pow_le_pow_left₀ (inv_nonneg.mpr (tailFn_nonneg F y)) ?_ n)
        (by positivity) (pow_le_pow_left₀ hz'.le hz.2 2)
      by_cases ha : F {p : ℝ≥0 | y < p} = ⊤
      · rw [tailFn_def, measureReal_def, ha, ENNReal.toReal_top, inv_zero]
        exact inv_nonneg.mpr (tailFn_nonneg F z)
      have hzfin : F {p : ℝ≥0 | z < p} ≠ ⊤ := measure_ne_top_of_subset (fun _ hp ↦ hz.1.trans hp) ha
      exact inv_tailFn_le (hT.trans_le (measureReal_mono
        (fun _ hp ↦ (hz.2.trans hb).trans_lt hp) hzfin)) hz.1.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_set hi (Eventually.of_forall fun z ↦
        div_nonneg (hn z) (sq_nonneg _)) (Eventually.of_forall (Ioc_subset_Ioc_right hb))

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

/-- **The layer-cake bound for a truncated moment.** For a finite measure `μ` on `ℝ≥0`, `t > 0` and
`y ≥ 0`, `∫_{u ≤ y} u ^ t dμ ≤ t ∫_0^y z ^ (t - 1) μ((z, ∞)) dz`. -/
theorem setIntegral_rpow_le_mul_integral_tailFn (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ∫ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, (u : ℝ) ^ t ∂μ ≤
      t * ∫ z in 0..y, z ^ (t - 1) * tailFn μ z := by
  have hS : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ y} :=
    measurableSet_le measurable_coe_nnreal_real measurable_const
  have hnn : ∀ z, 0 ≤ z → 0 ≤ z ^ (t - 1) * tailFn μ z := fun z hz ↦
    mul_nonneg (Real.rpow_nonneg hz _) (tailFn_nonneg μ z)
  have hint : IntegrableOn (fun z ↦ z ^ (t - 1) * tailFn μ z) (Ioc 0 y) := by
    simpa only [tailFn_def, mul_comm] using
      integrableOn_weighted_tail_Ioc (μ := μ) (b := y) (fun u : ℝ≥0 ↦ (u : ℝ)) ht
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ Real.rpow_nonneg u.coe_nonneg t)
    (measurable_coe_nnreal_real.pow_const t).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg ht.le (intervalIntegral.integral_nonneg hy fun z hz ↦ hnn z hz.1)) ?_
  calc ∫⁻ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, ENNReal.ofReal ((u : ℝ) ^ t) ∂μ
      ≤ ∫⁻ u in {u : ℝ≥0 | (u : ℝ) ≤ y}, min (u : ℝ≥0∞) y.toNNReal ^ t ∂μ := by
        -- On `{u ≤ y}` the cap at `y` is not active.
        refine setLIntegral_mono' hS fun u (hu : (u : ℝ) ≤ y) ↦ ?_
        rw [min_eq_left (ENNReal.coe_le_coe.2 (NNReal.le_toNNReal_of_coe_le hu)),
          ← ENNReal.ofReal_rpow_of_nonneg u.coe_nonneg ht.le, ENNReal.ofReal_coe_nnreal]
    _ ≤ ∫⁻ u, min (u : ℝ≥0∞) y.toNNReal ^ t ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal t * ∫⁻ z in Ioo 0 y,
          μ {u : ℝ≥0 | ENNReal.ofReal z < u} * ENNReal.ofReal (z ^ (t - 1)) := by
        rw [μ.lintegral_min_rpow_eq measurable_coe_nnreal_ennreal.aemeasurable _ ht,
          Real.coe_toNNReal y hy]
    _ = ENNReal.ofReal t * ∫⁻ z in Ioo 0 y, ENNReal.ofReal (z ^ (t - 1) * tailFn μ z) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
        have hset : {u : ℝ≥0 | ENNReal.ofReal z < u} = {u : ℝ≥0 | z < u} := by
          ext u
          simp [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz.1.le]
        rw [hset, ENNReal.ofReal_mul (Real.rpow_nonneg hz.1.le _), tailFn_def,
          ofReal_measureReal, mul_comm]
    _ = ENNReal.ofReal (t * ∫ z in 0..y, z ^ (t - 1) * tailFn μ z) := by
        rw [ENNReal.ofReal_mul ht.le, intervalIntegral.integral_of_le hy,
          ofReal_integral_eq_lintegral_ofReal hint
            ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun z hz ↦ hnn z hz.1.le)),
          setLIntegral_congr Ioo_ae_eq_Ioc]

end TauCeti
