/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Measurability of Duhamel integrals

Let `S t : Y →L[ℝ] X`, `t > 0`, be strongly continuous, that is, `t ↦ S t y` is continuous on
`(0, ∞)` for every `y`, and let `f` be almost everywhere strongly measurable on `(0, T)`. This file
shows that the Duhamel integrand `s ↦ S (t - s) (f s)` and the Duhamel integral
`t ↦ ∫ s in 0..t, S (t - s) (f s)` are almost everywhere strongly measurable on `(0, t)` and on
`(0, T)` respectively.

The integrand is a Carathéodory composition
(`MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt`). For the integral, let `g`
be a strongly measurable representative of `f`. The substitution `t - s = exp r` gives the function
`(r, s) ↦ S (exp r) (g s)`, which is continuous in `r` on all of `ℝ` and strongly measurable in `s`,
hence jointly strongly measurable
(`stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable`), and the integral in `s` of a
jointly strongly measurable function is strongly measurable in `t`.

## Main results

* `TauCeti.aestronglyMeasurable_clm_apply_sub`: measurability of the Duhamel integrand.
* `TauCeti.aestronglyMeasurable_integral_clm_apply_sub`: measurability of the Duhamel integral.
-/

public section

namespace TauCeti

open MeasureTheory Set

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {S : ℝ → Y →L[ℝ] X} {T t : ℝ} {f : ℝ → Y}

/-- If `S` is strongly continuous on `(0, ∞)` and `f` is almost everywhere strongly measurable on
`(0, t)`, then so is the Duhamel integrand `s ↦ S (t - s) (f s)`. -/
theorem aestronglyMeasurable_clm_apply_sub (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 t))) :
    AEStronglyMeasurable (fun s ↦ S (t - s) (f s)) (volume.restrict (Ioo 0 t)) :=
  hf.apply_of_forall_of_continuousAt (g := fun s y ↦ S (t - s) y)
    (fun y ↦ ((hS y).comp (f := (t - ·)) (s := Ioo 0 t) (by fun_prop) fun _ hs ↦
      sub_pos.2 hs.2).aestronglyMeasurable measurableSet_Ioo)
    (.of_forall fun s ↦ (S (t - s)).continuous.continuousAt)

/-- If `S` is strongly continuous on `(0, ∞)` and `f` is almost everywhere strongly measurable on
`(0, T)`, then so is the Duhamel integral `t ↦ ∫ s in 0..t, S (t - s) (f s)`. -/
theorem aestronglyMeasurable_integral_clm_apply_sub (hS : ∀ y, ContinuousOn (S · y) (Ioi 0))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun t ↦ ∫ s in 0..t, S (t - s) (f s)) (volume.restrict (Ioo 0 T)) := by
  obtain ⟨g, hg, hfg⟩ := hf
  -- The substitution `t - s = exp r` gives a function that is continuous in `r` on all of `ℝ`.
  have hu : StronglyMeasurable (Function.uncurry fun r s : ℝ ↦ S (Real.exp r) (g s)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun s ↦ (hS (g s)).comp_continuous Real.continuous_exp Real.exp_pos)
      fun r ↦ (S (Real.exp r)).continuous.comp_stronglyMeasurable hg
  have hG : StronglyMeasurable ({z : ℝ × ℝ | z.2 < z.1}.indicator
      fun z ↦ S (Real.exp (Real.log (z.1 - z.2))) (g z.2)) :=
    (hu.comp_measurable (g := fun z : ℝ × ℝ ↦ (Real.log (z.1 - z.2), z.2))
      (by fun_prop)).indicator (measurableSet_lt measurable_snd measurable_fst)
  refine (hG.integral_prod_right' (ν := volume.restrict (Ioo 0 T))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hind (s : ℝ) : {z : ℝ × ℝ | z.2 < z.1}.indicator
      (fun z ↦ S (Real.exp (Real.log (z.1 - z.2))) (g z.2)) (t, s) =
        (Iio t).indicator (fun s ↦ S (Real.exp (Real.log (t - s))) (g s)) s := by
    simp [indicator_apply]
  simp_rw [hind]
  rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right ht.2.le,
    intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hfg,
    ae_restrict_mem measurableSet_Ioo] with s hs hst
  rw [hs, Real.exp_log (sub_pos.2 hst.2)]

end TauCeti
