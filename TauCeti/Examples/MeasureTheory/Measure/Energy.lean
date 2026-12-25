/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.MeasureTheory.Measure.RieszCapacity.Interval

/-!
# The energy criterion on the unit interval and a singleton

Lebesgue measure on the unit interval has energy `8 / 3` at exponent `1 / 2` and infinite
energy at exponent `1`. A point mass illustrates why the criterion requires a positive
exponent and an infinite kernel on the diagonal.
-/

open MeasureTheory Set TauCeti
open scoped ENNReal

example : energy (1 / 2) (volume.restrict (Icc (0 : ℝ) 1)) = 8 / 3 := by
  rw [energy_volume_restrict_Icc (by norm_num) zero_le_one]
  norm_num [Real.one_rpow, ENNReal.ofReal_div_of_pos]

example {s : ℝ} (hs : s < 1) : μH[s] (Icc (0 : ℝ) 1) = ∞ :=
  (Measure.hausdorffMeasure_zero_or_top hs _).resolve_left (by simp [hausdorffMeasure_real])

example : μH[1] (Icc (0 : ℝ) 1) = 1 ∧ energy 1 (volume.restrict (Icc (0 : ℝ) 1)) = ∞ := by
  have h : μH[1] (Icc (0 : ℝ) 1) = 1 := by simp [hausdorffMeasure_real]
  refine ⟨h, ?_⟩
  by_contra hfin
  rw [energy_def] at hfin
  have htop := hausdorffMeasure_eq_top_of_energy_ne_top
    (A := Icc (0 : ℝ) 1) (by simp) zero_lt_one hfin
  exact ENNReal.one_ne_top (h.symm.trans htop)

example {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] (x : X)
    (hx : MeasurableSet {x}) {s : ℝ} (hs : 0 < s) : energy s (Measure.dirac x) = ∞ := by
  rw [energy_dirac s hx, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs)]

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (x : X)

-- Changing the diagonal to zero would give finite energy to a mass on a null set.
example [DecidableEq X] {s : ℝ} (hs : 0 < s) :
    (∫⁻ y, ∫⁻ z, if y = z then 0 else edist y z ^ (-s) ∂Measure.dirac x ∂Measure.dirac x) = 0 ∧
      μH[s] ({x} : Set X) = 0 := by
  have := Measure.nullSingletonClass_hausdorff X hs
  simp

example : energy 0 (Measure.dirac x) = 1 ∧ μH[0] ({x} : Set X) = 1 := by
  simp
