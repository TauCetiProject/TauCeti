/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A power weight split at a point of the half-line

For `0 < σ < 1` neither power `t ^ (-σ)` nor `t ^ (-σ - 1)` is integrable on all of `(0, ∞)`:
the first is integrable near `0` and the second near `∞`. The weight

`splitWeight σ w C C' t = (C' / w) t ^ (-σ)` for `t ≤ w`, `C t ^ (-σ - 1)` for `t > w`

joins them at a point `w > 0`, and is integrable on `(0, ∞)`
(`TauCeti.integrableOn_splitWeight`), with integral `(C' / (1 - σ) + C / σ) w ^ (-σ)`
(`TauCeti.integral_splitWeight`). It dominates `t ^ (-σ - 1) y` for every `y` bounded both by `C`
and by `t C' / w` (`TauCeti.rpow_mul_le_splitWeight`, with the case `w = 1` as
`TauCeti.rpow_mul_le_splitWeight_one`). This is the dominating function of integrals
`∫₀^∞ t ^ (-σ - 1) f(t) dt` whose integrand `f` is bounded and vanishes linearly at `t = 0`, such as
Balakrishnan's integral for negative fractional powers.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- The power weight split at `t = w`: `(C' / w) t ^ (-σ)` for `t ≤ w` and `C t ^ (-σ - 1)` for
`t > w`. -/
def splitWeight (σ w C C' t : ℝ) : ℝ :=
  if t ≤ w then C' / w * t ^ (-σ) else C * t ^ (-σ - 1)

variable {σ w C C' t : ℝ}

theorem splitWeight_of_le (ht : t ≤ w) : splitWeight σ w C C' t = C' / w * t ^ (-σ) :=
  ite_eq_left ht

theorem splitWeight_of_lt (ht : w < t) : splitWeight σ w C C' t = C * t ^ (-σ - 1) :=
  ite_eq_right (not_le.2 ht)

private theorem integrableOn_Ioc_splitWeight (hσ1 : σ < 1) (hw : 0 < w) :
    IntegrableOn (splitWeight σ w C C') (Ioc 0 w) := by
  have h := ((intervalIntegral.intervalIntegrable_rpow' (r := -σ) (by linarith)).const_mul
    (C' / w) |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).1)
  exact IntegrableOn.congr_fun h (fun t ht ↦ (splitWeight_of_le ht.2).symm) measurableSet_Ioc

private theorem integrableOn_Ioi_splitWeight (hσ0 : 0 < σ) (hw : 0 < w) :
    IntegrableOn (splitWeight σ w C C') (Ioi w) := by
  have h := (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) hw).const_mul C
  exact IntegrableOn.congr_fun h (fun t (ht : w < t) ↦ (splitWeight_of_lt ht).symm)
    measurableSet_Ioi

/-- For `0 < σ < 1` the split weight is integrable on `(0, ∞)`. -/
theorem integrableOn_splitWeight (hσ0 : 0 < σ) (hσ1 : σ < 1) (hw : 0 < w) :
    IntegrableOn (splitWeight σ w C C') (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hw.le]
  exact (integrableOn_Ioc_splitWeight hσ1 hw).union (integrableOn_Ioi_splitWeight hσ0 hw)

/-- The integral of the split weight: `∫₀^∞ splitWeight = (C' / (1 - σ) + C / σ) w ^ (-σ)`. -/
theorem integral_splitWeight (hσ0 : 0 < σ) (hσ1 : σ < 1) (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), splitWeight σ w C C' t = (C' / (1 - σ) + C / σ) * w ^ (-σ) := by
  have hIoc : ∫ t in Ioc 0 w, splitWeight σ w C C' t = C' / w * (w ^ (-σ + 1) / (-σ + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ C' / w * t ^ (-σ))
        (fun t ht ↦ splitWeight_of_le ht.2), integral_const_mul,
      ← intervalIntegral.integral_of_le hw.le, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
  have hIoi : ∫ t in Ioi w, splitWeight σ w C C' t = C * (-w ^ (-σ - 1 + 1) / (-σ - 1 + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ C * t ^ (-σ - 1))
        (fun t (ht : w < t) ↦ splitWeight_of_lt ht), integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hw]
  rw [← Ioc_union_Ioi_eq_Ioi hw.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_Ioc_splitWeight hσ1 hw) (integrableOn_Ioi_splitWeight hσ0 hw), hIoc, hIoi,
    Real.rpow_add_one hw.ne', sub_add_cancel]
  have : -σ + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

/-- A quantity `y` bounded by `C`, and by `t C' / w`, is dominated after multiplication by the
weight `t ^ (-σ - 1)` by the split weight. -/
theorem rpow_mul_le_splitWeight {y : ℝ} (ht : 0 < t) (hyC : y ≤ C)
    (hyC' : y ≤ t * (C' / w)) : t ^ (-σ - 1) * y ≤ splitWeight σ w C C' t := by
  have h0 : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht.le _
  rcases le_or_gt t w with htw | htw
  · rw [splitWeight_of_le htw]
    calc t ^ (-σ - 1) * y ≤ t ^ (-σ - 1) * (t * (C' / w)) := mul_le_mul_of_nonneg_left hyC' h0
      _ = C' / w * t ^ (-σ) := by
        rw [Real.rpow_sub ht, Real.rpow_one]
        field_simp
  · rw [splitWeight_of_lt htw, mul_comm C]
    exact mul_le_mul_of_nonneg_left hyC h0

/-- The case `w = 1` of `TauCeti.rpow_mul_le_splitWeight`: a quantity `y` bounded by `C`, and by
`t C'`, is dominated after multiplication by `t ^ (-σ - 1)` by the split weight at `1`. -/
theorem rpow_mul_le_splitWeight_one {y : ℝ} (ht : 0 < t) (hyC : y ≤ C) (hyC' : y ≤ t * C') :
    t ^ (-σ - 1) * y ≤ splitWeight σ 1 C C' t :=
  rpow_mul_le_splitWeight ht hyC (by rwa [div_one])

end TauCeti
