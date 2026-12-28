/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integrals of affine functions on an interval through the masses of its subintervals

For every measure `m` on `ℝ`, the integrals over `(a, b]` of the distances to the two end points are
Lebesgue integrals of masses of subintervals:

`∫⁻ x in (a, b], (b - x) ∂m = ∫⁻ s in (a, b], m (a, s]` and
`∫⁻ x in (a, b], (x - a) ∂m = ∫⁻ s in (a, b], m (s, b]`.

They are cases of the layer-cake formula, which is why no finiteness of `m` is needed. If `m (a, s]`
is the increment of a monotone function `g`, the right-hand sides are integrals of `g`. This is how
the remainder in Taylor's formula for a convex function is computed.

## Main results

* `TauCeti.setLIntegral_Ioc_ofReal_const_sub`: the integral of the distance to the right end point.
* `TauCeti.setLIntegral_Ioc_ofReal_sub_const`: the integral of the distance to the left end point.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Lorenzo Luccioli:
file `Statlib/ForMathlib/MeasureTheory/Measure/Lebesgue/Basic.lean` by Rémy Degenne and Lorenzo
Luccioli, declarations `setLIntegral_Ioc_ofReal_const_sub` and `setLIntegral_Ioc_ofReal_sub_const`;
that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds). There the measure is s-finite and the proof
is Tonelli's theorem.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integral over `(a, b]` of the distance to `b` is the Lebesgue integral of the masses of the
intervals `(a, s]`. -/
theorem setLIntegral_Ioc_ofReal_const_sub (m : Measure ℝ) (a b : ℝ) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (b - x) ∂m = ∫⁻ s in Ioc a b, m (Ioc a s) := by
  rw [lintegral_eq_lintegral_meas_le (f := fun x ↦ b - x) _
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.2 hx.2) (by fun_prop),
    ← setLIntegral_congr (Ioo_ae_eq_Ioc (a := a) (b := b)), ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_sub_left_eq_self _ b]
  refine lintegral_congr fun s ↦ ?_
  by_cases hsb : s < b
  · have hset : {x | b - s ≤ b - x} ∩ Ioc a b = Ioc a s := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, sub_le_sub_iff_left]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hsb.le⟩⟩
    rw [indicator_of_mem (mem_Ioi.2 (sub_pos.2 hsb)), Measure.restrict_apply' measurableSet_Ioc,
      hset]
    by_cases has : a < s
    · rw [indicator_of_mem (mem_Ioo.2 ⟨has, hsb⟩)]
    · rw [indicator_of_notMem (notMem_Ioo_of_le (not_lt.1 has)), Ioc_eq_empty has, measure_empty]
  · rw [indicator_of_notMem (mt mem_Ioi.1 (by simpa using hsb)),
      indicator_of_notMem (notMem_Ioo_of_ge (not_lt.1 hsb))]

/-- The integral over `(a, b]` of the distance to `a` is the Lebesgue integral of the masses of the
intervals `(s, b]`. -/
theorem setLIntegral_Ioc_ofReal_sub_const (m : Measure ℝ) (a b : ℝ) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (x - a) ∂m = ∫⁻ s in Ioc a b, m (Ioc s b) := by
  rw [lintegral_eq_lintegral_meas_lt (f := fun x ↦ x - a) _
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.2 hx.1.le) (by fun_prop),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_sub_right_eq_self _ a]
  refine lintegral_congr fun s ↦ ?_
  by_cases has : a < s
  · have hset : {x | s - a < x - a} ∩ Ioc a b = Ioc s b := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, sub_lt_sub_iff_right]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, has.trans h.1, h.2⟩⟩
    rw [indicator_of_mem (mem_Ioi.2 (sub_pos.2 has)), Measure.restrict_apply' measurableSet_Ioc,
      hset]
    by_cases hsb : s ≤ b
    · rw [indicator_of_mem (mem_Ioc.2 ⟨has, hsb⟩)]
    · rw [indicator_of_notMem (notMem_Ioc_of_gt (not_le.1 hsb)),
        Ioc_eq_empty (not_lt.2 (not_le.1 hsb).le), measure_empty]
  · rw [indicator_of_notMem (mt mem_Ioi.1 (by simpa using has)),
      indicator_of_notMem (notMem_Ioc_of_le (not_lt.1 has))]

end TauCeti
