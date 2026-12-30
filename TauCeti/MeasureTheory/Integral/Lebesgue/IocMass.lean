/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.IntegratedCDF

/-!
# Integrals of affine functions on an interval through the masses of its subintervals

For every measure `m` on `ℝ`, the integrals over `(a, b]` of the distances to the two end points are
Lebesgue integrals of masses of subintervals:

`∫⁻ x in (a, b], (b - x) ∂m = ∫⁻ s in (a, b], m (a, s]` and
`∫⁻ x in (a, b], (x - a) ∂m = ∫⁻ s in (a, b], m (s, b]`.

They are the two hinge identities `MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio`
and `MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Ioi` for the restriction of `m` to
`(a, b]`, and need no finiteness of `m`. If `m (x, y]` is the increment `g y - g x` of a monotone
function `g`, the right-hand sides are the integrals of `g s - g a` and of `g b - g s`. This is how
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
is Tonelli's theorem; here it is the layer-cake formula.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- A function that vanishes on `s \ t` has the same integral over `s` as over `s ∩ t`. -/
private theorem setLIntegral_eq_setLIntegral_inter {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ENNReal} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hg : ∀ x ∈ s \ t, g x = 0) : ∫⁻ x in s, g x ∂μ = ∫⁻ x in s ∩ t, g x ∂μ := by
  rw [← lintegral_inter_add_sdiff g s ht, setLIntegral_eq_zero (hs.diff ht) hg, add_zero]

/-- The integral over `(a, b]` of the distance to `b` is the Lebesgue integral of the masses of the
intervals `(a, s]`. -/
theorem setLIntegral_Ioc_ofReal_const_sub (m : Measure ℝ) (a b : ℝ) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (b - x) ∂m = ∫⁻ s in Ioc a b, m (Ioc a s) := by
  have hmass (s : ℝ) (hs : s ∈ Iio b) : m.restrict (Ioc a b) (Iic s) = m (Ioc a s) := by
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (mem_Iio.1 hs).le]
  have hzero (s : ℝ) (hs : s ∈ Iic b \ Ioi a) : m (Ioc a s) = 0 := by
    rw [Ioc_eq_empty hs.2, measure_empty]
  rw [Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio, setLIntegral_congr_fun measurableSet_Iio
    hmass, setLIntegral_congr Iio_ae_eq_Iic,
    setLIntegral_eq_setLIntegral_inter measurableSet_Iic measurableSet_Ioi hzero, Iic_inter_Ioi]

/-- The integral over `(a, b]` of the distance to `a` is the Lebesgue integral of the masses of the
intervals `(s, b]`. -/
theorem setLIntegral_Ioc_ofReal_sub_const (m : Measure ℝ) (a b : ℝ) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (x - a) ∂m = ∫⁻ s in Ioc a b, m (Ioc s b) := by
  have hmass (s : ℝ) (hs : s ∈ Ioi a) : m.restrict (Ioc a b) (Ioi s) = m (Ioc s b) := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      sup_eq_right.2 (mem_Ioi.1 hs).le]
  have hzero (s : ℝ) (hs : s ∈ Ioi a \ Iic b) : m (Ioc s b) = 0 := by
    rw [Ioc_eq_empty fun hsb ↦ hs.2 hsb.le, measure_empty]
  rw [Measure.lintegral_ofReal_sub_eq_setLIntegral_Ioi, setLIntegral_congr_fun measurableSet_Ioi
    hmass, setLIntegral_eq_setLIntegral_inter measurableSet_Ioi measurableSet_Iic hzero,
    Ioi_inter_Iic]

end TauCeti
