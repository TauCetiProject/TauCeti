/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Basic

import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Continuity of evaluations on the càdlàg paths of the unit interval

Evaluation at a time `t` of the unit interval is J1 continuous at a path `f` exactly when `t = 1`
or `f` is continuous at `t` (`TauCeti.CadlagUnit.continuousAt_eval_iff`). The final time is an
exception because time changes of the unit interval fix it: evaluation at `1` is continuous even at
paths that jump there, in contrast with the half-line (`TauCeti.Cadlag.continuousAt_eval_iff`). At
the initial time every path is continuous, so evaluation at `0` is continuous everywhere.

Consequently, J1 convergence of paths gives convergence of their values at the final time and at
every time where the limit is continuous.

At a time where the path may jump, the smaller of its value and its left limit is still jointly
lower semicontinuous in the path and the time
(`TauCeti.CadlagUnit.lowerSemicontinuous_min_leftLim`).

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 12.5(i), p. 134.
-/

public section

open Filter Set Topology
open scoped NNReal unitInterval

namespace TauCeti.CadlagUnit

variable {E : Type*} [PseudoEMetricSpace E] {f : CadlagUnit E} {t : I}

/-- If a path is continuous at `t`, evaluation at `t` is J1 continuous at it. -/
private theorem continuousAt_eval_of_continuousAt (hf : ContinuousAt f t) :
    ContinuousAt (fun g : CadlagUnit E ↦ g t) f := by
  simpa [Function.comp_def] using
    (Cadlag.continuousAt_eval_iff.2 (Cadlag.continuousAt_coe_extendUnit_iff.2 hf)).comp
      Cadlag.continuous_extendUnit.continuousAt

/-- Before the final time, continuity of evaluation at `t` forces the path to be continuous at
`t`. -/
private theorem continuousAt_of_continuousAt_eval (ht : t ≠ 1)
    (h : ContinuousAt (fun g : CadlagUnit E ↦ g t) f) : ContinuousAt f t := by
  have ht1 : unitInterval.toNNReal t < 1 :=
    unitInterval.toNNReal_lt_one_iff.2 (unitInterval.lt_one_iff_ne_one.2 ht)
  -- The half-line path `y` follows `f` before time `1` and then stays at the left limit of `f`.
  let x := Cadlag.extendUnit f
  let y := Cadlag.concat 1 x (Cadlag.const (Function.leftLim x 1))
  have hyf : Cadlag.restrictUnit 1 (Cadlag.concat 1 y (Cadlag.const (x 1))) = f := by
    rw [Cadlag.concat_concat_self, Cadlag.concat_const_eq_stop, Cadlag.restrictUnit_stop,
      Cadlag.restrictUnit_one_extendUnit]
  -- Replacing the final value does not affect evaluation at `t`, so evaluation at `t` is
  -- continuous at `y`.
  have hy : ContinuousAt (fun z : Cadlag E ↦ z (unitInterval.toNNReal t)) y := by
    have hc : ContinuousAt (fun z : Cadlag E ↦
        Cadlag.restrictUnit 1 (Cadlag.concat 1 z (Cadlag.const (x 1)))) y :=
      (Cadlag.continuousAt_restrictUnit_concat
        (Cadlag.continuousAt_coe_concat_const_leftLim 1 x)).comp
        (f := fun z ↦ (z, Cadlag.const (x 1))) (by fun_prop)
    simpa [Function.comp_def, ht1] using ContinuousAt.comp (g := fun g : CadlagUnit E ↦ g t)
      (by rwa [hyf]) hc
  have hft : (fun s : I ↦ y (unitInterval.toNNReal s)) =ᶠ[𝓝 t] f := by
    filter_upwards [Iio_mem_nhds (unitInterval.lt_one_iff_ne_one.2 ht)] with s hs
    simp [y, x, unitInterval.toNNReal_lt_one_iff.2 (mem_Iio.1 hs)]
  exact ((Cadlag.continuousAt_eval_iff.1 hy).comp
    unitInterval.toNNReal_continuous.continuousAt).congr hft

/-- **Continuity of evaluations on the unit interval.** Evaluation at `t` is J1 continuous at a path
exactly when `t` is the final time or the path is continuous at `t`. -/
@[simp] theorem continuousAt_eval_iff :
    ContinuousAt (fun g : CadlagUnit E ↦ g t) f ↔ t = 1 ∨ ContinuousAt f t := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun ht ↦ continuousAt_of_continuousAt_eval ht h, ?_⟩
  rintro (rfl | hf)
  · exact continuous_eval_one.continuousAt
  · exact continuousAt_eval_of_continuousAt hf

/-- For paths valued in a linear order, the smaller of the value and the left limit of a path at a
time is a jointly lower semicontinuous function of the path and the time. -/
theorem lowerSemicontinuous_min_leftLim [LinearOrder E] [OrderClosedTopology E] :
    LowerSemicontinuous
      fun p : CadlagUnit E × I ↦ min (Function.leftLim p.1 p.2) (p.1 p.2) := by
  have hcont : Continuous fun p : CadlagUnit E × I ↦
      (Cadlag.extendUnit p.1, unitInterval.toNNReal p.2) :=
    Cadlag.continuous_extendUnit.prodMap unitInterval.toNNReal_continuous
  have h := (Cadlag.lowerSemicontinuous_min_leftLim (E := E)).comp hcont
  simpa [Function.comp_def] using h

end TauCeti.CadlagUnit
