/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.StoppedPath
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Example: convergence of stopped paths does not imply convergence of the paths

`MeasureTheory.TendstoInDistribution.of_forall_stopAt_of_dist_symm_le` deduces the convergence of
random paths from that of the paths stopped at every `a < 1`, under an assumption on the reversed
paths. This assumption cannot be dropped, even for deterministic paths: the path that is `0` before
the time `1 - 1 / n` and then increases linearly to `1` converges to `0` when stopped at any
`a < 1`, but takes the value `1` at the time `1`.
-/

public section

open Filter MeasureTheory TauCeti unitInterval
open scoped Topology

namespace TauCeti.Examples.StoppedPath

/-- The path that is `0` before the time `1 - 1 / n` and then increases linearly to `1`. For `n = 0`
it is constant equal to `1`. -/
noncomputable def ramp (n : ℕ) : C(I, ℝ) where
  toFun t := max 0 (1 - n * (1 - t))

theorem ramp_apply (n : ℕ) (t : I) : ramp n t = max 0 (1 - n * (1 - t : ℝ)) := (rfl)

/-- Stopped at any `a < 1`, the deterministic paths `ramp n` converge in distribution to `0`. -/
theorem tendstoInDistribution_stopAt_ramp {a : I} (ha : a < 1) :
    TendstoInDistribution (fun n (_ : Unit) ↦ stopAt a (ramp n)) atTop
      (fun _ : Unit ↦ stopAt a 0) (fun _ ↦ .dirac ()) (.dirac ()) := by
  refine TendstoInDistribution.const_const.congr' (X := fun _ _ ↦ stopAt a 0)
    (fun _ ↦ aemeasurable_const) ?_ .rfl
  have ha' : (0 : ℝ) < 1 - a := sub_pos.2 (Subtype.coe_lt_coe.2 ha)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ha').eventually_ge_atTop 1] with n hn
  refine .of_forall fun _ ↦ ContinuousMap.ext fun t ↦ ?_
  have ht : ((min t a : I) : ℝ) ≤ a := Subtype.coe_le_coe.2 (min_le_right t a)
  rw [stopAt_apply, stopAt_apply, ramp_apply, zero_apply, eq_comm, max_eq_left_iff]
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]

/-- The deterministic paths `ramp n` do not converge in distribution to `0`: their values at the
time `1` are `1`. -/
theorem not_tendstoInDistribution_ramp :
    ¬ TendstoInDistribution (fun n (_ : Unit) ↦ ramp n) atTop (fun _ : Unit ↦ 0)
      (fun _ ↦ .dirac ()) (.dirac ()) := by
  intro h
  have h1 (n : ℕ) : ramp n 1 = 1 := by simp [ramp_apply]
  have h0 := h.continuous_comp (g := fun f : C(I, ℝ) ↦ f 1) (by fun_prop)
  simp only [Function.comp_def, h1, zero_apply] at h0
  have h01 := tendstoInDistribution_unique _ h0
    (.const_const : TendstoInDistribution _ _ (fun _ : Unit ↦ (1 : ℝ)) _ (.dirac ()))
  simp [dirac_eq_dirac_iff] at h01

end TauCeti.Examples.StoppedPath
