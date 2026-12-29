/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Occupation.Approximation
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
import TauCeti.Probability.Process.SkorokhodSpace.Extrema

/-!
# The occupation approximation of the local time at the supremum

For a real càdlàg path `x`, a time `t` and `ε`, the *occupation approximation*
`TauCeti.supApprox ε x t = ε⁻¹ Leb {s ∈ [0, t] | S s - x s < ε}` measures the time spent before
`t` within `ε` of the running supremum `S = TauCeti.Cadlag.runningSup x`. For a spectrally
positive stable process, the drawdown `S - x` has a local time at `0`, and with the
normalization of Duquesne and Le Gall it is the limit in probability of `supApprox ε x t` as
`ε → 0` (Duquesne–Le Gall, Lemma 1.1.3). The approximation `supApprox` is the occupation
approximation `TauCeti.occupationApprox` of the drawdown, and inherits most of its properties. For a
path with no downward jump at `t` (`leftLim x t ≤ x t`), read on the path reversed at `t`, the same
quantity is the occupation approximation of the height process
(`TauCeti.heightApprox_eq_supApprox_reverseAt`).

This file proves the deterministic properties of the approximation, valid on every path:

* it reads the path on `[0, t]` only (`TauCeti.supApprox_congr`), so it is unchanged by stopping
  the path at `t` (`TauCeti.supApprox_stop`);
* it is Borel measurable in the path (`TauCeti.measurable_supApprox`);
* it is nonnegative, at most `t / ε` for `ε ≥ 0`, and zero for `ε ≤ 0` or at time `0`.

## Main declarations

* `TauCeti.supApprox`: the occupation approximation.
* `TauCeti.supApprox_stop`, `TauCeti.supApprox_congr`: it reads the path before `t`.
* `TauCeti.measurable_supApprox`: measurability in the path.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, Lemma 1.1.3, p. 23.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti

open Cadlag

/-- The **occupation approximation** of the local time at the supremum,
`ε⁻¹ Leb {s ∈ [0, t] | S s - x s < ε}`, for a real càdlàg path `x` with running supremum `S`:
the occupation approximation (`TauCeti.occupationApprox`) of the drawdown `S - x`. Times are read
on `ℝ` with Lebesgue measure. It is `0` when `ε ≤ 0` (`TauCeti.supApprox_of_nonpos`). -/
noncomputable def supApprox (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : ℝ :=
  occupationApprox ε (fun s ↦ x.runningSup s - x s) t

variable {ε : ℝ} {x y : Cadlag ℝ} {t : ℝ≥0}

theorem supApprox_def (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    supApprox ε x t = occupationApprox ε (fun s ↦ x.runningSup s - x s) t := (rfl)

/-- For `ε ≤ 0` the path is never within `ε` of its running supremum, so the approximation
vanishes. -/
theorem supApprox_of_nonpos (hε : ε ≤ 0) (x : Cadlag ℝ) (t : ℝ≥0) : supApprox ε x t = 0 :=
  occupationApprox_of_nonpos (fun _ _ ↦ sub_nonneg.2 (x.self_le_runningSup _)) hε

@[simp] theorem supApprox_zero_left (x : Cadlag ℝ) (t : ℝ≥0) : supApprox 0 x t = 0 :=
  occupationApprox_zero_left _ t

/-- At time `0` the interval `[0, 0]` is a single point, of Lebesgue measure zero. -/
@[simp] theorem supApprox_zero_right (ε : ℝ) (x : Cadlag ℝ) : supApprox ε x 0 = 0 :=
  occupationApprox_zero_right ε _

theorem supApprox_nonneg (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : 0 ≤ supApprox ε x t :=
  occupationApprox_nonneg (fun _ _ ↦ sub_nonneg.2 (x.self_le_runningSup _)) ε

/-- The occupation approximation at time `t` is at most `t / ε`. -/
theorem supApprox_le_div (hε : 0 ≤ ε) (x : Cadlag ℝ) (t : ℝ≥0) :
    supApprox ε x t ≤ t / ε :=
  occupationApprox_le_div hε _ t

/-- The occupation approximation at time `t` depends only on the path on `[0, t]`. -/
theorem supApprox_congr (h : ∀ s ≤ t, x s = y s) (ε : ℝ) :
    supApprox ε x t = supApprox ε y t :=
  occupationApprox_congr
    (fun s hs ↦ by rw [h s hs, runningSup_congr fun r hr ↦ h r (hr.trans hs)]) ε

/-- Stopping the path at a time `u ≥ t` does not change the occupation approximation at `t`. -/
theorem supApprox_stop_of_le {u : ℝ≥0} (htu : t ≤ u) (ε : ℝ) (x : Cadlag ℝ) :
    supApprox ε (stop u x) t = supApprox ε x t :=
  supApprox_congr (fun s hst ↦ by rw [stop_apply, min_eq_left (hst.trans htu)]) ε

/-- The occupation approximation at time `t` reads the path on `[0, t]` only. -/
@[simp] theorem supApprox_stop (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    supApprox ε (stop t x) t = supApprox ε x t :=
  supApprox_stop_of_le le_rfl ε x

/-- The occupation approximation at a fixed time is Borel measurable in the path. -/
theorem measurable_supApprox (ε : ℝ) (t : ℝ≥0) :
    Measurable fun x : Cadlag ℝ ↦ supApprox ε x t :=
  measurable_occupationApprox ((measurable_eval₂.comp ((continuous_runningSup.measurable.comp
    measurable_fst).prodMk measurable_snd)).sub measurable_eval₂) ε t

end TauCeti
