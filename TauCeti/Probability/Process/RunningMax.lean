/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Probability.Process.Adapted
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Running maxima of processes indexed by the integers

For a process `f : ℤ → Ω → E`, the running maximum `TauCeti.runningMax f n ω` is the supremum
`⨆_{j ≤ n} ‖f j ω‖ₑ` of the extended norms up to time `n`, over the whole unbounded past. It is
the maximal function `fₙ★` of Doob's inequality and of the Gundy and Davis decompositions of
martingales indexed by `ℤ`. It takes values in `ℝ≥0∞`, so it is defined without any boundedness
assumption.

The running maximum is monotone in time and satisfies the one-step recursion
`runningMax f n = max (runningMax f (n - 1)) ‖f n‖ₑ`. For an adapted process it is measurable
with respect to the current level of the filtration. Along a path with a limit `l` at `-∞` it is
finite and tends to `‖l‖ₑ` at `-∞`, so that `‖l‖ₑ` and its increments add up to the running
maximum.

## Main declarations

* `TauCeti.runningMax`: the running maximum `⨆_{j ≤ n} ‖f j ω‖ₑ`.
* `TauCeti.runningMax_le_iff`: it is bounded by `c` iff every earlier norm is.
* `TauCeti.lt_runningMax_iff`: it exceeds `c` iff some earlier norm does.
* `TauCeti.runningMax_eq_max`: `runningMax f n = max (runningMax f (n - 1)) ‖f n‖ₑ`.
* `TauCeti.eLpNorm_le_eLpNorm_runningMax`: it bounds the `Lᵖ` norm of every earlier value.
* `TauCeti.measurable_runningMax`: for a strongly adapted process it is measurable at time `n`.
* `TauCeti.tendsto_runningMax_atBot`: along a path tending to `l` at `-∞` it tends to `‖l‖ₑ`.
* `TauCeti.runningMax_ne_top`: along such a path it is finite at every time.
* `TauCeti.eNorm_add_tsum_runningMax_sub`: along such a path,
  `‖l‖ₑ + ∑_{j ≤ n} (runningMax f j - runningMax f (j - 1)) = runningMax f n`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω E : Type*}

section ENorm

variable [ENorm E] {f : ℤ → Ω → E} {n : ℤ} {ω : Ω}

/-- The **running maximum** `⨆_{j ≤ n} ‖f j ω‖ₑ` of the extended norms of a process indexed by
`ℤ`, up to time `n` and over the whole unbounded past. -/
noncomputable def runningMax (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ j : {i : ℤ // i ≤ n}, ‖f j ω‖ₑ

theorem runningMax_def (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    runningMax f n ω = ⨆ j : {i : ℤ // i ≤ n}, ‖f j ω‖ₑ := (rfl)

/-- Every norm up to time `n` is bounded by the running maximum at time `n`. -/
theorem eNorm_le_runningMax {j : ℤ} (hj : j ≤ n) : ‖f j ω‖ₑ ≤ runningMax f n ω :=
  le_iSup (fun i : {i : ℤ // i ≤ n} ↦ ‖f i ω‖ₑ) ⟨j, hj⟩

@[simp]
theorem runningMax_le_iff {c : ℝ≥0∞} : runningMax f n ω ≤ c ↔ ∀ j ≤ n, ‖f j ω‖ₑ ≤ c := by
  simp [runningMax_def]

/-- The running maximum at time `n` exceeds `c` iff some norm up to time `n` does. -/
@[simp]
theorem lt_runningMax_iff {c : ℝ≥0∞} : c < runningMax f n ω ↔ ∃ j ≤ n, c < ‖f j ω‖ₑ := by
  simp [runningMax_def, lt_iSup_iff]

/-- The running maximum is monotone in time. -/
theorem monotone_runningMax (f : ℤ → Ω → E) (ω : Ω) : Monotone fun n ↦ runningMax f n ω :=
  fun _ _ hmn ↦ runningMax_le_iff.2 fun _ hj ↦ eNorm_le_runningMax (hj.trans hmn)

/-- The running maximum at time `n` is the larger of the running maximum at time `n - 1` and the
norm at time `n`. -/
theorem runningMax_eq_max (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    runningMax f n ω = max (runningMax f (n - 1) ω) ‖f n ω‖ₑ := by
  refine le_antisymm (runningMax_le_iff.2 fun j hj ↦ ?_)
    (max_le (monotone_runningMax f ω (by omega)) (eNorm_le_runningMax le_rfl))
  rcases hj.lt_or_eq with hj | rfl
  · exact le_max_of_le_left (eNorm_le_runningMax (by omega))
  · exact le_max_right _ _

/-- Every `Lᵖ` norm up to time `n` is bounded by the `Lᵖ` norm of the running maximum at time
`n`. -/
theorem eLpNorm_le_eLpNorm_runningMax [TopologicalSpace E] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {j : ℤ} (hj : j ≤ n) (hf : AEStronglyMeasurable (f j) μ) :
    eLpNorm (f j) p μ ≤ eLpNorm (runningMax f n) p μ :=
  eLpNorm_mono_eNorm hf fun _ ↦ (eNorm_le_runningMax hj).trans_eq (eNorm_eq_self _).symm

end ENorm

section ContinuousENorm

variable [TopologicalSpace E] [ContinuousENorm E] {f : ℤ → Ω → E} {ω : Ω} {l : E}

/-- The running maximum of a strongly adapted process is measurable with respect to the current
level of the filtration. -/
theorem measurable_runningMax {m : MeasurableSpace Ω} {F : Filtration ℤ m}
    (hf : StronglyAdapted F f) (n : ℤ) : Measurable[F n] (runningMax f n) := by
  simp_rw [funext (runningMax_def f n)]
  exact Measurable.iSup fun j ↦ ((hf j).mono (F.mono j.property)).eNorm

/-- Along a path tending to `l` at `-∞`, the running maximum tends to `‖l‖ₑ` at `-∞`. -/
theorem tendsto_runningMax_atBot (hl : Tendsto (fun n ↦ f n ω) atBot (𝓝 l)) :
    Tendsto (fun n ↦ runningMax f n ω) atBot (𝓝 ‖l‖ₑ) := by
  convert tendsto_atBot_iInf (monotone_runningMax f ω)
  rw [← hl.eNorm.limsup_eq, atBot_basis.limsup_eq_iInf_iSup]
  simp [runningMax_def, iSup_subtype']

/-- Along a path tending to `l` at `-∞`, the limit `‖l‖ₑ` and the increments of the running
maximum up to time `n` add up to the running maximum at time `n`. -/
theorem eNorm_add_tsum_runningMax_sub (hl : Tendsto (fun n ↦ f n ω) atBot (𝓝 l)) (n : ℤ) :
    ‖l‖ₑ + ∑' j : {k : ℤ // k ≤ n}, (runningMax f j ω - runningMax f (j - 1) ω) =
      runningMax f n ω :=
  ENNReal.add_tsum_sub_eq_of_monotone (monotone_runningMax f ω) (tendsto_runningMax_atBot hl) n

end ContinuousENorm

/-- Along a path with a limit at `-∞`, the running maximum is finite at every time. -/
theorem runningMax_ne_top [SeminormedAddCommGroup E] {f : ℤ → Ω → E} {ω : Ω} {l : E}
    (hl : Tendsto (fun n ↦ f n ω) atBot (𝓝 l)) (n : ℤ) : runningMax f n ω ≠ ∞ := by
  -- The running maximum is below `‖l‖ₑ + 1` up to some time `k`, and grows by finite steps.
  obtain ⟨k, hk⟩ := ((tendsto_runningMax_atBot hl).eventually
    (gt_mem_nhds (ENNReal.lt_add_right eNorm_ne_top one_ne_zero))).exists_forall_of_atBot
  rcases le_total n k with hnk | hkn
  · exact ((monotone_runningMax f ω hnk).trans_lt ((hk k le_rfl).trans_le le_top)).ne
  induction n, hkn using Int.leInduction with
  | base => exact ((hk k le_rfl).trans_le le_top).ne
  | succ n _ ih =>
    rw [runningMax_eq_max, add_sub_cancel_right]
    exact max_ne_top ih eNorm_ne_top

end TauCeti
