/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.MeanVariation.Basic

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Process.MeanVariation.Direction
import TauCeti.Probability.Process.MeanVariation.ForwardCombination
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.SimpleProcess.RightApproximation
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.Grid

/-!
# Bounded good integrators are locally quasimartingales

Let `Y` be a bounded process with right-continuous paths and values in a real Hilbert space `H`,
adapted to a right-continuous filtration. Suppose that `P(‖(V ●L Y) T‖ ≥ C₀) ≤ ε` for the elementary
integrals `(V ●L Y) T` of all simple processes `V` with values in the unit ball of the dual of `H`,
with one constant `C₀` which serves all `V`. Then `Y` is a quasimartingale once stopped at `ρ ∧ T`,
for a stopping time `ρ` with `P(ρ ≤ T) ≤ 5 ε`
(`MeasureTheory.StronglyAdapted.exists_isStoppingTime_isQuasimartingale`). A bound in probability on
the elementary integrals becomes a bound in expectation, at the cost of stopping. This is Theorem
2.1 of Beiglböck and Siorpaes, and the main step of their proof of the Bichteler–Dellacherie
theorem: good integrators are semimartingales.

The proof goes through the mean variation `stoppedMeanVariation Y 𝓕 P G ρ` of `Y` before `ρ` along
finite sets `G` of times, in three steps.

* For each grid `D n` of an increasing sequence exhausting `[⊥, T]`, there is a stopping time `ρ n`
  before which the mean variation of `Y` along `D n` is bounded, uniformly in `n`
  (`TauCeti.exists_isStoppingTime_stoppedMeanVariation_le`).
* These stopping times are replaced by a single one
  (`TauCeti.exists_isStoppingTime_forall_stoppedMeanVariation_le`). The `ρ n` need not have a
  useful limit, but there is a stopping time `ρ` whose indicators `1_{s < ρ}` are dominated,
  at the times `s ∈ D n`, by twice a convex combination of the `1_{s < ρ k}` with `k ≥ n`. As the
  mean variation along `D n` is controlled by the one along the finer grid `D k`, it is bounded
  before `ρ` along every `D n`.
* A process with bounded mean variation before `ρ` along the grids `D n` is a quasimartingale once
  stopped at `ρ ∧ T`
  (`MeasureTheory.StronglyAdapted.isQuasimartingale_stoppedProcess_of_stoppedMeanVariation_le`),
  since by right continuity the simple processes with endpoints in the grids suffice to test the
  quasimartingale property. This step holds in every Banach space.

## Main statements

* `MeasureTheory.StronglyAdapted.isQuasimartingale_stoppedProcess_of_stoppedMeanVariation_le`: a
  bounded right-continuous process with bounded mean variation before `ρ` along exhausting grids of
  `[⊥, T]` is a quasimartingale once stopped at `ρ ∧ T`.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_isQuasimartingale`: Theorem 2.1 of
  Beiglböck–Siorpaes, for processes with values in a Hilbert space.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014), Theorem 2.1.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/BichtelerDellacherie/Main.lean` by Rémy Degenne, declaration
`exists_isStoppingTime_isQuasimartingale`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ι → Ω → E} {K C : ℝ}
  {D : ℕ → Finset ι} {T : ι}

/-- **Bounded mean variation along grids gives a quasimartingale.** Let `Y` be an adapted process
with right-continuous paths in a Banach space, bounded on `[⊥, T]`, and let `D n` be finite subsets
of `[⊥, T]` containing `T`, such that every interval `[t, b)` with `t ≤ T` contains a point of `D n`
for `n` large; see `TauCeti.exists_grids`. If the mean variation of `Y` before the stopping time `ρ`
along `D n` is bounded uniformly in `n`, then `Y` stopped at `ρ ∧ T` is a quasimartingale. -/
theorem
    _root_.MeasureTheory.StronglyAdapted.isQuasimartingale_stoppedProcess_of_stoppedMeanVariation_le
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} (hY : StronglyAdapted 𝓕 Y)
    (hYK : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Y t ω‖ ≤ K) (hY_rc : ∀ ω, IsRightContinuous (Y · ω))
    (hDT : ∀ n, ∀ s ∈ D n, s ≤ T) (hTD : ∀ n, T ∈ D n)
    (hD : ∀ t ≤ T, ∀ b, t < b → ∀ᶠ n in atTop, ∃ d ∈ D n, d ∈ Set.Ico t b)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ)
    (hC : ∀ n, stoppedMeanVariation Y 𝓕 P (D n) ρ ≤ C) :
    IsQuasimartingale 𝓕 (stoppedProcess Y fun ω ↦ min (ρ ω) T) P := by
  borelize ι
  have hstop {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) :
      StronglyAdapted 𝓕 (stoppedProcess Y σ) :=
    (hY.isStronglyProgressive_of_isRightContinuous hY_rc).stronglyAdapted_stoppedProcess hσ
  have hZ := hstop (hρ.min_const T)
  refine ⟨hZ, fun t ↦ ?_, fun t ↦ ⟨C + 2 * K * P.real Set.univ, fun V hV ↦ ?_⟩⟩
  · refine .of_bound ((hZ t).mono (𝓕.le t)).aestronglyMeasurable K (hYK.mono fun ω hω ↦ ?_)
    exact stoppedProcess_mem (s := {y | ‖y‖ ≤ K})
      (fun u hu ↦ hω u (WithTop.coe_le_coe.1 (hu.trans (min_le_right _ _)))) t
  -- the integral up to `t` of the process stopped at `ρ ∧ T` is the integral up to `T` of the
  -- process stopped at `ρ ∧ t`
  have hρt := hρ.min_const t
  have h_eq : (V ●L stoppedProcess Y fun ω ↦ min (ρ ω) T) t =
      (V ●L stoppedProcess Y fun ω ↦ min (ρ ω) t) T := by
    ext ω
    simp only [SimpleProcess.integralEval, ← SimpleProcess.stoppedProcess_integral,
      stoppedProcess_apply]
    rw [min_left_comm, min_comm (t : WithTop ι), ← min_left_comm]
  rw [h_eq]
  refine SimpleProcess.integral_integral_le_of_forall_grid (g := fun _ ↦ K) (integrable_const K)
    (fun s _ ↦ ((hstop hρt s).mono (𝓕.le s)).aestronglyMeasurable)
    (fun s hs ↦ hYK.mono fun ω hω ↦ ?_) (.of_forall fun ω ↦ (hY_rc ω).stoppedProcess) hTD hD
    (fun n W hW hW1 ↦ ?_) V hV
  · rw [stoppedProcess_apply]
    exact hω _ (WithTop.untopA_le ((min_le_left _ _).trans (WithTop.coe_le_coe.2 hs)))
  · refine (integral_integral_stoppedProcess_le
      (fun s _ ↦ ((hY s).mono (𝓕.le s)).aestronglyMeasurable) hYK hρt W (fun u hu ↦ ?_) (hDT n)
      hW1).trans (add_le_add_left ?_ _)
    · obtain ⟨p, hp, rfl | rfl⟩ := SimpleProcess.mem_endpoints.1 hu
      exacts [(hW p hp).1, (hW p hp).2]
    · exact (stoppedMeanVariation_mono (.of_forall fun ω ↦ min_le_left _ _)).trans (hC n)

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] {ε : ℝ≥0∞}

/-- **Bounded good integrators are locally quasimartingales** (Beiglböck–Siorpaes, Theorem 2.1).
Let `Y` be a process with right-continuous paths in a real Hilbert space, adapted to a
right-continuous filtration and bounded on `[⊥, T]`. Suppose that for every simple process `V` with
values in the unit ball of the dual, the elementary integral `(V ●L Y) T` has norm at least `C₀` on
a set of measure at most `ε`. Then there is a stopping time `ρ`, with `ρ ≤ T` on a set of measure at
most `5 ε`, such that `Y` stopped at `ρ ∧ T` is a quasimartingale. -/
theorem _root_.MeasureTheory.StronglyAdapted.exists_isStoppingTime_isQuasimartingale
    [SecondCountableTopology ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Y : ι → Ω → H}
    (hY : StronglyAdapted 𝓕 Y) (hYK : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖Y t ω‖ ≤ K)
    (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) {C₀ : ℝ}
    (hε : ∀ V : SimpleProcess (H →L[ℝ] ℝ) 𝓕, (∀ t ω, ‖V t ω‖ ≤ 1) →
      P {ω | C₀ ≤ ‖(V ●L Y) T ω‖} ≤ ε) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ 5 * ε ∧
      IsQuasimartingale 𝓕 (stoppedProcess Y fun ω ↦ min (ρ ω) T) P := by
  obtain ⟨D, hD_mono, hDT, hTD, hD⟩ := exists_grids T
  have hYK' (n : ℕ) (s : ι) (hs : s ∈ D n) : ∀ᵐ ω ∂P, ‖Y s ω‖ ≤ max K 0 :=
    hYK.mono fun ω hω ↦ (hω s (hDT n s hs)).trans (le_max_left _ _)
  -- a stopping time for each grid
  choose ρs hρs hρsP hρsC using fun n ↦
    exists_isStoppingTime_stoppedMeanVariation_le (fun s _ ↦ hY s) (le_max_right K 0) (hYK' n)
      (le_max_right C₀ 0)
      (fun V hV ↦ (measure_mono fun ω hω ↦ (le_max_left C₀ 0).trans hω).trans (hε V hV)) (hDT n)
  have hρsT (n : ℕ) : {ω | ρs n ω ≤ T} ⊆ {ω | ρs n ω < ⊤} :=
    fun ω hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top T)
  -- a stopping time for all grids
  obtain ⟨ρ, hρ, hρP, hρC⟩ := exists_isStoppingTime_forall_stoppedMeanVariation_le
    (fun n s _ ↦ ((hY s).mono (𝓕.le s)).aestronglyMeasurable) (le_max_right K 0) hYK' hD_mono hDT
    hρs (fun n ↦ (measure_mono (hρsT n)).trans (hρsP n)) hρsC
  exact ⟨ρ, hρ, hρP,
    hY.isQuasimartingale_stoppedProcess_of_stoppedMeanVariation_le hYK hY_rc hDT hTD hD hρ hρC⟩

end TauCeti
