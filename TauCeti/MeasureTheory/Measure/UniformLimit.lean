/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Uniform limits of measure preserving maps

A uniform limit of measure preserving maps into a proper metric space, whose measure is finite on
compact sets, is measure preserving (`MeasureTheory.MeasurePreserving.of_tendstoUniformly`). No
continuity is assumed.

If the measures are infinite, pointwise convergence is not enough. On `[0, ∞)` with Lebesgue
measure, let `f n` translate `[0, n)` by `1`, move `[n, n + 1)` to `[0, 1)`, and fix all other
points. These maps preserve the measure. They converge pointwise to the translation by `1`, whose
range misses `[0, 1)`.

## The argument

If `f n` is within `ε` of `f`, then for every compact set `K` both `f ⁻¹' K ⊆ (f n) ⁻¹' K_ε` and
`(f n) ⁻¹' K ⊆ f ⁻¹' K_ε` hold for the closed `ε`-thickening `K_ε` of `K`. The measures of `K_ε` and
of `f ⁻¹' K_ε` tend to those of `K` and of `f ⁻¹' K` as `ε → 0`, so the two measures agree on
compact sets.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Y ι : Type*} [MeasurableSpace X] [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]

/-- **A uniform limit of measure preserving maps is measure preserving**, if the target is a proper
metric space with a measure which is finite on compact sets. -/
theorem MeasurePreserving.of_tendstoUniformly {l : Filter ι} [l.NeBot]
    {F : ι → X → Y} {f : X → Y} (hF : ∀ i, MeasurePreserving (F i) μ ν)
    (hf : TendstoUniformly F f l) : MeasurePreserving f μ ν := by
  -- Choose `F (i n)` within `1 / (n + 1)` of `f`; these converge uniformly along `atTop`.
  have hfm : Measurable f := by
    choose i hi using fun n : ℕ ↦
      (Metric.tendstoUniformly_iff.1 hf (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat).exists
    have hu : TendstoUniformly (fun n ↦ F (i n)) f atTop := by
      refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop N] with n hn x
      exact (hi n x).trans_le ((Nat.one_div_le_one_div hn).trans hN.le)
    exact measurable_of_tendsto_metrizable (fun n ↦ (hF (i n)).measurable)
      (tendsto_pi_nhds.2 fun x ↦ hu.tendsto_at x)
  have hmap (K : Set Y) (hK : IsClosed K) : μ.map f K = μ (f ⁻¹' K) :=
    Measure.map_apply hfm hK.measurableSet
  -- Each of the two measures of `K` is at most the other measure of any closed thickening of `K`.
  have hle₁ (K : Set Y) (hK : IsClosed K) (ε : ℝ) (hε : 0 < ε) :
      μ.map f K ≤ ν (cthickening ε K) := by
    obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.1 hf ε hε).exists
    rw [hmap K hK, ← (hF i).measure_preimage isClosed_cthickening.nullMeasurableSet]
    exact measure_mono fun x hx ↦
      mem_cthickening_of_dist_le _ (f x) _ _ hx (by rw [dist_comm]; exact (hi x).le)
  have hle₂ (K : Set Y) (hK : IsClosed K) (ε : ℝ) (hε : 0 < ε) :
      ν K ≤ μ.map f (cthickening ε K) := by
    obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.1 hf ε hε).exists
    rw [hmap _ isClosed_cthickening, ← (hF i).measure_preimage hK.nullMeasurableSet]
    exact measure_mono fun x hx ↦ mem_cthickening_of_dist_le _ (F i x) _ _ hx (hi x).le
  have : IsFiniteMeasureOnCompacts (μ.map f) := ⟨fun K hK ↦
    (hle₁ K hK.isClosed 1 one_pos).trans_lt hK.isBounded.cthickening.measure_lt_top⟩
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have key (K : Set Y) (hK : IsCompact K) : μ.map f K = ν K := le_antisymm
    (ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact hK).mono_left nhdsWithin_le_nhds)
      (mem_of_superset hpos fun ε hε ↦ hle₁ K hK.isClosed ε hε))
    (ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact hK).mono_left nhdsWithin_le_nhds)
      (mem_of_superset hpos fun ε hε ↦ hle₂ K hK.isClosed ε hε))
  refine ⟨hfm, Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_⟩
  rw [hU.measure_eq_iSup_isCompact, hU.measure_eq_iSup_isCompact]
  exact iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hK ↦ key K hK

end MeasureTheory
