/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict
import Mathlib.Topology.Order.Compact

/-!
# Continuous positive weights on compact sets

If a real weight `w` is continuous and positive on a compact set `K`, it has a positive lower
bound on `K`. Hence any measure `ν` restricted to `K` is at most a finite multiple of `ν` weighted
by `w` (`MeasureTheory.Measure.exists_restrict_le_smul_withDensity_ofReal`). As `w` is also bounded
above on `K`, the restriction of `ν` to `K` and its weighting by `w` are bounded by finite multiples
of each other
(`MeasureTheory.Measure.exists_withDensity_ofReal_le_smul_restrict_and_restrict_le_smul`).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [T2Space X]

/-- **A positive weight dominates the reference measure on compact sets.** If `w` is continuous
and positive on a compact set `K`, then `ν` restricted to `K` is at most a finite multiple of `ν`
with density `w`; the factor is the inverse of a positive lower bound for `w` on `K`. -/
theorem exists_restrict_le_smul_withDensity_ofReal (ν : Measure X) {w : X → ℝ} {K : Set X}
    (hK : IsCompact K) (hw : ContinuousOn w K) (hpos : ∀ x ∈ K, 0 < w x) :
    ∃ c ≠ ∞, ν.restrict K ≤ c • ν.withDensity fun x ↦ ENNReal.ofReal (w x) := by
  obtain ⟨a, ha, hwa⟩ := hK.exists_forall_le' hw hpos
  exact exists_restrict_le_smul_withDensity ν (ENNReal.ofReal_pos.2 ha).ne'
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal (hwa x hx))

/-- **A continuous positive weight is comparable to the reference measure on compact sets.** If `w`
is continuous and positive on a compact set `K`, then `ν` restricted to `K` and this restriction
with density `w` are bounded by a finite multiple of each other. -/
theorem exists_withDensity_ofReal_le_smul_restrict_and_restrict_le_smul (ν : Measure X) {w : X → ℝ}
    {K : Set X} (hK : IsCompact K) (hw : ContinuousOn w K) (hpos : ∀ x ∈ K, 0 < w x) :
    ∃ C : ℝ≥0, (ν.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w x)) ≤ C • ν.restrict K ∧
      ν.restrict K ≤ C • (ν.restrict K).withDensity fun x ↦ ENNReal.ofReal (w x) := by
  obtain ⟨c, hc, hle⟩ := (ν.restrict K).exists_restrict_le_smul_withDensity_ofReal hK hw hpos
  obtain ⟨D, hD⟩ := hK.bddAbove_image hw
  lift c to ℝ≥0 using hc
  rw [restrict_restrict hK.measurableSet, Set.inter_self] at hle
  refine ⟨max D.toNNReal c, ?_, hle.trans ?_⟩
  · calc (ν.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w x))
        ≤ (ν.restrict K).withDensity fun _ ↦ (D.toNNReal : ℝ≥0∞) :=
          withDensity_mono (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦
            ENNReal.ofReal_le_ofReal (hD (Set.mem_image_of_mem w hx)))
      _ = D.toNNReal • ν.restrict K := withDensity_const _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [ENNReal.smul_def]
    gcongr
    exact le_max_right _ _

end MeasureTheory.Measure
