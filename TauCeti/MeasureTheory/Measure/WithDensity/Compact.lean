/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Compact

/-!
# Weights bounded below on compact sets

If a real weight `w` is continuous and positive on a compact set `K`, it has a positive lower
bound on `K`. Hence any measure `ν` restricted to `K` is at most a finite multiple of `ν` weighted
by `w` (`MeasureTheory.Measure.exists_restrict_le_smul_withDensity_ofReal`).
-/

public section

open Set
open scoped ENNReal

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
  refine ⟨ENNReal.ofReal a⁻¹, ENNReal.ofReal_ne_top, le_iff.2 fun A hA ↦ ?_⟩
  rw [restrict_apply hA, smul_apply, smul_eq_mul, withDensity_apply _ hA]
  calc ν (A ∩ K) = ENNReal.ofReal a⁻¹ * ∫⁻ _ in A ∩ K, ENNReal.ofReal a ∂ν := by
        rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le),
          inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal a⁻¹ * ∫⁻ x in A, ENNReal.ofReal (w x) ∂ν := by
      refine mul_le_mul_right ?_ _
      exact (setLIntegral_mono' (hA.inter hK.measurableSet) fun x hx ↦
        ENNReal.ofReal_le_ofReal (hwa x hx.2)).trans (lintegral_mono_set inter_subset_left)

end MeasureTheory.Measure
