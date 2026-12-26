/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Semicontinuity.Lindelof

/-!
# Monotone convergence for directed families of lower semicontinuous functions

On a hereditarily Lindelöf space the pointwise supremum of lower semicontinuous functions
is realized by a countable subfamily (`exists_countable_lowerSemicontinuous_isLUB`). Taking finite
suprema restores directedness, so Mathlib's countable monotone convergence theorem applies.
This allows integration of suprema over all finite partitions of an interval.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- The Lebesgue integral commutes with directed suprema of lower semicontinuous functions
on a hereditarily Lindelöf space, even when the index type is uncountable. -/
theorem lintegral_iSup_directed_of_lowerSemicontinuous {X ι : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {f : ι → X → ℝ≥0∞} (hf : ∀ i, LowerSemicontinuous (f i))
    (hd : Directed (· ≤ ·) f) :
    ∫⁻ x, ⨆ i, f i x ∂μ = ⨆ i, ∫⁻ x, f i x ∂μ := by
  classical
  cases isEmpty_or_nonempty ι
  · simp
  refine le_antisymm ?_ (iSup_lintegral_le f)
  obtain ⟨C, hsub, hC, hsup⟩ := exists_countable_lowerSemicontinuous_isLUB
    (Set.forall_mem_range.mpr hf) (isLUB_iSup (f := f))
  choose k hk using fun u : C ↦ hsub u.property
  have : Countable C := hC.to_subtype
  let g (s : Finset C) (x : X) := ⨆ i ∈ s, f (k i) x
  have heq (x : X) : (⨆ i, f i x) = ⨆ s, g s x := by
    rw [← iSup_apply, ← hsup.sSup_eq, sSup_eq_iSup', iSup_apply]
    simp only [g, hk]
    exact iSup_eq_iSup_finset _
  have hm : Monotone g := fun _ _ h x ↦
    iSup₂_le fun i hi ↦ le_iSup₂_of_le i (h hi) le_rfl
  have hg (s : Finset C) : Measurable (g s) :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ (hf (k i)).measurable
  simp_rw [heq]
  rw [lintegral_iSup_directed_of_measurable hg hm.directed_le]
  refine iSup_le fun s ↦ ?_
  obtain ⟨j, hj⟩ := hd.finset_le (s.image k)
  refine le_iSup_of_le j (lintegral_mono fun x ↦ ?_)
  exact iSup₂_le fun i hi ↦ hj _ (Finset.mem_image_of_mem _ hi) x

end MeasureTheory
