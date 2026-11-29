/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weighted absolute coefficient sums under reindexing
-/

public section

open scoped ENNReal

namespace Finsupp

/-- Combining integer coefficients over a map of index sets does not increase the weighted sum
of their absolute values. -/
theorem sum_natAbs_mul_mapDomain_le {A B : Type*}
    (p : A → B) (c : A →₀ ℤ) (w : B → ℝ≥0∞) :
    (c.mapDomain p).sum (fun b i ↦ (i.natAbs : ℝ≥0∞) * w b) ≤
      c.sum (fun a i ↦ (i.natAbs : ℝ≥0∞) * w (p a)) := by
  classical
  let s := c.support
  rw [Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ (fun _ _ ↦ by simp)]
  calc
    _ ≤ ∑ b ∈ s.image p, ∑ a ∈ s.filter (fun a ↦ p a = b),
          ((c a).natAbs : ℝ≥0∞) * w (p a) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hs : c.mapDomain p b = ∑ a ∈ s.filter (fun a ↦ p a = b), c a := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
        simp only [Finsupp.single_apply, s]
      rw [hs]
      have hw : ∀ a ∈ s.filter (fun a ↦ p a = b), w (p a) = w b :=
        fun a ha ↦ congrArg w (Finset.mem_filter.1 ha).2
      have hwSum : (∑ a ∈ s.filter (fun a ↦ p a = b), ((c a).natAbs : ℝ≥0∞) * w (p a)) =
          (∑ a ∈ s.filter (fun a ↦ p a = b), ((c a).natAbs : ℝ≥0∞)) * w b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a ha ↦ by rw [hw a ha])
      rw [hwSum]
      gcongr
      exact_mod_cast Int.natAbs_sum_le (s.filter (fun a ↦ p a = b)) c
    _ = _ := by
      unfold Finsupp.sum
      exact Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem p ha) _

end Finsupp
