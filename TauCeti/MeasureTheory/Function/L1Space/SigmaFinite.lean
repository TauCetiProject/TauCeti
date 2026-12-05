/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# σ-finiteness from an integrable function

An integrable function that is nonzero almost everywhere forces its measure to be σ-finite.
In particular, an integrable exponential supplies the σ-finiteness needed for product integrals
in the Chernoff bound for empirical averages.
-/

public section

namespace MeasureTheory

/-- A measure carrying an integrable function that is nonzero almost everywhere is σ-finite. -/
theorem Integrable.sigmaFinite_of_ae_ne_zero {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} (hf : Integrable f μ)
    (hzero : ∀ᵐ x ∂μ, f x ≠ 0) : SigmaFinite μ := by
  refine Measure.sigmaFinite_of_countable (S := insert {x | f x = 0}
    (Set.range fun k : ℕ ↦ {x | 1 / ((k : ℝ) + 1) ≤ ‖f x‖}))
    ((Set.countable_range _).insert _) ?_ ?_
  · intro s hs
    rcases hs with rfl | ⟨k, rfl⟩
    · have hnull : μ {x | f x = 0} = 0 := by simpa only [ae_iff, not_not] using hzero
      simp [hnull]
    · exact hf.measure_norm_ge_lt_top Nat.one_div_pos_of_nat
  · refine Set.sUnion_eq_univ_iff.2 fun x ↦ ?_
    by_cases hx : f x = 0
    · exact ⟨_, Set.mem_insert _ _, hx⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
      exact ⟨_, Set.mem_insert_of_mem _ ⟨k, rfl⟩, hk.le⟩

end MeasureTheory
