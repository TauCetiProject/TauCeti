/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.Mostly

/-!
# Check: mostly Legendrian subsets of a contact line

On a contact manifold of dimension one without boundary, such as the line, a mostly Legendrian
subset is closed and discrete, so `{0} ∪ {1 / (k + 1) | k : ℕ}` is closed but not mostly Legendrian.

## References

* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Definition 1.7 and Example 1.9.
-/

public section

open Filter Module Set Topology
open scoped Manifold

namespace TauCeti.Examples.MostlyLegendrian

/-- The set `{0} ∪ {1 / (k + 1) | k : ℕ}`, a convergent sequence with its limit, is closed. -/
theorem isClosed_insert_zero_range :
    IsClosed (insert 0 (range fun k : ℕ ↦ 1 / ((k : ℝ) + 1))) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

/-- **A convergent sequence with its limit is not mostly Legendrian on a line.** The set
`{0} ∪ {1 / (k + 1) | k : ℕ}` is closed (`isClosed_insert_zero_range`), but it is not discrete at
`0`. -/
theorem not_isMostlyLegendrian_insert_zero_range
    (D : Π x : ℝ, Submodule ℝ (TangentSpace 𝓘(ℝ) x)) :
    ¬ IsMostlyLegendrian D (insert 0 (range fun k : ℕ ↦ 1 / ((k : ℝ) + 1))) := by
  rw [isMostlyLegendrian_iff_of_finrank_eq_one (finrank_self ℝ)]
  rintro ⟨-, h⟩
  obtain ⟨U, hU, hUA⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 h 0 (mem_insert _ _)
  have h0 : (0 : ℝ) ∈ U := (hUA.superset (mem_singleton 0)).1
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_mem
    (hU.mem_nhds h0)).exists
  exact (Nat.one_div_pos_of_nat (α := ℝ) (n := k)).ne'
    (hUA.subset ⟨hk, mem_insert_of_mem _ (mem_range_self k)⟩)

end TauCeti.Examples.MostlyLegendrian
