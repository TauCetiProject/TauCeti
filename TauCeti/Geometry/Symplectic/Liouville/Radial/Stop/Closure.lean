/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.Stop.Strata

/-!
# The closure of the mixed stratum of a radial product stop

The mixed stratum and the whole product stop have equal closures exactly when the two sets
of unit directions are both nonempty or both empty. No closedness is assumed. The two axial
strata are reached at the two ends of the real factor of the mixed stratum, by the limits
`TauCeti.tendsto_prodDirection_atBot` and `TauCeti.tendsto_prodDirection_atTop`.
-/

public section

open Filter NormedSpace Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Radial

/-- The mixed stratum and the product stop have equal closures precisely when the two sets of
unit directions are either both nonempty or both empty. -/
theorem closure_image_prodDirection_eq_iff (s : Set E) (t : Set F) :
    closure (prodDirection '' ((Metric.sphere 0 1 ∩ s) ×ˢ (Metric.sphere 0 1 ∩ t) ×ˢ univ)) =
      closure (productStop s t) ↔
      ((Metric.sphere 0 1 ∩ s).Nonempty ↔ (Metric.sphere 0 1 ∩ t).Nonempty) := by
  rw [productStop_eq_union]
  constructor
  · intro h
    have hn := iff_of_eq (congrArg Set.Nonempty h)
    simp only [closure_nonempty_iff, image_nonempty, prod_nonempty_iff, union_nonempty,
      singleton_nonempty, univ_nonempty] at hn
    tauto
  · intro h
    refine Subset.antisymm (closure_mono subset_union_right)
      (closure_minimal (union_subset (union_subset ?_ ?_) subset_closure) isClosed_closure)
    · rintro ⟨x, z⟩ ⟨hx, (rfl : z = 0)⟩
      obtain ⟨y, hy⟩ := h.mp ⟨x, hx⟩
      have hn : ‖x‖ = 1 := by simpa using hx.1
      have hl := tendsto_prodDirection_atBot (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) y
      rw [normalize_eq_self_of_norm_eq_one hn] at hl
      exact mem_closure_of_tendsto hl (.of_forall fun r ↦ ⟨(x, y, r), ⟨hx, hy, trivial⟩, rfl⟩)
    · rintro ⟨z, y⟩ ⟨(rfl : z = 0), hy⟩
      obtain ⟨x, hx⟩ := h.mpr ⟨y, hy⟩
      have hn : ‖y‖ = 1 := by simpa using hy.1
      have hl := tendsto_prodDirection_atTop x (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
      rw [normalize_eq_self_of_norm_eq_one hn] at hl
      exact mem_closure_of_tendsto hl (.of_forall fun r ↦ ⟨(x, y, r), ⟨hx, hy, trivial⟩, rfl⟩)

end Radial
end TauCeti
