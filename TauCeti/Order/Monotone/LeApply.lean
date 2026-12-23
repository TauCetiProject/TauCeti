/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max

/-!
# Monotone maps moving the points below a bound to the right

Let `φ` be a monotone self-map of a linear order with values in `Set.Iic T`, such that `s ≤ φ s`
for `s ≤ T`. For instance, `φ` may first replace `s` by `min s T`, and then round up in `Set.Iic T`.
For `s > T` the inequality `s ≤ φ s` fails, but `φ` is constant after such an `s`. Hence `s ≤ φ s`
holds as soon as `φ s < φ t` for some `t` (`Monotone.le_apply_of_apply_lt_apply`).

This is the condition under which the endpoints of a simple process can be moved along `φ` without
losing any of its intervals, see `TauCeti.SimpleProcess.mapTime`.

The main example is rounding up to a finite set `D` containing `T`, that is sending `s` to the least
point of `D` above `min s T`. This is a monotone map (`TauCeti.exists_monotone_isLeast`).
-/

public section

/-- A monotone map with values in `Set.Iic T` which moves the points of `Set.Iic T` to the right
only fails to move a point to the right if it is constant after that point. -/
theorem Monotone.le_apply_of_apply_lt_apply {ι : Type*} [LinearOrder ι] {φ : ι → ι} {T : ι}
    (hφ : Monotone φ) (hφT : ∀ s, φ s ≤ T) (hle : ∀ s ≤ T, s ≤ φ s) ⦃s t : ι⦄ (h : φ s < φ t) :
    s ≤ φ s := by
  refine hle s (not_lt.1 fun hTs ↦ h.not_ge ?_)
  exact (hφT t).trans ((hle T le_rfl).trans (hφ hTs.le))

namespace TauCeti

/-- **Rounding up to a finite set** `D`: for `T ∈ D`, there is a monotone map sending every `s` to
the least point of `D` above `min s T`. -/
theorem exists_monotone_isLeast {ι : Type*} [LinearOrder ι] {D : Finset ι} {T : ι}
    (hT : T ∈ D) :
    ∃ φ : ι → ι, Monotone φ ∧ ∀ s, IsLeast (↑D ∩ Set.Ici (min s T)) (φ s) := by
  have h (s : ι) : ∃ x, IsLeast (↑D ∩ Set.Ici (min s T)) x := by
    have hne : (D.filter fun d ↦ min s T ≤ d).Nonempty :=
      ⟨T, Finset.mem_filter.2 ⟨hT, min_le_right _ _⟩⟩
    have := Finset.isLeast_min' _ hne
    rw [Finset.coe_filter] at this
    exact ⟨_, this⟩
  choose φ hφ using h
  exact ⟨φ, fun s t hst ↦ (hφ s).2
    ⟨(hφ t).1.1, (min_le_min_right T hst).trans (hφ t).1.2⟩, hφ⟩

end TauCeti
