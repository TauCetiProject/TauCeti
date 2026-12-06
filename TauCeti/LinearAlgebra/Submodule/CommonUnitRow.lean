/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Rows reading as unit vectors under finitely many ring maps

Let `N` be a submodule of the rows `ι → A` over a ring `A`, let `η e : A →+* B` (`e ∈ E`) be
finitely many ring maps and `c : κ → ι` a finite family of coordinates. If, for each `e` and each
`i : κ`, some row of `N` has coordinates `w (c j)` that `η e` reads as the unit vector `i`, then
for each `i` a single row of `N` does so for all `e` at once
(`Submodule.exists_mem_forall_map_eq_ite`). The row is built one map at a time: correcting a row
on a new map `η e` by the rows for `e` leaves its readings under the earlier maps unchanged, since
the correction is a combination of rows that `η e` reads as unit vectors and the coefficients are
read by `η e'` through the unit vectors of `η e'`.

## Main results

* `Submodule.exists_mem_forall_map_eq_ite`: unit rows for each of finitely many ring maps glue to
  one unit row for all of them.

## Provenance

`Submodule.exists_mem_forall_map_eq_ite` follows `New.Selmer.exists_common_unit_row` in grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/New/Congruences/FirstOrder/FittingBlock.lean`,
stated here for arbitrary ring maps.
-/

public section

open Finset

namespace Submodule

variable {A B E κ ι : Type*} [Ring A] [Ring B]

/-- If for each of finitely many ring maps `η e` and each `i` some `w ∈ N` has coordinates
`w (c j)` that `η e` sends to the unit vector `i`, then for each `i` one `w ∈ N` does so for all
`e` at once. -/
theorem exists_mem_forall_map_eq_ite [Finite E] [Finite κ] [DecidableEq κ]
    (N : Submodule A (ι → A)) (η : E → A →+* B) (c : κ → ι)
    (h : ∀ e i, ∃ w ∈ N, ∀ j, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ e j, η e (w (c j)) = if j = i then 1 else 0 := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite κ
  choose m hm hm_eq using h
  suffices ∀ s : Finset E, ∃ w ∈ N, ∀ e ∈ s, ∀ j, η e (w (c j)) = if j = i then 1 else 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, N.zero_mem, by simp⟩
  | insert e s _ ih =>
    -- Correct `w` on the map `e` by the `m e j`, which `η e'` reads as `0` for `e' ∈ s`.
    obtain ⟨w, hw, hw_eq⟩ := ih
    refine ⟨w + ∑ j, ((if j = i then 1 else 0) - w (c j)) • m e j,
      add_mem hw (sum_mem fun j _ ↦ N.smul_mem _ (hm e j)), ?_⟩
    rw [forall_mem_insert]
    refine ⟨fun j' ↦ ?_, fun e' he' j' ↦ ?_⟩
    · simp [hm_eq, apply_ite (η e)]
    · simp [hw_eq e' he', apply_ite (η e')]

end Submodule
