/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Coordinate idempotents and product submodules

A submodule of a finite product over a common semiring is a product precisely when it
contains each coordinate part of each of its elements. This allows one to recover the
individual factors of a decomposed kernel.
-/

public section

variable {ι : Type*} {R : Type*} [Semiring R] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

namespace Submodule

/-- Restricting a product submodule to an axis indexed by a member of `I`
recovers the corresponding factor. -/
@[simp]
theorem comap_single_pi [DecidableEq ι] (P : ∀ i, Submodule R (M i))
    {I : Set ι} {i : ι} (hi : i ∈ I) :
    (pi I P).comap (LinearMap.single R M i) = P i := by
  refine le_antisymm (fun x hx ↦ ?_) (le_comap_single_pi P)
  simpa using (mem_pi.mp (mem_comap.mp hx) i hi)

/-- A submodule of a finite product splits into its intersections with the axes exactly
when it is stable under every coordinate idempotent. -/
theorem pi_comap_single_eq_iff [Finite ι] [DecidableEq ι] (P : Submodule R (∀ i, M i)) :
    pi Set.univ (fun i ↦ P.comap (LinearMap.single R M i)) = P ↔
      ∀ x ∈ P, ∀ i, Pi.single i (x i) ∈ P := by
  have hle : pi Set.univ (fun i ↦ P.comap (LinearMap.single R M i)) ≤ P := by
    rw [← iSup_map_single]
    exact iSup_le fun _ ↦ map_comap_le _ _
  rw [le_antisymm_iff, and_iff_right hle]
  simp [IsMemLE.le_iff_mem_imp_mem, mem_pi]

end Submodule
