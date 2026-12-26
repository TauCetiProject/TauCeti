/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Algebra.BigOperators.Fin

/-!
# Sections of arrays indexed by finite tuples

An element of `PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)` is an array of vectors in `S` indexed by
tuples. Fixing all entries of the tuple but one gives a section, indexed by the free entry as a
one-entry tuple `Fin 1 → J`. The inner product and the squared norm split as sums over the sections.

These identities reduce estimates on arrays of the type of `S ⊗ V^{⊗(s+1)}`, with `J` indexing a
basis of `V`, to estimates on a single tensor slot. The further splitting over an orthonormal basis
of `S` is `OrthonormalBasis.inner_eq_sum_inner_scalarComponent`, in
`TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates`.

## Main definitions

* `PiLp.tupleSection`: the section obtained by fixing all entries of the tuple but the `i`th.

## Main results

* `PiLp.inner_eq_sum_inner_tupleSection`, `PiLp.norm_sq_eq_sum_norm_sq_tupleSection`: the inner
  product and the squared norm as sums over sections.

## Attribution

Adapted from https://github.com/TauCetiProject/TauCeti/pull/51071 by @AprilCrystal, with the
definition generalized from `ℝ` and `ℂ` to any semiring of scalars.
-/

public section

open scoped InnerProductSpace

namespace PiLp

variable {J S : Type*} {s : ℕ}

section Module

variable (R : Type*) [Semiring R] [AddCommGroup S] [Module R S]

/-- The section along coordinate `i` of an array indexed by tuples `Fin (s + 1) → J`: the entries
other than the `i`th are fixed to be `w`, and the result is indexed by the free entry, as a
one-entry tuple `Fin 1 → J`, so that it is again an array indexed by tuples. -/
def tupleSection (i : Fin (s + 1)) (w : Fin s → J) :
    PiLp 2 (fun _ : Fin (s + 1) → J ↦ S) →ₗ[R] PiLp 2 (fun _ : Fin 1 → J ↦ S) :=
  (LinearMap.funLeft R S fun p : Fin 1 → J ↦ i.insertNth (p 0) w).withLpMap 2

/-- The section evaluates the array at the tuple with the free entry inserted at position `i`. -/
@[simp]
theorem tupleSection_apply (i : Fin (s + 1)) (w : Fin s → J)
    (z : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S))
    (p : Fin 1 → J) : tupleSection R i w z p = z (i.insertNth (p 0) w) := (rfl)

end Module

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [Fintype J]

/-- The inner product of two arrays is the sum, over the fixed entries `w`, of the inner products
of their sections along coordinate `i`. -/
theorem inner_eq_sum_inner_tupleSection (i : Fin (s + 1))
    (z v : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)) :
    ⟪z, v⟫_𝕜 = ∑ w, ⟪tupleSection 𝕜 i w z, tupleSection 𝕜 i w v⟫_𝕜 := by
  simp only [PiLp.inner_apply, tupleSection_apply]
  rw [Fintype.sum_piFinSuccAbove i]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) J).sum_comp]
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero]

variable (𝕜) in
/-- The squared norm of an array is the sum, over the fixed entries `w`, of the squared norms of
its sections along coordinate `i`. -/
theorem norm_sq_eq_sum_norm_sq_tupleSection (i : Fin (s + 1))
    (z : PiLp 2 (fun _ : Fin (s + 1) → J ↦ S)) :
    ‖z‖ ^ 2 = ∑ w, ‖tupleSection 𝕜 i w z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [inner_eq_sum_inner_tupleSection i z z, map_sum]

end PiLp
