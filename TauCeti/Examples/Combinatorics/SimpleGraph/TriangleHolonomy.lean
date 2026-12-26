/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Holonomy

/-!
# Parallel and anti-parallel fields on a scalar triangle

The complete graph on three vertices with one-dimensional complex fibres and links `A i j = ±1`.
Going once around the triangle is a closed walk of length three. Its sign forces every anti-parallel
Hermitian field to vanish, whereas every Hermitian `1 × 1` matrix extends to a parallel field.
-/

public section

open Matrix SimpleGraph

namespace TauCeti.Examples.TriangleHolonomy

/-- The scalar links on the triangle: `1` for `i < j`, `-1` for `j < i`, and `0` on the diagonal. -/
def link : Matrix (Fin 3) (Fin 3) (Matrix (Fin 1) (Fin 1) ℂ) :=
  fun i j ↦ if i < j then 1 else if j < i then -1 else 0

theorem isLinkFamily_link : (completeGraph (Fin 3)).IsLinkFamily link where
  conjTranspose_eq_neg := by
    ext i j a b
    obtain rfl := Subsingleton.elim a b
    fin_cases i <;> fin_cases j <;> simp [link]
  mem_unitary i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [link, Unitary.mem_iff]
  apply_eq_zero i j h := by
    simp_all [link]

/-- Every Hermitian matrix at a vertex of the triangle is fixed by transport along the closed walks
there, so it extends to a parallel field by `SimpleGraph.Preconnected.parallelSectionsEquiv`. -/
example (b : Fin 3) : holonomyInvariants isLinkFamily_link.dartTransport b = ⊤ :=
  isLinkFamily_link.holonomyInvariants_dartTransport_eq_top b

/-- Zero is the only anti-parallel Hermitian field on the triangle. -/
example : parallelSections isLinkFamily_link.dartAntiTransport = ⊥ := by
  rw [isLinkFamily_link.parallelSections_dartAntiTransport_eq_bot_iff connected_top,
    isBipartite_iff_forall_walk_even_length]
  intro h
  have h01 : (completeGraph (Fin 3)).Adj 0 1 := by simp
  have h12 : (completeGraph (Fin 3)).Adj 1 2 := by simp
  have h20 : (completeGraph (Fin 3)).Adj 2 0 := by simp
  have h3 := h 0 (.cons h01 (.cons h12 (.cons h20 .nil)))
  simp [Nat.even_iff] at h3

end TauCeti.Examples.TriangleHolonomy
