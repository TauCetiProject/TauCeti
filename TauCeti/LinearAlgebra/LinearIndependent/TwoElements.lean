/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear independence over a semiring with two elements

A semiring `K` with exactly two elements consists of `0` and `1`. If a `K`-module `V` is an
additive group with a nonzero vector, then `1 + 1 = 0` in `K`, since `1 + 1 = 1` would give
`w + w = w` for every vector `w`. So the only linear combinations of two vectors `v` and `w` are
`0`, `v`, `w` and `v + w`, and `v + w = 0` only if `v = w`. Hence two distinct nonzero vectors are
linearly independent, with no further condition: over a larger division ring the vectors `v` and
`c • v`, for a scalar `c` other than `0` and `1`, are distinct, nonzero and linearly dependent.

## Main results

* `LinearIndependent.pair_of_natCard_eq_two`: over a semiring with two elements, two distinct
  nonzero vectors of a module that is an additive group are linearly independent.
-/

public section

/-- Over a semiring `K` with exactly two elements, two distinct nonzero vectors `v` and `w` of a
`K`-module that is an additive group are linearly independent. -/
theorem LinearIndependent.pair_of_natCard_eq_two {K V : Type*} [Semiring K] [AddCommGroup V]
    [Module K V] (hK : Nat.card K = 2) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    LinearIndependent K ![v, w] := by
  obtain ⟨u, hu, huniq⟩ := (Nat.card_eq_two_iff' (0 : K)).mp hK
  have : Nontrivial K := ⟨⟨u, 0, hu⟩⟩
  have h01 (a : K) : a = 0 ∨ a = 1 :=
    or_iff_not_imp_left.mpr fun ha ↦ (huniq a ha).trans (huniq 1 one_ne_zero).symm
  have hww : w + w = 0 := by
    rcases h01 (1 + 1) with h | h
    · simpa [h] using (add_smul (1 : K) 1 w).symm
    · exact (hw (by simpa [h] using (add_smul (1 : K) 1 w).symm)).elim
  have hvw' : v + w ≠ 0 := fun h ↦ hvw (add_right_cancel (b := w) (h.trans hww.symm))
  -- Each coefficient is `0` or `1`, and every equation between two of `0`, `v`, `w`, `v + w`
  -- contradicts one of `hv`, `hw`, `hvw'`.
  refine LinearIndependent.pair_iffₛ.mpr fun s t s' t' h ↦ ?_
  rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl <;>
    rcases h01 s' with rfl | rfl <;> rcases h01 t' with rfl | rfl <;>
    simp_all [eq_comm]
