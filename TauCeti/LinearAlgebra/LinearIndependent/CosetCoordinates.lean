/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Coordinates on the cosets of the span of a linearly independent family

Let `v` be a linearly independent family in a module `M` over a ring. The family need not span `M`,
and its span need not have a complement. After the choice of a representative of each coset of the
span, every `x : M` is the sum of the representative of its coset and of a unique linear combination
of `v`. This file states the result as a pair of functions, the representative and the coefficients,
with their behavior under translation by linear combinations of `v`. These functions are not linear
in general.

## Main results

* `LinearIndependent.exists_coset_coordinates`: the representative and the coefficients.
-/

public section

/-- For a linearly independent family `v` in `M`, there are functions `r` and `d` on `M` such that
`x = r x + ∑ (d x)ᵢ vᵢ`, and translation of `x` by `∑ cᵢ vᵢ` does not change `r x` and adds `c` to
`d x`. Here `r x` is a representative of the coset of `x` modulo the span of `v`. -/
theorem LinearIndependent.exists_coset_coordinates {ι R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {v : ι → M} (hv : LinearIndependent R v) :
    ∃ (r : M → M) (d : M → ι →₀ R), (∀ x, r x + Finsupp.linearCombination R v (d x) = x) ∧
      ∀ x c, r (x + Finsupp.linearCombination R v c) = r x ∧
        d (x + Finsupp.linearCombination R v c) = d x + c := by
  let Q : Submodule R M := LinearMap.range (Finsupp.linearCombination R v)
  let r (x : M) : M := (Q.mkQ x).out
  have hr (x : M) : ∃ c, Finsupp.linearCombination R v c = x - r x :=
    (Submodule.Quotient.eq Q).mp (Quotient.out_eq (Q.mkQ x)).symm
  choose d hd using hr
  refine ⟨r, d, fun x => by rw [hd, add_sub_cancel], fun x c => ?_⟩
  have hrc : r (x + Finsupp.linearCombination R v c) = r x :=
    congrArg Quotient.out ((Submodule.Quotient.eq Q).mpr ⟨c, (add_sub_cancel_left _ _).symm⟩)
  exact ⟨hrc, hv (by rw [hd, hrc, map_add, hd]; abel)⟩
