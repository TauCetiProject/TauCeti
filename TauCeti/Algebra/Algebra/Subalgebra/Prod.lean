/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Subalgebras of a product of two algebras

A subalgebra `S` of `A × B` is a relation between `A` and `B` that is compatible with the algebra
operations. If every element of a generating set of `A` is related to some element of `B`, then
every element of `A` is.

## Main results

* `Subalgebra.exists_prodMk_mem_of_adjoin_eq_top`: the projection of `S` to `A` is surjective if
  its image contains a generating set.
-/

public section

namespace Subalgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Let `S` be a subalgebra of `A × B` and `s` a generating set of `A`. If for every `a ∈ s` there
is a `b` with `(a, b) ∈ S`, then this holds for every `a`. -/
theorem exists_prodMk_mem_of_adjoin_eq_top {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    {S : Subalgebra R (A × B)} (h : ∀ a ∈ s, ∃ b, (a, b) ∈ S) (a : A) : ∃ b, (a, b) ∈ S := by
  have hle : Algebra.adjoin R s ≤ S.map (AlgHom.fst R A B) := Algebra.adjoin_le fun a ha =>
    (h a ha).elim fun b hb => mem_map.2 ⟨(a, b), hb, rfl⟩
  obtain ⟨⟨_, b⟩, hb, rfl⟩ := mem_map.1 (hle (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin R s))
  exact ⟨b, hb⟩

end Subalgebra
