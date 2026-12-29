/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Centrality on algebra generators

If a set `s` generates an algebra `A` over a commutative semiring `R`, an element of `A` is
central exactly when it commutes with every element of `s`: everything commuting with `s`
commutes with the subalgebra that `s` generates
(`Algebra.commute_of_mem_adjoin_of_forall_mem_commute`). For a finite set of generators this
makes the centre the intersection of finitely many kernels of commutator maps, which is how
`Subalgebra.baseChange_center` shows that the centre commutes with flat base change.

`Subalgebra.mem_center_iff_forall_commute_of_topologicalClosure_adjoin_eq_top` is the counterpart
for a set generating a dense subalgebra of a topological algebra.

## Main results

* `Subalgebra.mem_center_iff_forall_commute_of_adjoin_eq_top`: if `Algebra.adjoin R s = ⊤`, then
  `z ∈ Subalgebra.center R A` exactly when `Commute x z` for every `x ∈ s`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Remark C.2.3 (pp. 310–311): an element of the
  even Clifford algebra of a split quadratic space is shown to be central by checking that it
  commutes with the products `e_j e_j'` of two basis vectors, which generate that algebra.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- **Centrality is detected on generators.** If `s` generates `A` as an `R`-algebra, an element
of `A` is central exactly when it commutes with every element of `s`. -/
theorem mem_center_iff_forall_commute_of_adjoin_eq_top {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) {z : A} :
    z ∈ center R A ↔ ∀ x ∈ s, Commute x z := by
  refine ⟨fun hz x _ ↦ mem_center_iff.1 hz x, fun h ↦ mem_center_iff.2 fun b ↦ ?_⟩
  -- Everything commuting with `s` commutes with the subalgebra `s` generates, which is `A`.
  have hb : b ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb fun x hx ↦ (h x hx).symm).eq.symm

end Subalgebra
