/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Products of stably free modules

A module `M` over a ring `R` is stably free (`Module.IsStablyFree`) when `M × N` is free for some
finite free module `N`. This file shows that stably free modules are closed under binary products,
and that a factor of a stably free product is stably free when the other factor is finitely
generated and stably free. So in a split short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of modules, with
`B` stably free, `A` is stably free when `C` is finitely generated stably free, and `C` is stably
free when `A` is finitely generated stably free.

Thus, along a split exact complex of finitely generated stably free modules, the kernels and
cokernels of the differentials are again stably free. This is what keeps a bounded complex of
finitely generated free modules within stably free modules when its exact ends are cut off.

## Main results

* `Module.IsStablyFree.prod`: a product of stably free modules is stably free.
* `Module.IsStablyFree.of_prod_left` and `Module.IsStablyFree.of_prod_right`: if `M × N` is stably
  free and one factor is finitely generated stably free, the other factor is stably free.
* `Module.IsStablyFree.prod_of_exact`: in a short exact sequence `0 ⟶ M ⟶ N ⟶ P ⟶ 0` with `P`
  projective and `N` stably free, `M × P` is stably free.
* `Module.IsStablyFree.of_exact_left` and `Module.IsStablyFree.of_exact_right`: the same
  cancellation for the outer terms of such a sequence.

## References

* [The Stacks Project, Tag 0BC3](https://stacks.math.columbia.edu/tag/0BC3)
-/

public section

namespace Module.IsStablyFree

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A product of stably free modules is stably free. -/
instance prod [IsStablyFree R M] [IsStablyFree R N] : IsStablyFree R (M × N) := by
  -- If `M × P` and `N × Q` are free with `P` and `Q` finite free, so is `(M × N) × (P × Q)`.
  obtain ⟨P, _, _, _, _, _⟩ := exist_free_prod R M
  obtain ⟨Q, _, _, _, _, _⟩ := exist_free_prod R N
  have : Free R ((M × N) × (P × Q)) := .of_equiv (LinearEquiv.prodProdProdComm R M P N Q)
  exact .of_free_prod R (M × N) (P × Q)

/-- **Cancellation of a stably free factor.** If `M × N` is stably free and `N` is finitely
generated and stably free, then `M` is stably free. -/
theorem of_prod_left [IsStablyFree R (M × N)] [Module.Finite R N] [IsStablyFree R N] :
    IsStablyFree R M := by
  -- If `N × Q` is free with `Q` finite free, then `M × (N × Q)` is stably free, and the finite free
  -- factor `N × Q` can be absorbed into the complement.
  obtain ⟨Q, _, _, _, _, _⟩ := exist_free_prod R N
  have : IsStablyFree R (M × (N × Q)) := .equiv (LinearEquiv.prodAssoc R M N Q)
  obtain ⟨P, _, _, _, _, _⟩ := exist_free_prod R (M × (N × Q))
  have : Free R (M × ((N × Q) × P)) := .of_equiv (LinearEquiv.prodAssoc R M (N × Q) P)
  exact .of_free_prod R M ((N × Q) × P)

/-- **Cancellation of a stably free factor.** If `M × N` is stably free and `M` is finitely
generated and stably free, then `N` is stably free. -/
theorem of_prod_right [IsStablyFree R (M × N)] [Module.Finite R M] [IsStablyFree R M] :
    IsStablyFree R N :=
  have : IsStablyFree R (N × M) := .equiv (LinearEquiv.prodComm R M N)
  of_prod_left (N := M)

section Exact

variable {P : Type*} [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- In a short exact sequence `0 ⟶ M ⟶ N ⟶ P ⟶ 0` with `P` projective and `N` stably free, the
product `M × P` is stably free. -/
theorem prod_of_exact [Projective R P] [IsStablyFree R N] (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) : IsStablyFree R (M × P) :=
  -- The sequence splits since `P` is projective, so `N ≃ M × P`.
  have ⟨l, hl⟩ := projective_lifting_property g .id hg
  .equiv (h.splitSurjectiveEquiv hf ⟨l, hl⟩).val

/-- In a short exact sequence `0 ⟶ M ⟶ N ⟶ P ⟶ 0` with `N` stably free and `P` finitely generated
and stably free, `M` is stably free. -/
theorem of_exact_left [IsStablyFree R N] [Module.Finite R P] [IsStablyFree R P]
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    IsStablyFree R M :=
  have := prod_of_exact hf hg h
  of_prod_left (N := P)

/-- In a short exact sequence `0 ⟶ M ⟶ N ⟶ P ⟶ 0` with `P` projective, `N` stably free and `M`
finitely generated and stably free, `P` is stably free. -/
theorem of_exact_right [Projective R P] [IsStablyFree R N] [Module.Finite R M] [IsStablyFree R M]
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    IsStablyFree R P :=
  have := prod_of_exact hf hg h
  of_prod_right (M := M)

end Exact

end Module.IsStablyFree
