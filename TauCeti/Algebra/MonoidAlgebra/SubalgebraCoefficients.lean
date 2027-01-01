/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Monoid algebras over a subalgebra

For an `R`-algebra `S` and a subalgebra `A` of `S`, the monoid algebra `A[M]` maps into `S[M]`
by `MonoidAlgebra.mapAlgHom M A.val`, injectively by Mathlib's `MonoidAlgebra.map_injective`.
An element of `S[M]` has only finitely many nonzero coefficients, so it lies in the image of
`A[M]` as soon as `A` contains these finitely many scalars. The same holds for additive monoid
algebras, in particular for Laurent polynomials.

## Main declarations

* `MonoidAlgebra.exists_finset_mem_range_mapAlgHom`: an element of `S[M]` lies in `A[M]` for
  every subalgebra `A` that contains a given finite set of scalars. The additive version is
  `AddMonoidAlgebra.exists_finset_mem_range_mapAlgHom`.
-/

public section

namespace MonoidAlgebra

variable {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Monoid M]

/-- An element of `S[M]` lies in `A[M]` for every subalgebra `A` of `S` that contains a given
finite set of scalars, namely its coefficients. -/
@[to_additive (dont_translate := R S)
/-- An element of `S[M]`, for an additive monoid `M`, lies in `A[M]` for every subalgebra `A` of `S`
that contains a given finite set of scalars, namely its coefficients. -/]
theorem exists_finset_mem_range_mapAlgHom (x : MonoidAlgebra S M) :
    ∃ t : Finset S, ∀ A : Subalgebra R S, (t : Set S) ⊆ A →
      x ∈ (MonoidAlgebra.mapAlgHom M A.val).range := by
  classical
  refine ⟨x.coeff.support.image x.coeff, fun A hA ↦ ?_⟩
  have hx : x ∈ Set.range (MonoidAlgebra.map (M := M) (A.val : A →+ S)) := by
    rw [MonoidAlgebra.range_map]
    intro m
    by_cases hm : m ∈ x.coeff.support
    · exact ⟨⟨x.coeff m, hA (Finset.mem_image_of_mem _ hm)⟩, rfl⟩
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hm]⟩
  obtain ⟨y, rfl⟩ := hx
  exact (AlgHom.mem_range _).mpr ⟨y, by ext m; simp⟩

end MonoidAlgebra
