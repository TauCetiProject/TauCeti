/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Monoid algebras over a subalgebra

For an `R`-algebra `S` and a subalgebra `A` of `S`, the monoid algebra `A[M]` maps into `S[M]`
by `MonoidAlgebra.mapAlgHom M A.val`, injectively by Mathlib's `MonoidAlgebra.map_injective`.
An element of `S[M]` has only finitely many nonzero coefficients, so it lies in the image of
`A[M]` as soon as `A` contains these finitely many scalars. The same holds for additive monoid
algebras, in particular for Laurent polynomials. It follows that an algebra homomorphism from a
finitely generated `R`-algebra to `S[M]` takes values in `A[M]` as soon as `A` contains finitely
many suitable scalars.

## Main declarations

* `MonoidAlgebra.exists_finset_mem_range_mapAlgHom`: an element of `S[M]` lies in `A[M]` for
  every subalgebra `A` that contains a given finite set of scalars. The additive version is
  `AddMonoidAlgebra.exists_finset_mem_range_mapAlgHom`.
* `MonoidAlgebra.exists_finset_forall_apply_mem_range_mapAlgHom`: the values of an algebra
  homomorphism from an `R`-algebra of finite type to `S[M]` lie in `A[M]` for every subalgebra `A`
  that contains a given finite set of scalars. The additive version is
  `AddMonoidAlgebra.exists_finset_forall_apply_mem_range_mapAlgHom`.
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

/-- Let `H` be an `R`-algebra of finite type. All values of an algebra homomorphism `H → S[M]` lie
in `A[M]` for every subalgebra `A` of `S` that contains a given finite set of scalars, namely the
coefficients of the images of generators of `H`. -/
@[to_additive (dont_translate := R S H)
/-- Let `H` be an `R`-algebra of finite type. All values of an algebra homomorphism `H → S[M]`, for
an additive monoid `M`, lie in `A[M]` for every subalgebra `A` of `S` that contains a given finite
set of scalars, namely the coefficients of the images of generators of `H`. -/]
theorem exists_finset_forall_apply_mem_range_mapAlgHom {H : Type*} [Semiring H] [Algebra R H]
    [Algebra.FiniteType R H] (ψ : H →ₐ[R] MonoidAlgebra S M) :
    ∃ t : Finset S, ∀ A : Subalgebra R S, (t : Set S) ⊆ A →
      ∀ h, ψ h ∈ (MonoidAlgebra.mapAlgHom M A.val).range := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  choose t ht using fun h ↦ exists_finset_mem_range_mapAlgHom (R := R) (ψ h)
  refine ⟨s.biUnion t, fun A hA h ↦ ?_⟩
  suffices Algebra.adjoin R (s : Set H) ≤ (MonoidAlgebra.mapAlgHom M A.val).range.comap ψ from
    this (hs ▸ Algebra.mem_top)
  exact Algebra.adjoin_le fun h hh ↦ ht h A fun x hx ↦ hA (Finset.mem_biUnion.mpr ⟨h, hh, hx⟩)

end MonoidAlgebra
