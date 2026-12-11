/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.TotalQuotient
public import TauCeti.RepresentationTheory.BaseChange.Splitting
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
public import TauCeti.RingTheory.Semisimple.Schur
public import TauCeti.RingTheory.Semisimple.Wedderburn.Split

/-!
# Splitting fields for group algebras: the assembled statements

Let `k` be a finite field of characteristic `p` containing a primitive `m`-th
root of unity, where the order of every `p`-regular element of the finite group
`G` divides `m`. The finite-field splitting theorem
(`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`) says that
every simple `k[G]`-module has a one-dimensional endomorphism ring. This file
records the assembled consequences of that theorem: the radical quotient of
`k[G]` admits a split Wedderburn presentation over `k` (so `k` is a splitting
field for `G` in the sense of its semisimple quotient), and the splitting
conclusion holds for every subgroup of `G` as well. (For comparison, for
every algebraically closed field `L` and finite monoid `G`, `L[G] ⧸ J(L[G])`
admits a split Wedderburn presentation over `L` directly, by
`TauCeti.splitWedderburnAlgebraPresentation` applied to the semisimple
quotient; no separate assembly is needed.)

## Main results

* `MonoidAlgebra.nonempty_splitWedderburn_quotientJacobson_of_finite_of_hasEnoughRootsOfUnity`:
  the radical quotient of `k[G]` is split over the finite field `k`.
* `TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity_subgroup`:
  the one-dimensional endomorphism conclusion for simple modules over every
  subgroup of `G`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Theorem 9.2.7, p. 144 (splitting fields).
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable {k G : Type*} [Field k] [Finite k] [Group G] [Finite G] {m : ℕ} [NeZero m]

/-- **A finite field with enough roots of unity splits the group algebra.**
Let `k` be a finite field of characteristic `p` containing a primitive `m`-th
root of unity, where the order of every `p`-regular element of the finite
group `G` divides `m`. Then the quotient of `k[G]` by its Jacobson radical
admits a split Wedderburn presentation over `k`: it is a product of matrix
algebras over `k`. The proof applies the radical-quotient splitting
criterion `TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur`
to the finite-field splitting theorem in its scalar-Schur form,
`TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity`. -/
theorem nonempty_splitWedderburn_quotientJacobson_of_finite_of_hasEnoughRootsOfUnity
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) :
    Nonempty (TauCeti.SplitWedderburnAlgebraPresentation k
      (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) :=
  TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur
    (TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity p hdvd)

end MonoidAlgebra

namespace TauCeti

variable {k G H M : Type*} [Field k] [Finite k] [Group G] [Finite G] [Group H] [Finite H]
  {m : ℕ} [NeZero m]

omit [Finite G] in
/-- **Splitting passes to subgroups.** Let `k` be a finite field of
characteristic `p` containing a primitive `m`-th root of unity, where the
order of every `p`-regular element of the finite group `G` divides `m`. Then
for every subgroup of `G`, in the form of a finite group `H` with an injective
homomorphism `φ : H →* G`, every simple `k[H]`-module has a one-dimensional
endomorphism ring: the `p`-regular elements of `H` map to `p`-regular
elements of `G` of the same order, so the divisibility hypothesis descends
along `φ`. -/
theorem finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity_subgroup
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (φ : H →* G) (hφ : Function.Injective φ)
    [AddCommGroup M] [Module k[H] M] [Module k M] [IsScalarTower k k[H] M]
    [IsSimpleModule k[H] M] :
    Module.finrank k (Module.End k[H] M) = 1 := by
  refine finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity (m := m) p fun h hh ↦ ?_
  have e : orderOf (φ h) = orderOf h := orderOf_injective φ hφ h
  exact e ▸ hdvd (φ h) (e ▸ hh)

end TauCeti
