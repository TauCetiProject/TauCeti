/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
records the assembled consequences of that theorem together with the radical
base change: the radical quotient of `k[G]` admits a split Wedderburn
presentation over `k` (so `k` is a splitting field for `G` in the sense of its
semisimple quotient), the same holds over an algebraically closed field
extension of `k`, and the splitting conclusion holds for every subgroup of
`G` as well.

## Main results

* `MonoidAlgebra.nonempty_splitWedderburn_quotientJacobson_of_finite_of_hasEnoughRootsOfUnity`:
  the radical quotient of `k[G]` is split over the finite field `k`.
* `MonoidAlgebra.nonempty_splitWedderburn_quotientJacobson_baseChange_of_isAlgClosed`:
  the radical quotient of `L[G]` is split over an algebraically closed field
  extension `L` of a perfect field `k`.
* `TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity_subgroup`:
  the one-dimensional endomorphism conclusion for simple modules over every
  subgroup of `G`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Theorem 9.2.7, p. 144 (splitting fields), and
  Chapter 9, Exercise 8(a), p. 166 (scalar extension to an algebraic closure).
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
algebras over `k`. The input is the finite-field splitting theorem in its
scalar-Schur form, transported to the radical quotient along the quotient
map by `TauCeti.finrank_end_eq_one_of_scalarSchur_of_surjective`, and the
split criterion for semisimple algebras. -/
theorem nonempty_splitWedderburn_quotientJacobson_of_finite_of_hasEnoughRootsOfUnity
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) :
    Nonempty (TauCeti.SplitWedderburnAlgebraPresentation k
      (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) := by
  have hss : IsSemisimpleRing
      (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) :=
    MonoidAlgebra.isSemisimpleRing_quotientJacobson_baseChange (k := k) (L := k) (G := G)
  refine (IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one
    k _).mpr ?_
  intro S _
  exact TauCeti.finrank_end_eq_one_of_scalarSchur_of_surjective
    (TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity p hdvd)
    (Ideal.Quotient.mkₐ k (Ring.jacobson (MonoidAlgebra k G)))
    (Ideal.Quotient.mkₐ_surjective k _) S

end MonoidAlgebra

namespace MonoidAlgebra

variable {k L G : Type*} [Field k] [PerfectField k] [Field L] [Algebra k L] [IsAlgClosed L]
  [Monoid G] [Finite G]

include k in
/-- **The radical quotient stays split over an algebraically closed field.**
Let `k` be a perfect field, `L` an algebraically closed field extension of
`k`, and `G` a finite monoid. Then the quotient of `L[G]` by its Jacobson
radical admits a split Wedderburn presentation over `L`. Semisimplicity of
the quotient is the scalar-extension transport of
`MonoidAlgebra.isSemisimpleRing_quotientJacobson_baseChange`, and every
simple module over an algebraically closed field has endomorphism ring `L`
itself, by Schur's lemma over an algebraically closed field
(`TauCeti.endAlgEquivSelfOfIsSimpleModule`). -/
theorem nonempty_splitWedderburn_quotientJacobson_baseChange_of_isAlgClosed :
    Nonempty (TauCeti.SplitWedderburnAlgebraPresentation L
      (MonoidAlgebra L G ⧸ Ring.jacobson (MonoidAlgebra L G))) := by
  have hss : IsSemisimpleRing
      (MonoidAlgebra L G ⧸ Ring.jacobson (MonoidAlgebra L G)) :=
    MonoidAlgebra.isSemisimpleRing_quotientJacobson_baseChange (k := k) (L := L) (G := G)
  refine (IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one
    L _).mpr ?_
  intro S _
  have hfin : FiniteDimensional L S := inferInstance
  rw [(TauCeti.endAlgEquivSelfOfIsSimpleModule (k := L)
    (A := MonoidAlgebra L G ⧸ Ring.jacobson (MonoidAlgebra L G)) (S := S)).toLinearEquiv.finrank_eq,
    Module.finrank_self]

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
