/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Endomorphism
public import TauCeti.RepresentationTheory.BaseChange.Radical
public import TauCeti.RepresentationTheory.BrauerCharacter.FiniteFieldSplitting
-- Non-public: semisimplicity of tensor products and of radical quotients, used
-- only inside proofs.
import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.Semisimple.BaseChange
import TauCeti.Algebra.MonoidAlgebra.TotalQuotient

/-!
# Splitting data of a group algebra under scalar extension

Let `k` be a perfect field, `L` a field extension of `k`, and `G` a finite monoid.
The semisimple quotient of a group algebra commutes with scalar extension: the
quotient of `L[G]` by its Jacobson radical is the scalar extension of the quotient
of `k[G]` by its Jacobson radical
(`MonoidAlgebra.quotientJacobsonBaseChangeEquiv`). This file records the
splitting-theoretic consequences of that identification which the descent from a
finite splitting field to an arbitrary extension consumes:

* the scalar extension of the radical quotient has the same dimension over `L`
  as the radical quotient has over `k`
  (`MonoidAlgebra.finrank_quotientJacobson_tensor`);
* the radical quotient of `L[G]` is semisimple
  (`MonoidAlgebra.isSemisimpleRing_quotientJacobson_baseChange`);
* the Schurian condition on a representation — a one-dimensional endomorphism
  ring — passes to every scalar extension
  (`Representation.finrank_end_asModule_baseChange_of_eq_one`), and in
  particular a simple representation over a finite field with enough roots of
  unity stays Schurian under scalar extension to any field extension
  (`Representation.finrank_end_asModule_baseChange_eq_one_of_finite_of_hasEnoughRootsOfUnity`).

Together with the criterion that a semisimple algebra is split exactly when
every simple left ideal has a one-dimensional endomorphism algebra
(`IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one`),
these are the inputs from which absolute simplicity of simple modules over a
splitting field, and the bijection on simple isomorphism classes under scalar
extension to an algebraic closure, are assembled.

## Main results

* `MonoidAlgebra.finrank_quotientJacobson_tensor`: the dimension of the scalar
  extension of the radical quotient.
* `MonoidAlgebra.isSemisimpleRing_quotientJacobson_baseChange`: semisimplicity
  of the radical quotient of `L[G]`.
* `Representation.finrank_end_asModule_baseChange_of_eq_one`: the Schurian
  condition passes to scalar extensions.
* `Representation.finrank_end_asModule_baseChange_eq_one_of_finite_of_hasEnoughRootsOfUnity`:
  simple representations over a finite field with enough roots of unity stay
  Schurian under scalar extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University
  Press (2016), Chapter 9: splitting fields and scalar extension of simple
  modules, and Exercises 4 and 8(a), pp. 165–166.
-/

public section

open scoped TensorProduct MonoidAlgebra

namespace MonoidAlgebra

variable {k L G : Type*} [Field k] [PerfectField k] [Field L] [Algebra k L] [Monoid G]
  [Finite G]

omit [PerfectField k] in
/-- **The dimension of the scalar extension of the radical quotient.** For a
perfect field `k`, a field extension `L` of `k` and a finite monoid `G`, the
scalar extension of the quotient of `k[G]` by its Jacobson radical has the same
dimension over `L` as that quotient has over `k`. -/
theorem finrank_quotientJacobson_tensor :
    Module.finrank L
        (L ⊗[k] (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) =
      Module.finrank k (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G)) :=
  Module.finrank_baseChange

include k in
/-- **The radical quotient of a group algebra under scalar extension is
semisimple.** For a perfect field `k`, a field extension `L` of `k` and a finite
monoid `G`, the quotient of `L[G]` by its Jacobson radical is a semisimple ring:
it is ring-equivalent, by `MonoidAlgebra.quotientJacobsonBaseChangeEquiv`, to the
scalar extension of the radical quotient of `k[G]`, which is semisimple because
the radical quotient of `k[G]` is semisimple and `k` is perfect. -/
theorem isSemisimpleRing_quotientJacobson_baseChange :
    IsSemisimpleRing (MonoidAlgebra L G ⧸ Ring.jacobson (MonoidAlgebra L G)) := by
  have htens : IsSemisimpleRing
      (L ⊗[k] (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) :=
    inferInstance
  exact quotientJacobsonBaseChangeEquiv.isSemisimpleRing_iff.mpr htens

end MonoidAlgebra

namespace Representation

variable {k L G V : Type*} [Field k] [CommRing L] [Nontrivial L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **The Schurian condition passes to scalar extensions.** A finite-dimensional
representation of a monoid over a field whose endomorphism ring is
one-dimensional has a one-dimensional endomorphism ring after scalar extension
to any nonzero commutative `k`-algebra. For a simple representation this is the
endomorphism-ring half of the statement that absolute simplicity is preserved by
scalar extension. -/
theorem finrank_end_asModule_baseChange_of_eq_one (ρ : Representation k G V)
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) = 1 :=
  (finrank_end_asModule_baseChange ρ).trans h

end Representation

namespace Representation

variable {k L G V : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {m : ℕ} [NeZero m]

/-- **Simple modules over a finite splitting field stay Schurian under scalar
extension.** Let `k` be a finite field of characteristic `p` containing a
primitive `m`-th root of unity, where the order of every `p`-regular element of
the finite group `G` divides `m`. Then every simple representation of `G` over
`k` has a one-dimensional endomorphism ring over `k`
(`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`), and hence
after scalar extension to any field extension `L` of `k` as well, by
`Representation.finrank_end_asModule_baseChange_of_eq_one`. This is the
endomorphism-ring leg of the descent from the finite field `k` to the arbitrary
extension `L`: the splitting property at the finite level propagates to every
extension. -/
theorem finrank_end_asModule_baseChange_eq_one_of_finite_of_hasEnoughRootsOfUnity
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule] :
    Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) = 1 :=
  finrank_end_asModule_baseChange_of_eq_one ρ
    (TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity p hdvd)

end Representation
