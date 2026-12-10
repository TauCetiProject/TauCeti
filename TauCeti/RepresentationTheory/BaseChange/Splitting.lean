/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Endomorphism
public import TauCeti.RepresentationTheory.BrauerCharacter.FiniteFieldSplitting

/-!
# Splitting data of a group algebra under scalar extension

Let `k` be a finite field, `L` a field extension of `k`, and `G` a finite group.
This file records the descent step of §2.3 that the chain consumes. A simple
representation of `G` over a finite field with enough roots of unity is Schurian
over `k` (`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`), and
the Schurian condition — a one-dimensional endomorphism ring — is preserved by
scalar extension to any field extension
(`Representation.finrank_end_asModule_baseChange`). Composing the two, a simple
representation over the finite field stays Schurian under scalar extension to
any field extension `L`
(`Representation.finrank_end_asModule_baseChange_eq_one_of_finite_of_hasEnoughRootsOfUnity`).
This is the endomorphism-ring leg of the descent from the finite field `k` to
the arbitrary extension `L`: the splitting property at the finite level
propagates to every extension.

Together with the criterion that a semisimple algebra is split exactly when
every simple left ideal has a one-dimensional endomorphism algebra
(`IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one`),
this is the input from which absolute simplicity of simple modules over a
splitting field, and the bijection on simple isomorphism classes under scalar
extension to an algebraic closure, are assembled.

## Main results

* `Representation.finrank_end_asModule_baseChange_eq_one_of_finite_of_hasEnoughRootsOfUnity`:
  simple representations over a finite field with enough roots of unity stay
  Schurian under scalar extension to any field extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University
  Press (2016), Chapter 9: splitting fields and scalar extension of simple
  modules, and Exercises 4 and 8(a), pp. 165–166.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k L G V : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {m : ℕ} [NeZero m]

/-- **Simple modules over a finite splitting field stay Schurian under scalar
extension.** Let `k` be a finite field of characteristic `p` containing a
primitive `m`-th root of unity, where the order of every `p`-regular element of
the finite group `G` divides `m`. Then every simple representation of `G` over
`k` has a one-dimensional endomorphism ring over `k`
(`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`), and hence
after scalar extension to any field extension `L` of `k` as well, by the
endomorphism comparison `Representation.finrank_end_asModule_baseChange`. This
is the endomorphism-ring leg of the descent from the finite field `k` to the
arbitrary extension `L`: the splitting property at the finite level propagates
to every extension. -/
theorem finrank_end_asModule_baseChange_eq_one_of_finite_of_hasEnoughRootsOfUnity
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule] :
    Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) = 1 :=
  (Representation.finrank_end_asModule_baseChange ρ).trans
    (TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity p hdvd)

end Representation
