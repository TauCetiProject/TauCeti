/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# The identity component is characteristic

Every isomorphism of affine groups identifies their identity components: in coordinate
algebras, a Hopf algebra isomorphism matches the defining Hopf ideals. In particular every
automorphism of an affine group preserves its identity component, so the defining Hopf ideal is
fixed by inverse image along every automorphism. This allows the identity component of a normal
closed subgroup to be treated as a normal subgroup of the ambient group, using the
characteristic-subgroup criterion. The isomorphism form also identifies the identity components
of conjugate closed subgroups.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 2.37.
* The isomorphism form `HopfAlgebra.apply_mem_identityComponentHopfIdeal_iff` is adapted
  from the closed Tau Ceti pull request https://github.com/TauCetiProject/TauCeti/pull/24762.
-/

public section

open CategoryTheory

namespace TauCeti.HopfAlgebra

universe u v

variable {k : Type u} [Field k]

/-- An isomorphism of affine groups identifies their identity components: a Hopf algebra
isomorphism carries the defining Hopf ideal of the identity component onto that of the target. -/
theorem apply_mem_identityComponentHopfIdeal_iff {H K : Type v} [CommRing H]
    [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing K] [_root_.HopfAlgebra k K]
    [Algebra.FiniteType k K] (e : H ≃ₐc[k] K) {x : H} :
    e x ∈ identityComponentHopfIdeal (k := k) (H := K) ↔
      x ∈ identityComponentHopfIdeal (k := k) (H := H) :=
  ⟨fun h ↦ by simpa using apply_mem_identityComponentHopfIdeal e.symm.toBialgHom h,
    apply_mem_identityComponentHopfIdeal e.toBialgHom⟩

variable {H K : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k H] [Algebra.FiniteType k K]

/-- The inverse image of the identity component under an isomorphism of affine groups is the identity
component. In particular every automorphism of an affine group preserves its identity component. -/
@[simp]
theorem comapOfSurjective_identityComponentHopfIdeal (e : H ≅ K) :
    (identityComponentHopfIdeal (k := k) (H := K)).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 =
      identityComponentHopfIdeal (k := k) (H := H) := by
  ext x
  rw [HopfIdeal.mem_comapOfSurjective]
  exact apply_mem_identityComponentHopfIdeal_iff (_root_.CommHopfAlgCat.ofIso e)

end TauCeti.HopfAlgebra
