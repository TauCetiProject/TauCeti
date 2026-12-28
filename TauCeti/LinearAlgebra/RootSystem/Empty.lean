/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# The root pairing without roots

A perfect pairing between two modules is a root pairing with no roots. For a finite free
`ℤ`-module and its dual this is the root datum of a torus. It is reduced, and its only base is
empty, and its Weyl group is trivial.

## Main definitions

* `RootPairing.ofIsEmpty`: the root pairing of a perfect pairing, indexed by an empty type.
* `RootPairing.Base.ofIsEmpty`: the empty base of a root pairing without roots.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [IsEmpty ι]

variable (ι) in
/-- The root pairing without roots of a perfect pairing. -/
def ofIsEmpty (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] : RootPairing ι R M N where
  __ := p
  isPerfPair_toLinearMap := ‹_›
  root := .ofIsEmpty
  coroot := .ofIsEmpty
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The pairing of `RootPairing.ofIsEmpty` is the given perfect pairing. -/
@[simp]
theorem ofIsEmpty_toLinearMap (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] :
    (ofIsEmpty ι p).toLinearMap = p := (rfl)

/-- A root pairing without roots is reduced. -/
instance isReduced_of_isEmpty (P : RootPairing ι R M N) : P.IsReduced where
  eq_or_eq_neg := isEmptyElim

/-- The empty base of a root pairing without roots. -/
def Base.ofIsEmpty (P : RootPairing ι R M N) : P.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- The support of `RootPairing.Base.ofIsEmpty` is empty. -/
@[simp]
theorem Base.ofIsEmpty_support (P : RootPairing ι R M N) :
    (Base.ofIsEmpty P).support = ∅ := (rfl)

/-- A root pairing without roots has trivial Weyl group, there being no reflections. -/
@[simp]
theorem weylGroup_eq_bot_of_isEmpty (P : RootPairing ι R M N) : P.weylGroup = ⊥ := by
  rw [weylGroup, Set.range_eq_empty, Subgroup.closure_empty]

end RootPairing
