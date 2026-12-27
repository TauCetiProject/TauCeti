/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Restricting a root pairing to a reflection-stable set of roots

Let `P` be a root pairing with weight space `M` and coweight space `N`, and let `p` be a property of
its roots which the reflections in the roots with `p` preserve. The roots with `p` and their coroots
form a root pairing on the same spaces `M` and `N`, with the same pairing
(`RootPairing.restrictIdx`). Its roots need not span, even if those of `P` do.

Three constructions are instances of this one:

* the indivisible roots, `RootPairing.indivisible`;
* the roots of one irreducible component, `RootPairing.ambientComponentPairing`;
* the roots of a standard Levi subgroup, `RootPairing.Base.leviPairing`.

The definition and its lemmas were first written for the indivisible roots, in
`TauCeti.LinearAlgebra.RootSystem.Indivisible`.

## Main definitions

* `RootPairing.restrictIdx`: the root pairing of the roots with `p`.
-/

public section

open Function

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (p : ι → Prop)
  (hp : ∀ i, p i → ∀ j, p (P.reflectionPerm i j) ↔ p j)

/-- The **restriction of a root pairing** to the roots with a property `p` which the reflections in
these roots preserve: the root pairing on the same weight and coweight spaces, with the same
pairing, whose roots are the roots with `p` and whose coroots are their coroots. The definition is
exposed, so that the roots and coroots of its instances reduce to those of `P`. -/
@[expose]
def restrictIdx : RootPairing {i // p i} R M N where
  toLinearMap := P.toLinearMap
  root := (Embedding.subtype _).trans P.root
  coroot := (Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm i := Equiv.Perm.subtypePerm (P.reflectionPerm i) (hp i i.property)
  reflectionPerm_root i j := P.reflectionPerm_root i j
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i j

@[simp]
theorem restrictIdx_toLinearMap : (P.restrictIdx p hp).toLinearMap = P.toLinearMap :=
  (rfl)

@[simp]
theorem restrictIdx_root (i : {i // p i}) : (P.restrictIdx p hp).root i = P.root i :=
  (rfl)

@[simp]
theorem restrictIdx_coroot (i : {i // p i}) : (P.restrictIdx p hp).coroot i = P.coroot i :=
  (rfl)

@[simp]
theorem coe_restrictIdx_reflectionPerm (i j : {i // p i}) :
    ((P.restrictIdx p hp).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  (rfl)

/-- Restricting the roots commutes with exchanging roots and coroots. -/
theorem restrictIdx_flip : (P.restrictIdx p hp).flip =
    P.flip.restrictIdx p fun i hi j ↦ by simpa using hp i hi j :=
  (rfl)

@[simp]
theorem restrictIdx_pairing (i j : {i // p i}) :
    (P.restrictIdx p hp).pairing i j = P.pairing i j :=
  (rfl)

@[simp]
theorem restrictIdx_root' (i : {i // p i}) : (P.restrictIdx p hp).root' i = P.root' i :=
  (rfl)

@[simp]
theorem restrictIdx_coroot' (i : {i // p i}) : (P.restrictIdx p hp).coroot' i = P.coroot' i :=
  (rfl)

@[simp]
theorem restrictIdx_reflection (i : {i // p i}) :
    (P.restrictIdx p hp).reflection i = P.reflection i := by
  ext x
  simp [reflection_apply]

@[simp]
theorem restrictIdx_coreflection (i : {i // p i}) :
    (P.restrictIdx p hp).coreflection i = P.coreflection i := by
  ext x
  simp [coreflection_apply]

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.restrictIdx p hp).IsValuedIn S :=
  ⟨fun i j ↦ by simpa using P.exists_value (S := S) i j⟩

@[simp]
theorem restrictIdx_pairingIn {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S]
    (i j : {i // p i}) : (P.restrictIdx p hp).pairingIn S i j = P.pairingIn S i j :=
  (rfl)

instance [P.IsReduced] : (P.restrictIdx p hp).IsReduced :=
  ⟨fun i j hij ↦ IsReduced.eq_or_eq_neg (P := P) i j (by simpa using hij)⟩

end RootPairing
