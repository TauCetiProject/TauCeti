/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Invariant.Etale

/-!
# Unramified primes in an intermediate invariant ring

Let a finite group `G` act faithfully on a domain `B` with ring of invariants `A`, and let `C` be
the invariant ring of a subgroup `H`, essentially of finite type over `A`. A prime `p` of `A` is
unramified in `C` exactly when `P.inertia G ≤ H` for every prime `P` of `B` above `p`. This is
`Ideal.isUnramifiedAt_under_iff_inertia_le` quantified over the primes above `p`, and it is the
subgroup condition used to study unramifiedness in composita and normal closures.

No separability of the residue extensions is assumed: over imperfect residue fields, unramifiedness
includes the separability of the residue extensions of `C/A`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9, Exercise 4.
-/

public section

open Ideal

namespace TauCeti.RamificationInertia

variable (A C : Type*) {B G : Type*}
  [CommRing A] [CommRing B] [IsDomain B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B] [FaithfulSMul C B]
  [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  (H : Subgroup G) [IsGaloisGroup H C B] [Algebra.EssFiniteType A C]

/-- A prime of the base is unramified in an intermediate invariant ring exactly when all inertia
groups above it fix that ring. This criterion includes imperfect residue fields. -/
theorem isUnramifiedIn_iff_forall_inertia_le (p : Ideal A) :
    Algebra.IsUnramifiedIn C p ↔ ∀ P ∈ p.primesOver B, P.inertia G ≤ H := by
  have : FaithfulSMul G B := IsGaloisGroup.faithful A
  constructor
  · rintro h P ⟨_, _⟩
    have : (P.under C).LiesOver p := LiesOver.tower_bot P (P.under C) p
    exact (isUnramifiedAt_under_iff_inertia_le H P).mp (h (P.under C) inferInstance inferInstance)
  · intro h q _ _
    have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B H
    obtain ⟨⟨P, _, hPq⟩⟩ := q.nonempty_primesOver (S := B)
    have : P.LiesOver p := LiesOver.trans P q p
    simpa only [← over_def P q] using
      (isUnramifiedAt_under_iff_inertia_le (R := A) (S := C) H P).mpr
        (h P ⟨inferInstance, inferInstance⟩)

end TauCeti.RamificationInertia
