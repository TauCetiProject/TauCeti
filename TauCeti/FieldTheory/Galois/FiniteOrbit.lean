/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RingTheory.Invariant.Minpoly

/-!
# Artin's theorem for actions with finite orbits

Let a group `G` act on a field `L` by automorphisms fixing the image of a field `K`. Suppose
every fixed element comes from `K`. For an element with finite orbit, its minimal polynomial
splits over `L` into distinct linear factors by `TauCeti.RingTheory.Invariant.Minpoly`.
Consequently the extension is Galois if it is algebraic or if every orbit is finite.

The group need not be finite, act faithfully or carry a topology. For the fixed field of a
subgroup of `Gal(L/K)` see `TauCeti.FieldTheory.Galois.FiniteIndex`.

## Main results

* `TauCeti.Algebra.IsInvariant.isGalois_of_isAlgebraic` and
  `TauCeti.Algebra.IsInvariant.isGalois_of_finite_orbit`: for fields `K` and `L`, the extension
  is Galois if it is algebraic or if all orbits are finite.
  Taking `K = FixedPoints.subfield G L` gives the fixed subfield case without faithfulness.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials.
-/

public section

open Polynomial MulAction

namespace TauCeti.Algebra.IsInvariant

section Field

variable (K : Type*) {L : Type*} (G : Type*) [Field K] [Field L] [Algebra K L] [Group G]
  [MulSemiringAction G L] [SMulCommClass G K L] [Algebra.IsInvariant K L G]

include G in
/-- **Infinite Artin's theorem**: a field algebraic over the invariants of a group action is Galois
over them. The minimal polynomial of an element splits as the separable product of `X - y` over its
finite orbit. -/
theorem isGalois_of_isAlgebraic [Algebra.IsAlgebraic K L] : IsGalois K L where
  to_normal :=
    { isAlgebraic := Algebra.IsAlgebraic.isAlgebraic
      splits' x := by
        rw [map_minpoly_eq_prod_orbit K ((Algebra.IsIntegral.isIntegral (R := K) x).finite_orbit G)]
        exact Splits.prod fun y _ ↦ Splits.X_sub_C y }
  to_isSeparable := ⟨fun x ↦ isSeparable_of_isIntegral K G (Algebra.IsIntegral.isIntegral x)⟩

variable {G} in
/-- **Artin's theorem for finite orbits**: if every orbit of a group acting on a field is finite,
the field is Galois over the invariants. -/
theorem isGalois_of_finite_orbit (h : ∀ x : L, (orbit G x).Finite) : IsGalois K L :=
  have : Algebra.IsIntegral K L := ⟨fun x ↦ isIntegral_of_finite_orbit K (h x)⟩
  isGalois_of_isAlgebraic K G

end Field

end TauCeti.Algebra.IsInvariant
