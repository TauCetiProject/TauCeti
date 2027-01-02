/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing

/-!
# Cocharacters and coroots for the root datum of a standard Levi subgroup

Let `T` be a split maximal torus of an affine group `G` over a commutative ring, and let `P` be a
root datum on the character lattice of `T` with a base `b`. For a set `J` of simple roots, the root
datum `b.leviPairing J` of the standard Levi subgroup has the same lattices as `P`, and its roots
are the roots of `P` in the span of `J`. So its coweights give the same cocharacters of `G` as those
of `P`, and its coroots give the same homomorphisms `𝔾ₘ → G`.

## Main results

* `TauCeti.SplitMaximalTorus.cocharacter_leviPairing`: the cocharacters for `b.leviPairing J`.
* `TauCeti.SplitMaximalTorus.corootPoints_leviPairing`: the coroots for `b.leviPairing J`, on
  points.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003), II.1.7–1.8 (the root
  datum of a standard Levi subgroup).
-/

public section

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] (T : SplitMaximalTorus R H r)
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- The cocharacter of a coweight is the same for the root datum of a standard Levi subgroup. -/
@[simp]
theorem cocharacter_leviPairing (b : P.Base) (J : Set b.support) (y : Y) :
    T.cocharacter (b.leviPairing J) y = T.cocharacter P y := by
  rw [b.leviPairing_def, cocharacter_restrictIdx]

/-- The coroots of the root datum of a standard Levi subgroup are, on points, those of the original
root datum. -/
@[simp]
theorem corootPoints_leviPairing {A : Type*} [CommRing A] [Algebra R A] (b : P.Base)
    (J : Set b.support) (i : leviRoots P b J) :
    T.corootPoints (A := A) (b.leviPairing J) i = T.corootPoints P i := by
  rw [corootPoints_def, corootPoints_def, cocharacter_leviPairing,
    RootPairing.Base.leviPairing_coroot]

end TauCeti.SplitMaximalTorus
