/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.LaurentLine.Basic
public import TauCeti.RingTheory.Perfect.MonoidAlgebra

/-!
# Perfectness of the algebras of the Laurent line cover

Let `S` be a perfect ring of exponential characteristic `p` and `G` an additive commutative group
on which multiplication by `p` is bijective. Then the torus algebra `S[G]`, the point algebra `S`
and, for `G` linearly ordered, the disc algebra `S[G₊]` are perfect. These are the algebras of
`CategoryTheory.LaurentLine.torusOrPoint` and `CategoryTheory.LaurentLine.twoDiscs`.

* `CategoryTheory.LaurentLine.perfectRing_torusOrPoint`: the torus and point algebras are perfect.
* `CategoryTheory.LaurentLine.perfectRing_twoDiscs`: the disc algebras are perfect.

## Provenance

Adapted from https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0),
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean`
(`New.Variety.PerfectLine.perfectRing_pointOrTorus`), generalized from `ℚ` to any group on which
multiplication by `p` is bijective, and extended to the discs.
-/

public section

universe u

namespace CategoryTheory.LaurentLine

variable {p : ℕ} {S G : Type u} [CommRing S] [ExpChar S p] [PerfectRing S p] [AddCommGroup G]

/-- The torus algebra `S[G]` and the point algebra `S` are perfect when multiplication by `p` is
bijective on `G`. -/
theorem perfectRing_torusOrPoint (hG : Function.Bijective fun g : G ↦ p • g) (b : Bool) :
    PerfectRing (torusOrPoint S G b) p := by
  cases b
  · exact ‹PerfectRing S p›
  · exact TauCeti.AddMonoidAlgebra.perfectRing_of_bijective p hG

/-- The disc algebra `S[G₊]` is perfect when multiplication by `p` is bijective on `G`. -/
theorem perfectRing_twoDiscs [LinearOrder G] [IsOrderedAddMonoid G]
    (hG : Function.Bijective fun g : G ↦ p • g) (b : Bool) :
    PerfectRing (twoDiscs S G b) p := by
  refine TauCeti.AddMonoidAlgebra.perfectRing_of_bijective p ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
  · exact Subtype.ext (hG.1 (congrArg Subtype.val h))
  · obtain ⟨g, hg⟩ := hG.2 x.val
    -- a preimage of a nonnegative element under multiplication by `p` is nonnegative
    refine ⟨⟨g, (nsmul_nonneg_iff (expChar_pos S p).ne').1 ?_⟩, Subtype.ext hg⟩
    rw [show p • g = x.val from hg]
    exact x.property

end CategoryTheory.LaurentLine
