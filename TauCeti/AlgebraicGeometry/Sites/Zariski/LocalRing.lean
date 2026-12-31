/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.LocalSite
import TauCeti.Topology.Sheaves.Stalks.OnePoint

/-!
# The small Zariski site of a local ring

For a local ring `A`, the only open subset of `PrimeSpectrum A` (the underlying space of
`Spec A`) containing the closed point is the whole space, so every covering of the whole space
in the small Zariski site has the whole space as a member. So the site is local
(`PrimeSpectrum.isLocalSite_grothendieckTopology`, and
`CommRingCat.isLocalSite_grothendieckTopology` for the scheme `Spec A`). Hence every abelian
sheaf on it has vanishing cohomology in positive degrees, by
`CategoryTheory.Sheaf.subsingleton_H_succ_of_isLocalSite`, and every torsor under a sheaf of
groups on it is trivial, by `CategoryTheory.Sheaf.NonabelianH1.subsingleton_of_isLocalSite`.

## Main declarations

* `PrimeSpectrum.isLocalSite_grothendieckTopology`: the small Zariski site of the spectrum of a
  local ring is a local site.
* `CommRingCat.isLocalSite_grothendieckTopology`: the same for the underlying space of the scheme
  `Spec R` of a local ring `R`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

/-- **The small Zariski site of a local ring is local**: a covering of the whole space has a member
containing the closed point, and that member is the whole space. -/
instance PrimeSpectrum.isLocalSite_grothendieckTopology (A : Type u) [CommRing A] [IsLocalRing A] :
    (Opens.grothendieckTopology (PrimeSpectrum A)).IsLocalSite :=
  TopCat.isLocalSite_of_forall_eq_top (X := .of (PrimeSpectrum A)) (x := IsLocalRing.closedPoint A)
    fun V hV ↦ (IsLocalRing.closedPoint_mem_iff V).1 hV

/-- **The small Zariski site of the spectrum of a local ring is local**, stated for the underlying
space of the scheme `Spec R`, which is `PrimeSpectrum R` by definition. -/
instance CommRingCat.isLocalSite_grothendieckTopology (R : CommRingCat.{u}) [IsLocalRing R] :
    (Opens.grothendieckTopology (AlgebraicGeometry.Spec R)).IsLocalSite :=
  PrimeSpectrum.isLocalSite_grothendieckTopology R
