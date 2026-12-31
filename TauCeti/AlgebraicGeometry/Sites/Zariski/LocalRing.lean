/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
import TauCeti.Topology.Sheaves.Stalks.OnePoint

/-!
# The small Zariski site of a local ring

For a local ring `A`, the only open subset of `PrimeSpectrum A` (the underlying space of
`Spec A`) containing the closed point is the whole space, so every covering of the whole space
in the small Zariski site has the whole space as a member. So the site is local
(`PrimeSpectrum.isLocalSite_grothendieckTopology`): every abelian sheaf on it has vanishing
cohomology in positive degrees, by `CategoryTheory.Sheaf.subsingleton_H_succ_of_isLocalSite`.
Likewise every torsor under a sheaf of groups on this site has a global section, and
`NonabelianH1 G` is a point for every sheaf of groups `G`.

## Main declarations

* `PrimeSpectrum.isLocalSite_grothendieckTopology`: the small Zariski site of the spectrum of a
  local ring is a local site.
* `CategoryTheory.Sheaf.NonabelianH1.subsingleton_of_isLocalRing`: for a local ring `A` and a
  sheaf of groups `G` on the small Zariski site of `PrimeSpectrum A`, `NonabelianH1 G` is a
  subsingleton.
-/

public section

open CategoryTheory TopologicalSpace

universe w u

/-- **The small Zariski site of a local ring is local**: a covering of the whole space has a member
containing the closed point, and that member is the whole space. -/
instance PrimeSpectrum.isLocalSite_grothendieckTopology (A : Type u) [CommRing A] [IsLocalRing A] :
    (Opens.grothendieckTopology (PrimeSpectrum A)).IsLocalSite :=
  TopCat.isLocalSite_of_forall_eq_top (X := .of (PrimeSpectrum A)) (x := IsLocalRing.closedPoint A)
    fun V hV ↦ (IsLocalRing.closedPoint_mem_iff V).1 hV

namespace CategoryTheory.Sheaf.NonabelianH1

/-- On the small Zariski site of the spectrum of a local ring, every torsor under a sheaf of
groups is trivial: a covering of the whole space has a member containing the closed point, and
that member is the whole space. -/
instance subsingleton_of_isLocalRing (A : Type u) [CommRing A] [IsLocalRing A]
    (G : Sheaf (Opens.grothendieckTopology (PrimeSpectrum A)) GrpCat.{w}) :
    Subsingleton (NonabelianH1 G) :=
  subsingleton_of_isTerminal_of_id_mem Limits.isTerminalTop fun S hS ↦ by
    obtain ⟨V, f, hf, hV⟩ :=
      (Opens.mem_grothendieckTopology _).1 hS (IsLocalRing.closedPoint A) trivial
    obtain rfl := (IsLocalRing.closedPoint_mem_iff V).1 hV
    rwa [Subsingleton.elim f (𝟙 ⊤)] at hf

end CategoryTheory.Sheaf.NonabelianH1
