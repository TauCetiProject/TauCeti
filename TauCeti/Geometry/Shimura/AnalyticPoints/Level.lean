/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

/-!
# The category of levels of a pure Shimura datum

Let `D = (G, X)` be a pure Shimura datum. A level is a compact open subgroup `K` of `G(𝔸_f)`. The
levels are ordered by inclusion and index the tower of the spaces `Sh_K(G, X)`: there is an arrow
`K' ⟶ K` exactly when `K' ≤ K`, and it is then unique. All compact open subgroups are allowed; no
neatness is imposed.

The index is `TauCeti.CompactOpenSubgroup D.FiniteAdelicPoints`, so the results on compact open
subgroups of a topological group apply to it:

* the intersection of two levels is a level, `K ⊓ L`, contained in both;
* conjugation `K ↦ g⁻¹ K g` by `g ∈ G(𝔸_f)` is an automorphism of the category,
  `TauCeti.CompactOpenSubgroup.conjEquivalence g`. Conjugation by `g` followed by conjugation by
  `h` is conjugation by `g h`. In general it moves `K`: it fixes `K` exactly when `g` normalizes
  `K`.

The group `G(𝔸_f)` is locally compact and totally disconnected, so the levels form a basis of
neighbourhoods of the identity (`TauCeti.CompactOpenSubgroup.nhds_one_hasBasis`). In particular
levels exist, and the category of levels is cofiltered.

## Main definitions

* `TauCeti.Shimura.PureDatum.Level D`: the levels of `D`.

## Main results

* `TauCeti.Shimura.PureDatum.locallyCompactSpace_finiteAdelicPoints`: `G(𝔸_f)` is locally compact,
  so that `D.Level` is nonempty and cofiltered by instance search.
* `TauCeti.Shimura.PureDatum.Level.nonempty_unique_of_augmentation_eq_bot`: the trivial group has
  exactly one level.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–58
  and 5.29, p. 65.
-/

public section

open CategoryTheory
open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum

/-- **The levels of a pure Shimura datum** `(G, X)`: the compact open subgroups of `G(𝔸_f)`, ordered
by inclusion. As a category it has a unique arrow `K' ⟶ K` when `K' ≤ K`, and none otherwise. -/
abbrev Level (D : PureDatum) : Type :=
  CompactOpenSubgroup D.FiniteAdelicPoints

variable (D : PureDatum)

/-- The group `G(𝔸_f)` is locally compact. -/
instance locallyCompactSpace_finiteAdelicPoints : LocallyCompactSpace D.FiniteAdelicPoints :=
  have (v : IsDedekindDomain.HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  inferInstance

namespace Level

-- Levels exist inside every neighbourhood of the identity, and any two have a common refinement, so
-- the category of levels is cofiltered.
example : IsCofiltered D.Level := inferInstance

variable {D}

/-- **The levels of the trivial group.** If `G` is the trivial group, then it has exactly one
level. -/
theorem nonempty_unique_of_augmentation_eq_bot
    (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥) : Nonempty (Unique D.Level) :=
  have := subsingleton_finiteAdelicPoints_of_augmentation_eq_bot hD
  ⟨⟨⟨Classical.arbitrary _⟩, fun K ↦ Subsingleton.elim K _⟩⟩

end Level

end TauCeti.Shimura.PureDatum
