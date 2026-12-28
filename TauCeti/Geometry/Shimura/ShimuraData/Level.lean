/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Pure
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.PointTopology.Separation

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
  `TauCeti.CompactOpenSubgroup.rightConjEquivalence g`. Conjugation by `g` followed by conjugation
  by `h` is conjugation by `g h`. In general it moves `K`: it fixes `K` exactly when `g` normalizes
  `K`.

The group `G(𝔸_f)` is locally compact and totally disconnected, so the levels form a basis of
neighbourhoods of the identity (`TauCeti.CompactOpenSubgroup.nhds_one_hasBasis`). In particular
levels exist, and the category of levels is cofiltered; both are found by instance search.

## Main definitions

* `TauCeti.Shimura.PureDatum.FiniteAdelicPoints D`: the group `G(𝔸_f)`.
* `TauCeti.Shimura.PureDatum.Hom.mapFiniteAdelicPoints f`: the continuous homomorphism
  `G(𝔸_f) → G'(𝔸_f)` of a morphism of data.
* `TauCeti.Shimura.PureDatum.rationalClosure D`: the closure of `G(ℚ)` in `G(𝔸_f)`.
* `TauCeti.Shimura.PureDatum.Level D`: the levels of `D`.

## Main results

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

/-- The group `G(𝔸_f)` of finite adelic points of a pure Shimura datum `(G, X)`. -/
abbrev FiniteAdelicPoints (D : PureDatum) : Type :=
  AdelicPoints.FiniteAdelicPoints ℤ ℚ D.G.obj.obj

section FiniteAdelicPoints

variable {D E F : PureDatum}

/-- The continuous homomorphism `G(𝔸_f) → G'(𝔸_f)` induced by a morphism `(G, X) ⟶ (G', X')` of pure
Shimura data. -/
noncomputable def Hom.mapFiniteAdelicPoints (f : D ⟶ E) :
    D.FiniteAdelicPoints →ₜ* E.FiniteAdelicPoints where
  toMonoidHom := BialgHom.mapDomain f.comap.hom
  continuous_toFun := f.comap.hom.continuous_mapDomain

/-- The map on finite adelic points is composition with the coordinate morphism. -/
theorem Hom.mapFiniteAdelicPoints_apply (f : D ⟶ E) (a : D.FiniteAdelicPoints) :
    f.mapFiniteAdelicPoints a = BialgHom.mapDomain f.comap.hom a :=
  (rfl)

/-- The identity morphism of a datum induces the identity on finite adelic points. -/
@[simp]
theorem id_mapFiniteAdelicPoints (a : D.FiniteAdelicPoints) :
    Hom.mapFiniteAdelicPoints (𝟙 D) a = a := by
  simp only [Hom.mapFiniteAdelicPoints_apply, id_comap, CommHopfAlgCat.hom_id_eq_bialgHom_id,
    BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The map on finite adelic points respects composition of morphisms of data. -/
@[simp]
theorem comp_mapFiniteAdelicPoints (f : D ⟶ E) (g : E ⟶ F) (a : D.FiniteAdelicPoints) :
    Hom.mapFiniteAdelicPoints (f ≫ g) a =
      g.mapFiniteAdelicPoints (f.mapFiniteAdelicPoints a) := by
  simp only [Hom.mapFiniteAdelicPoints_apply, comp_comap, CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The maps on rational and on finite adelic points commute with the diagonals. -/
@[simp]
theorem Hom.mapFiniteAdelicPoints_finiteDiagonal (f : D ⟶ E) (q : D.RationalPoints) :
    f.mapFiniteAdelicPoints (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj q) =
      AdelicPoints.finiteDiagonal ℤ ℚ E.G.obj.obj (f.mapRationalPoints q) := by
  rw [mapFiniteAdelicPoints_apply, AdelicPoints.mapDomain_finiteDiagonal,
    mapRationalPoints_apply]

/-- The closure of `G(ℚ)` in `G(𝔸_f)`. It can be larger than `G(ℚ)`, for example when `G` is a torus
with an infinite arithmetic subgroup. -/
noncomputable abbrev rationalClosure (D : PureDatum) : Subgroup D.FiniteAdelicPoints :=
  (AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).range.topologicalClosure

end FiniteAdelicPoints

/-- **The levels of a pure Shimura datum** `(G, X)`: the compact open subgroups of `G(𝔸_f)`, ordered
by inclusion. As a category it has a unique arrow `K' ⟶ K` when `K' ≤ K`, and none otherwise. -/
abbrev Level (D : PureDatum) : Type :=
  CompactOpenSubgroup D.FiniteAdelicPoints

namespace Level

variable {D : PureDatum}

-- Levels exist inside every neighbourhood of the identity, and any two have a common refinement, so
-- the category of levels is cofiltered.
example : IsCofiltered D.Level := inferInstance

/-- **The levels of the trivial group.** If `G` is the trivial group, then it has exactly one
level. -/
theorem nonempty_unique_of_augmentation_eq_bot
    (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥) : Nonempty (Unique D.Level) :=
  have : Subsingleton D.FiniteAdelicPoints :=
    AlgHom.subsingleton_withConv_of_augmentation_eq_bot hD
  ⟨⟨⟨Classical.arbitrary _⟩, fun K ↦ Subsingleton.elim K _⟩⟩

end Level

end TauCeti.Shimura.PureDatum
