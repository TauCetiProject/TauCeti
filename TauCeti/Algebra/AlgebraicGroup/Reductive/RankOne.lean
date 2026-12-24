/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.CompleteQuotient
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Reductive.FixedPoint
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.StabilizerDimension
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.ClosedOrbit
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Flag varieties and Weyl groups of semisimple rank one

Let `G` be a reductive group over an algebraically closed field `k` of characteristic zero, `T` a
split maximal torus and `B` a Borel subgroup. If `G` is not a torus, then its Weyl group is
nontrivial. If the Weyl group has exactly two elements, then the flag variety `G/B` is the
projective line.

The quotient `G/B` is a closed orbit `Z` of `G` in the projective space of a representation. Two
facts bound its dimension.

* The dimension of `Z` is less than the order of the Weyl group, by counting the fixed points of `T`
  (`TauCeti.reductiveCommHopfAlgProperty.add_one_le_card_weylGroup_of_le_topologicalKrullDim`).
* If `G` is not a torus, its Lie algebra contains an `sl₂` triple, which integrates to a morphism
  `SL₂ ⟶ G` with central kernel. The group `SL₂(k)` is not solvable, so it fixes no point of `Z`,
  since the stabilizers are conjugates of the solvable group `B(k)`. A closed orbit of `SL₂` in `Z`
  therefore has positive dimension
  (`IsSl2Triple.exists_isClosed_range_projectiveOrbitMap_subset`).

So the Weyl group has at least two elements. If it has two, then `Z` has dimension one and is a
closed orbit of `SL₂`, that is, a projective line.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.nontrivial_weylGroup`: the Weyl group of a reductive group
  that is not a torus is nontrivial.
* `TauCeti.reductiveCommHopfAlgProperty.nonempty_fppfHomogeneousQuotient_iso_projectiveLine`: if the
  Weyl group has order two, then `G/B` is the projective line.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 20 and Theorem 21.11.
* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemmas 21.41 and 21.42.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The projective line in `G/B`.** Let `G` be a reductive group that is not a torus, `T` a
split maximal torus, and `Z` a closed orbit in projective space of a line whose stabilizer has a
solvable group of rational points. The Weyl group of `T` has at least two elements, and if it has
no more, then `Z` is an orbit of `SL₂` and a projective line. -/
private theorem two_le_card_weylGroup_and_nonempty_iso_projectiveLine
    (hH : reductiveCommHopfAlgProperty k H) (htorus : ¬ torusCommHopfAlgProperty k H)
    {r : ℕ} (T : SplitMaximalTorus k H.obj r)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    [Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup H.obj ((k ∙ m).stabilizerHopfIdeal H)
      (CommAlgCat.of k k))]
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    2 ≤ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ∧
      (Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ≤ 2 →
        Nonempty (Over.mk (Comodule.projectiveOrbitToSpec (H := H) m hm) ≅
          Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))))) := by
  have := hH.smooth
  have := hH.geometricallyConnected.irreducibleSpace
  have := (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k
    2).irreducibleSpace
  have := isReduced_of_smooth k H
  obtain ⟨h, e, f, t⟩ := hH.exists_isSl2Triple htorus
  let : Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M :=
    Comodule.Corestrict t.sl2CoordinateMap.hom.toCoalgHom
  obtain ⟨m', hm', hclosed', hsub, hne⟩ :=
    t.exists_isClosed_range_projectiveOrbitMap_subset m hm hclosed
  have hone := Comodule.one_le_topologicalKrullDim_range_projectiveOrbitMap
    (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm' hne
  refine ⟨hH.add_one_le_card_weylGroup_of_le_topologicalKrullDim T m hm hclosed 1
    (hone.trans (Topology.IsInducing.topologicalKrullDim_le
      (Topology.IsEmbedding.inclusion hsub).isInducing)), fun hcard ↦ ?_⟩
  -- Both orbits have dimension one, so they are equal.
  have hrange : Set.range (Comodule.projectiveOrbitMap
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm') =
      Set.range (Comodule.projectiveOrbitMap (H := H) m hm) := by
    by_contra hneq
    obtain ⟨n, hn⟩ := Comodule.exists_topologicalKrullDim_range_projectiveOrbitMap_eq_natCast
      (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm'
    rw [hn] at hone
    have hle := (Comodule.isIrreducible_range_projectiveOrbitMap (H := H) m hm)
      |>.topologicalKrullDim_add_one_le hclosed' (hsub.ssubset_of_ne hneq)
    rw [hn] at hle
    have := hH.add_one_le_card_weylGroup_of_le_topologicalKrullDim T m hm hclosed (n + 1)
      (by exact_mod_cast hle)
    have : 1 ≤ n := by exact_mod_cast hone
    omega
  obtain ⟨i⟩ := SpecialLinear.Borel.nonempty_projectiveOrbitScheme_iso_projectiveLine_of_isClosed
    m' hm' hclosed' hne
  let j := IsImmersion.isoOfRangeEq (Comodule.projectiveOrbitι (H := H) m hm)
    (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm')
    (by rw [Comodule.range_projectiveOrbitι, Comodule.range_projectiveOrbitι, hrange])
  refine ⟨Over.isoMk (g := Over.mk (Comodule.projectiveOrbitToSpec
    (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm')) j ?_ ≪≫ i⟩
  simp [Comodule.projectiveOrbitToSpec_def, j]

/-- Let `G` be a reductive group that is not a torus and `B` a Borel subgroup. The Weyl group has at
least two elements, and if it has no more, then `G/B` is the projective line. -/
private theorem two_le_card_weylGroup_and_nonempty_fppfHomogeneousQuotient_iso
    (hH : reductiveCommHopfAlgProperty k H) (htorus : ¬ torusCommHopfAlgProperty k H)
    {r : ℕ} (T : SplitMaximalTorus k H.obj r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B) :
    2 ≤ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ∧
      (Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ≤ 2 →
        Nonempty (CommHopfAlgCat.fppfHomogeneousQuotient H.obj B ≅ CommAlgCat.pointsSheaf
          (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))))) := by
  have := hH.smooth
  have := isReduced_of_smooth k H
  obtain ⟨M, _, _, _, _, m, hm, ⟨E⟩, hstab⟩ :=
    HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints_and_mem_iff B
  have hproper : IsProper (Comodule.projectiveOrbitToSpec (H := H) m hm) := hB.isProper_hom E
  -- The stabilizer of the line has the rational points of `B`, which form a solvable group.
  have hpoints : CommHopfAlgCat.quotientPointsSubgroup H.obj ((k ∙ m).stabilizerHopfIdeal H)
      (CommAlgCat.of k k) = CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) :=
    Subgroup.ext fun a ↦
      (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm a).trans (hstab a).symm
  have hsolv : Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup H.obj
      ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k)) := by
    have hBprop := ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop
    have := hBprop.geometricallySolvable.isSolvable
    rw [hpoints]
    exact Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  obtain ⟨h2, hiso⟩ := two_le_card_weylGroup_and_nonempty_iso_projectiveLine hH htorus T m hm
    (Comodule.isClosed_range_projectiveOrbitMap_of_isProper m hm)
  exact ⟨h2, fun h ↦ (hiso h).map fun i ↦ E ≪≫ (CommAlgCat.pointsSheafFunctor k).mapIso i⟩

namespace reductiveCommHopfAlgProperty

variable {r : ℕ}

/-- **The Weyl group of a reductive group that is not a torus is nontrivial**, for every split
maximal torus `T`. -/
theorem nontrivial_weylGroup (hH : reductiveCommHopfAlgProperty k H)
    (htorus : ¬ torusCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r) :
    Nontrivial (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
  obtain ⟨B, hB⟩ := HopfIdeal.exists_minimal_isBorelCandidate H
  exact Finite.one_lt_card_iff_nontrivial.mp
    (two_le_card_weylGroup_and_nonempty_fppfHomogeneousQuotient_iso hH htorus T
      ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩)).1

/-- **The flag variety of a reductive group of semisimple rank one is the projective line.** Let `G`
be a reductive group whose Weyl group, for some split maximal torus, has order two. For every Borel
subgroup `B`, the fppf homogeneous quotient `G/B` is represented by the projective line `ℙ(k²)` of
lines in `k²`. -/
theorem nonempty_fppfHomogeneousQuotient_iso_projectiveLine
    (hH : reductiveCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r)
    (hW : Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) = 2)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B) :
    Nonempty (CommHopfAlgCat.fppfHomogeneousQuotient H.obj B ≅ CommAlgCat.pointsSheaf
      (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k))))) := by
  refine (two_le_card_weylGroup_and_nonempty_fppfHomogeneousQuotient_iso hH (fun htorus ↦ ?_)
    T hB).2 hW.le
  have : Coalgebra.IsCocomm k H := htorus.isCocomm
  rw [BialgHom.weylGroup_eq_bot_of_isCocomm, Subgroup.card_bot] at hW
  exact absurd hW (by decide)

end reductiveCommHopfAlgProperty

end TauCeti
