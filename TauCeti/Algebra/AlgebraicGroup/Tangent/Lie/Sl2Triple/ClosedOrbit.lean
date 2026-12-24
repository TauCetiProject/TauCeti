/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Stabilizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Kernel
import TauCeti.GroupTheory.Solvable.Basic

/-!
# Closed orbits of an integrated `sl₂` triple

Let `G` be an affine group of finite type over an algebraically closed field of characteristic zero.
An `sl₂` triple in the Lie algebra of `G` integrates to a morphism `SL₂ ⟶ G`, so `SL₂` acts on every
representation of `G`. Let `Z` be a closed orbit of `G` in the projective space of a representation,
and suppose that the rational points of the stabilizer of a point of `Z` form a solvable group. The
image of `SL₂(k)` in `G(k)` is not solvable
(`IsSl2Triple.not_isSolvable_range_mapDomain_sl2CoordinateMap`), so `SL₂` fixes no point of `Z`. A
closed orbit of `SL₂` in `Z` is therefore not a fixed point.

## Main results

* `IsSl2Triple.exists_isClosed_range_projectiveOrbitMap_subset`: a closed orbit of `G` with solvable
  stabilizers contains a closed orbit of `SL₂` that is not a fixed point.

## References

* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemma 21.42.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti WithConv

namespace IsSl2Triple

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **A closed orbit with solvable stabilizers contains a closed `SL₂`-orbit that is not a fixed
point.** Let `Z` be the orbit of the line `k ∙ m`, and suppose that `Z` is closed and that the
rational points of the stabilizer of the line form a solvable group. Then the morphism `SL₂ ⟶ G` of
an `sl₂` triple has a closed orbit in `Z`, the orbit of a line `k ∙ m'` that `SL₂` does not
preserve. -/
theorem exists_isClosed_range_projectiveOrbitMap_subset (t : IsSl2Triple h e f)
    (m : M) (hm : Module.IsUnimodular k m)
    [Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
      ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k))]
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    letI : Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M :=
      Comodule.Corestrict t.sl2CoordinateMap.hom.toCoalgHom
    ∃ (m' : M) (hm' : Module.IsUnimodular k m'),
      IsClosed (Set.range (Comodule.projectiveOrbitMap
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm')) ∧
      Set.range (Comodule.projectiveOrbitMap
        (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm') ⊆
          Set.range (Comodule.projectiveOrbitMap (H := H) m hm) ∧
      (k ∙ m').stabilizerHopfIdeal (SpecialLinear.coordinateHopfAlgebra k 2) ≠ ⊥ := by
  let : Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M :=
    Comodule.Corestrict t.sl2CoordinateMap.hom.toCoalgHom
  have hinv (g : WithConv (H →ₐ[k] k)) : Set.MapsTo (Comodule.projectivePointTranslation g).hom
      (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))
      (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)) :=
    Set.mapsTo_iff_image_subset.mpr
      (Comodule.image_projectivePointTranslation_range_projectiveOrbitMap g m hm).le
  obtain ⟨m', hm', hclosed', hsub⟩ :=
    Comodule.exists_isClosed_range_projectiveOrbitMap_subset_of_isClosed
      (H := SpecialLinear.coordinateHopfAlgebra k 2) hclosed
      ⟨_, AlgHom.kernelPoint (Bialgebra.counitAlgHom k H), rfl⟩ fun s ↦ by
        rw [BialgHom.projectivePointTranslation_corestrict]
        exact hinv _
  refine ⟨m', hm', hclosed', hsub, fun hbot ↦
    t.not_isSolvable_range_mapDomain_sl2CoordinateMap ?_⟩
  -- Otherwise `SL₂(k)` fixes the point `g • [m]` of `Z` for some `g`.
  obtain ⟨g, hg⟩ := (Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints
    m hm).ge ⟨hsub ⟨AlgHom.kernelPoint (Bialgebra.counitAlgHom k _), rfl⟩,
      Comodule.projectiveOrbitMap_kernelPoint_mem_closedPoints m' hm' _⟩
  dsimp only at hg
  -- So `g⁻¹ SL₂(k) g` lies in the stabilizer of `[m]`, whose rational points form a solvable group.
  refine Subgroup.isSolvable_of_forall_conj_mem (S := CommHopfAlgCat.quotientPointsSubgroup
    (_root_.CommHopfAlgCat.of k H) ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k)) g ?_
  rintro _ ⟨s, rfl⟩
  have hs := (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff
    (H := SpecialLinear.coordinateHopfAlgebra k 2) m' hm' s).mp (by
      rw [hbot, CommHopfAlgCat.quotientPointsSubgroup_bot]
      exact Subgroup.mem_top s)
  have hs' := Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint
    (H := SpecialLinear.coordinateHopfAlgebra k 2) s 1 m' hm'
  rw [mul_one, hs, BialgHom.projectivePointTranslation_corestrict] at hs'
  rwa [TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom, ← hg,
    Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint_eq_self_iff] at hs'

end IsSl2Triple
