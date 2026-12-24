/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Stabilizer.Basic
import TauCeti.GroupTheory.Solvable.Basic

/-!
# Closed orbits with solvable stabilizers under a homomorphism of groups

Let `S ⟶ G` be a homomorphism of affine groups of finite type over an algebraically closed field,
so that `S` acts on every representation of `G`. Let `Z` be a closed orbit of `G` in the projective
space of a representation, and suppose that the rational points of the stabilizer of a point of `Z`
form a solvable group. If the image of `S(k)` in `G(k)` is not solvable, then `S` fixes no point of
`Z`. A closed orbit of `S` in `Z` is therefore not a fixed point.

This applies to the morphism `SL₂ ⟶ G` of an `sl₂` triple in characteristic zero, by
`IsSl2Triple.not_isSolvable_range_mapDomain_sl2CoordinateMap`.

## Main results

* `BialgHom.exists_isClosed_range_projectiveOrbitMap_subset`: a closed orbit of `G` with solvable
  stabilizers contains a closed orbit of `S` that is not a fixed point.

## References

* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemma 21.42.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti WithConv

namespace BialgHom

universe u

variable {k H K : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K]
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **A closed orbit with solvable stabilizers contains a closed orbit, not a fixed point, of every
group with nonsolvable image.** Let `Z` be the orbit of the line `k ∙ m` under `G`, and suppose that
`Z` is closed and that the rational points of the stabilizer of the line form a solvable group. Let
`φ` be the coordinate map of a homomorphism `S ⟶ G` such that the image of `S(k)` in `G(k)` is not
solvable. Then `S` has a closed orbit in `Z`, the orbit of a line `k ∙ m'` that `S` does not
preserve. -/
theorem exists_isClosed_range_projectiveOrbitMap_subset (φ : H →ₐc[k] K)
    (hφ : ¬ Group.IsSolvable (BialgHom.mapDomain (A := k) φ).range)
    (m : M) (hm : Module.IsUnimodular k m)
    [Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
      ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k))]
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    letI : Comodule k K M := Comodule.Corestrict φ.toCoalgHom
    ∃ (m' : M) (hm' : Module.IsUnimodular k m'),
      IsClosed (Set.range (Comodule.projectiveOrbitMap (H := K) m' hm')) ∧
      Set.range (Comodule.projectiveOrbitMap (H := K) m' hm') ⊆
          Set.range (Comodule.projectiveOrbitMap (H := H) m hm) ∧
      (k ∙ m').stabilizerHopfIdeal K ≠ ⊥ := by
  let : Comodule k K M := Comodule.Corestrict φ.toCoalgHom
  have hinv (g : WithConv (H →ₐ[k] k)) : Set.MapsTo (Comodule.projectivePointTranslation g).hom
      (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))
      (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)) :=
    Set.mapsTo_iff_image_subset.mpr
      (Comodule.image_projectivePointTranslation_range_projectiveOrbitMap g m hm).le
  obtain ⟨m', hm', hclosed', hsub⟩ :=
    Comodule.exists_isClosed_range_projectiveOrbitMap_subset_of_isClosed (H := K) hclosed
      ⟨_, AlgHom.kernelPoint (Bialgebra.counitAlgHom k H), rfl⟩ fun s ↦ by
        rw [BialgHom.projectivePointTranslation_corestrict]
        exact hinv _
  refine ⟨m', hm', hclosed', hsub, fun hbot ↦ hφ ?_⟩
  -- Otherwise `S(k)` fixes the point `g • [m]` of `Z` for some `g`.
  obtain ⟨g, hg⟩ := (Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints
    m hm).ge ⟨hsub ⟨AlgHom.kernelPoint (Bialgebra.counitAlgHom k _), rfl⟩,
      Comodule.projectiveOrbitMap_kernelPoint_mem_closedPoints m' hm' _⟩
  dsimp only at hg
  -- So the conjugate by `g⁻¹` of the image of `S(k)` lies in the stabilizer of `[m]`, whose
  -- rational points form a solvable group.
  refine Subgroup.isSolvable_of_forall_conj_mem (S := CommHopfAlgCat.quotientPointsSubgroup
    (_root_.CommHopfAlgCat.of k H) ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k)) g ?_
  rintro _ ⟨s, rfl⟩
  have hs := (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff
    (H := K) m' hm' s).mp (by
      rw [hbot, CommHopfAlgCat.quotientPointsSubgroup_bot]
      exact Subgroup.mem_top s)
  have hs' := Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint
    (H := K) s 1 m' hm'
  rw [mul_one, hs, BialgHom.projectivePointTranslation_corestrict] at hs'
  rwa [TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom, ← hg,
    Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint_eq_self_iff] at hs'

end BialgHom
