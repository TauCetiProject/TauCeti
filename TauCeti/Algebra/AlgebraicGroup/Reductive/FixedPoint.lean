/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Translation
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import Mathlib.Topology.KrullDimension
import TauCeti.Algebra.AlgebraicGroup.Reductive.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Torus
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality

/-!
# Closed orbits of a reductive group and the order of its Weyl group

Let `G` be a reductive group over an algebraically closed field of characteristic zero, `T` a split
maximal torus and `Z` a closed orbit of `G` in the projective space of a representation. The torus
`T` has at least `dim Z + 1` fixed points on `Z`
(`IsClosed.add_one_le_encard_fixed_of_le_topologicalKrullDim`) and at most as many as the Weyl group
has elements (`TauCeti.HopfIdeal.IsMaximalTorus.encard_fixed_range_projectiveOrbitMap_le`), because
`T` is its own centralizer. So the dimension of `Z` is less than the order of the Weyl group.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.add_one_le_card_weylGroup_of_le_topologicalKrullDim`: the
  dimension of a closed orbit is less than the order of the Weyl group.

## References

* J. S. Milne, *Algebraic Groups* (online notes, v2.00), Lemma 21.41.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The dimension of a closed orbit of a reductive group in projective space is less than the
order of the Weyl group.** The dimension is bounded below by a natural number `d`, as in
`IsClosed.add_one_le_encard_fixed_of_le_topologicalKrullDim`. -/
theorem add_one_le_card_weylGroup_of_le_topologicalKrullDim
    (hH : reductiveCommHopfAlgProperty k H) {r : ℕ} (T : SplitMaximalTorus k H.obj r)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)))
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := H) m hm))) :
    d + 1 ≤ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
  let : Comodule k (MonoidAlgebra k (SplitTorus.characterGroup (ULift.{u} (Fin r)))) M :=
    Comodule.Corestrict T.coordinateMap.hom.toCoalgHom
  have h := hclosed.add_one_le_encard_fixed_of_le_topologicalKrullDim
    (X := SplitTorus.characterGroup (ULift.{u} (Fin r))) (fun t ↦ by
      rw [BialgHom.projectivePointTranslation_corestrict, Set.mapsTo_iff_image_subset]
      exact (Comodule.image_projectivePointTranslation_range_projectiveOrbitMap _ m hm).le) d hd
  simp only [BialgHom.projectivePointTranslation_corestrict] at h
  have hT : HopfIdeal.IsMaximalTorus k H.obj
      (HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective) :=
    T.definingIdeal_def ▸ HopfIdeal.isMaximalTorus_of_baseChange _ _ (Iso.refl _)
      (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient) (HopfIdeal.map_id _)
      (T.isMaximalTorus_geometricFiber k)
  have hcard := h.trans (hT.encard_fixed_range_projectiveOrbitMap_le (by
    rw [T.centralizerHopfIdeal_eq_definingIdeal hH, T.definingIdeal_def]) m hm)
  rw [ENat.card_eq_coe_natCard] at hcard
  exact_mod_cast hcard

end TauCeti.reductiveCommHopfAlgProperty
