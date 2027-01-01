/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Comparison.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Generation

/-!
# Comparison homomorphisms between Chevalley groups over `ℤ`

Let `D` and `E` be Chevalley data of the same Dynkin type with character lattices `Λ(E) ≤ Λ(D)`.
The comparison on coordinate Hopf algebras (`comparisonCoordinateMap`) gives a homomorphism
`G_D → G_E` of group schemes over `ℤ`. It carries the root subgroup of every root of `D` to that of
`E`, with the same parameter, and it is dual to the inclusion `Λ(E) ≤ Λ(D)` on the tori. For
`Λ(E) = Λ(D)` it is an isomorphism. For `SL₂ → PGL₂` it is not.

## Main definitions

All declarations are in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

* `comparison`: the homomorphism `G_D → G_E`.
* `comparisonIso`: the isomorphism `G_D ≅ G_E` for equal character lattices.

## Main results

* `rootSubgroup_comp_comparison`, `torus_comp_comparison`: its restrictions to the root subgroups
  and the torus.
* `schemePointsMulEquiv_comp_comparison`: on scheme-valued points it is `comparisonPoints`.
* `eq_comparison`: it is determined by its restrictions to the root subgroups of the simple roots
  and their negatives.
* `comparison_self`, `comparison_comp`: identity and composition.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Théorème 4.1 and
  Corollaire 5.1.
* B. Conrad, *Reductive Group Schemes*, Theorems 6.1.16 and 6.1.17.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv
open scoped MonObj

namespace TauCeti.DynkinType.ChevalleyDatum

noncomputable section

variable {t : DynkinType} {ht : t.Valid} (D E F : ChevalleyDatum t ht)

/-- **The comparison of Chevalley groups over `ℤ`.** For Chevalley data `D` and `E` of the same type
with `Λ(E) ≤ Λ(D)`, the homomorphism of group schemes `G_D → G_E` over `ℤ` which is the identity on
root subgroups and restricts characters on the tori. -/
def comparison (h : E.weightLattice ≤ D.weightLattice) : D.groupScheme ⟶ E.groupScheme :=
  (hopfSpec (CommRingCat.of ℤ)).map (D.comparisonCoordinateMap E h).op

/-- The comparison is the spectrum of the comparison on coordinate algebras. -/
theorem comparison_def (h : E.weightLattice ≤ D.weightLattice) :
    D.comparison E h = (hopfSpec (CommRingCat.of ℤ)).map (D.comparisonCoordinateMap E h).op :=
  (rfl)

variable {D} (h : E.weightLattice ≤ D.weightLattice)

/-- **The comparison matches every root subgroup**, with the same parameter. -/
@[reassoc (attr := simp)]
theorem rootSubgroup_comp_comparison (γ : Fin t.numRoots) :
    D.rootSubgroup γ ≫ D.comparison E h = E.rootSubgroup γ := by
  rw [comparison_def, rootSubgroup_comp_hopfSpec_map,
    comparisonCoordinateMap_comp_rootSubgroupCoordinateMap,
    rootSubgroup_eq_eqToHom_comp_hopfSpec_map]

/-- **The comparison restricts characters**: on the tori it is the homomorphism dual to the
inclusion `Λ(E) ≤ Λ(D)`. -/
@[reassoc (attr := simp)]
theorem torus_comp_comparison :
    D.torus ≫ D.comparison E h =
      SplitTorus.ofLinearMap ℤ (D.weightLatticeInclusion E h) ≫ E.torus := by
  rw [comparison_def, torus_comp_hopfSpec_map, comparisonCoordinateMap_comp_torusCoordinateMap,
    torus_eq_eqToHom_comp_hopfSpec_map, SplitTorus.ofLinearMap_def,
    DiagonalizableGroup.groupSchemeMap_def, op_comp, Functor.map_comp]
  simp

/-- **On scheme-valued points over `A` the comparison is `comparisonPoints`.** -/
-- Not a `simp` lemma: `simp` rewrites `E.groupScheme` in the type of the left side.
theorem schemePointsMulEquiv_comp_comparison (A : Type) [CommRing A]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ D.groupScheme.X) :
    E.schemePointsMulEquiv A (p ≫ (D.comparison E h).hom.hom) =
      D.comparisonPoints E h A (D.schemePointsMulEquiv A p) := by
  obtain ⟨q, rfl⟩ := (D.groupSchemePointMulEquiv A).surjective p
  have hG (G : ChevalleyDatum t ht) : G.groupScheme =
      (hopfSpec (CommRingCat.of ℤ)).obj (Opposite.op G.coordinateHopfAlgebra) :=
    UniversalEnvelopingAlgebra.kostantToralGroupScheme_eq_hopfSpec _ _ _ _ _ _ _ _
  have h1 := CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain (R := ℤ) A (hG E) (hG D)
    (E.groupSchemePointMulEquiv A) (D.groupSchemePointMulEquiv A)
    (E.groupSchemePointMulEquiv_apply_left A) (D.groupSchemePointMulEquiv_apply_left A)
    (D.comparisonCoordinateMap E h) q
  -- `hG` holds by definition, so the transports along it are identities.
  have hc : D.comparison E h = eqToHom (hG D) ≫
      (hopfSpec (CommRingCat.of ℤ)).map (D.comparisonCoordinateMap E h).op ≫
        eqToHom (hG E).symm :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← hc, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply] at h1
  rw [h1, schemePointsMulEquiv_groupSchemePointMulEquiv,
    schemePointsMulEquiv_groupSchemePointMulEquiv,
    GeneralLinear.IntegralPointsPresentation.map_universalPoint,
    GeneralLinear.IntegralPointsPresentation.map_universalPoint,
    toConv_ofConv, toConv_ofConv, mulEquiv_mapDomain_comparisonCoordinateMap]

/-- **Uniqueness of the comparison**: a homomorphism of group schemes over `ℤ` that matches the root
subgroups of the simple roots and their negatives is the comparison. No condition on the tori is
needed. -/
theorem eq_comparison {f : D.groupScheme ⟶ E.groupScheme}
    (hpos : ∀ i, D.rootSubgroup (t.simpleIndex ht i) ≫ f = E.rootSubgroup (t.simpleIndex ht i))
    (hneg : ∀ i, D.rootSubgroup ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) ≫ f =
      E.rootSubgroup ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i))) :
    f = D.comparison E h :=
  D.groupScheme_hom_ext_of_simpleRoot f (D.comparison E h)
    (fun i ↦ (hpos i).trans (rootSubgroup_comp_comparison E h _).symm)
    fun i ↦ (hneg i).trans (rootSubgroup_comp_comparison E h _).symm

variable (D) in
/-- The comparison of a datum with itself is the identity. -/
@[simp]
theorem comparison_self : D.comparison D le_rfl = 𝟙 _ :=
  (eq_comparison D le_rfl (fun _ ↦ Category.comp_id _) fun _ ↦ Category.comp_id _).symm

/-- **Comparisons compose** along `Λ(F) ≤ Λ(E) ≤ Λ(D)`. -/
@[reassoc (attr := simp)]
theorem comparison_comp (k : F.weightLattice ≤ E.weightLattice) :
    D.comparison E h ≫ E.comparison F k = D.comparison F (k.trans h) :=
  eq_comparison F _ (fun i ↦ by simp) fun i ↦ by simp

variable (D) in
/-- **Chevalley data with the same character lattice have isomorphic group schemes over `ℤ`**, by
the comparison: neither the representation, nor the lattice in it, nor the weight basis matters. -/
def comparisonIso (heq : E.weightLattice = D.weightLattice) : D.groupScheme ≅ E.groupScheme where
  hom := D.comparison E heq.le
  inv := E.comparison D heq.ge

/-- The isomorphism of group schemes is the comparison. -/
@[simp]
theorem comparisonIso_hom (heq : E.weightLattice = D.weightLattice) :
    (D.comparisonIso E heq).hom = D.comparison E heq.le :=
  (rfl)

/-- The inverse isomorphism of group schemes is the reverse comparison. -/
@[simp]
theorem comparisonIso_inv (heq : E.weightLattice = D.weightLattice) :
    (D.comparisonIso E heq).inv = E.comparison D heq.ge :=
  (rfl)

/-- The inverse of the isomorphism of group schemes is the reverse comparison. -/
@[simp]
theorem comparisonIso_symm (heq : E.weightLattice = D.weightLattice) :
    (D.comparisonIso E heq).symm = E.comparisonIso D heq.symm :=
  Iso.ext rfl

variable (D) in
/-- The isomorphism of a datum with itself is the identity. -/
@[simp]
theorem comparisonIso_refl : D.comparisonIso D rfl = Iso.refl _ :=
  Iso.ext (by simp)

/-- The isomorphisms of group schemes compose. -/
@[simp]
theorem comparisonIso_trans (heq : E.weightLattice = D.weightLattice)
    (heq' : F.weightLattice = E.weightLattice) :
    D.comparisonIso E heq ≪≫ E.comparisonIso F heq' = D.comparisonIso F (heq'.trans heq) :=
  Iso.ext (by simp)

end

end TauCeti.DynkinType.ChevalleyDatum
