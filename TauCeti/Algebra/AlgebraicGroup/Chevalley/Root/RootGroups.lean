/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Gauss
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ConjugationWeight

/-!
# The root groups of a Chevalley group scheme

Let `D` be a Chevalley datum and let `G_D` be its group scheme over `ℤ`. The root subgroups of `G_D`
form a system of root groups for its split maximal torus and the root datum of `D`: they are closed
subgroups on which the torus acts through the roots, their Lie algebras and that of the torus span
`Lie G_D`, and opposite root subgroups satisfy the relation of `SL₂` with the coroots of `D`. The
root datum of `D` is defined from the weights of a representation; these properties describe it in
terms of the group scheme `G_D` and its torus.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.rootGroups`: the system of root groups of `G_D`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mulEquiv_rootGroups_rootPoints`: on points, the root groups are
  the root subgroups of `D`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII,
  Théorème 1.1 and 1.13.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open CategoryTheory WithConv TauCeti.AdditiveGroup

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The torus acts on a root subgroup through the root, in the lifted coordinates of the split
maximal torus. -/
private theorem hasConjugationWeight_splitMaximalTorus (γ : Fin t.numRoots) :
    (D.rootSubgroupCoordinateMap γ).hom.HasConjugationWeight
      D.splitMaximalTorus.coordinateMap.hom (.ofAdd (D.coordinateRootDatum.root γ)) := by
  let e := AddEquiv.toMultiplicative (Finsupp.domCongr (M := ℤ)
    (Equiv.ulift.symm : Fin t.rank ≃ ULift.{0} (Fin t.rank)))
  have hπ : D.splitMaximalTorus.coordinateMap.hom =
      (MonoidAlgebra.mapDomainBialgHom ℤ e.toMonoidHom).comp D.torusCoordinateMap.hom := by
    rw [splitMaximalTorus_coordinateMap, CommHopfAlgCat.hom_comp]
    refine congrArg (BialgHom.comp · _)
      (MonoidAlgebra.bialgHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _))
    rw [SplitTorus.uliftCoordinateRingIso_hom_apply, MonoidAlgebra.domCongr_single,
      MonoidAlgebra.mapDomainBialgHom_single, MulEquiv.coe_toMonoidHom]
  have hα : e (SplitTorus.weightCharacter (D.coordinateRoot γ)) =
      .ofAdd (D.coordinateRootDatum.root γ) := by
    rw [SplitTorus.toMultiplicative_domCongr_weightCharacter]
    apply Multiplicative.toAdd.injective
    ext i
    simp
  have h := (D.hasConjugationWeight_rootSubgroupCoordinateMap γ).mapDomainBialgHom_comp
    e.toMonoidHom
  rw [← hπ, MulEquiv.coe_toMonoidHom, hα] at h
  exact h

/-- Lifting the coordinates of the torus does not change the image of its Lie algebra. -/
private theorem range_dualCotangentMap_splitMaximalTorus :
    LinearMap.range (Derivation.dualCotangentMap D.splitMaximalTorus.coordinateMap.hom) =
      LinearMap.range (Derivation.dualCotangentMap (R := ℤ) D.torusCoordinateMap.hom) := by
  rw [splitMaximalTorus_coordinateMap, CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ?_)
  exact (BialgEquiv.dualCotangentMap_bijective (CommHopfAlgCat.ofIso
    (SplitTorus.uliftCoordinateRingIso ℤ t.rank))).2

/-- **The system of root groups of a Chevalley group scheme over `ℤ`**: the root subgroups of `D`,
for the split maximal torus and the root datum of `D`. -/
noncomputable def rootGroups : D.splitMaximalTorus.RootGroups D.coordinateRootDatum where
  rootHom := D.rootSubgroupCoordinateMap
  rootHom_surjective := D.rootSubgroupCoordinateMap_surjective
  hasConjugationWeight := D.hasConjugationWeight_splitMaximalTorus
  range_sup_iSup_range_eq_top := by
    rw [range_dualCotangentMap_splitMaximalTorus]
    exact D.range_dualCotangentMap_sup_iSup_range_eq_top
  mapDomain_mul_opposite γ A _ _ a b c hc := by
    apply ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).injective
    rw [map_mul, map_mul, map_mul, coordinateRootDatum_reflectionPerm,
      mulEquiv_mapDomain_rootSubgroupCoordinateMap, mulEquiv_mapDomain_rootSubgroupCoordinateMap,
      mulEquiv_mapDomain_rootSubgroupCoordinateMap, mulEquiv_mapDomain_rootSubgroupCoordinateMap,
      mulEquiv_corootPoints_splitMaximalTorus, corootPoints_apply]
    simp only [MulEquiv.apply_symm_apply, mul_comm (↑c⁻¹ : A)]
    exact D.rootSubgroupPoints_mul_opposite_eq_gauss γ A a b c hc

/-- The root group of `γ` is the root subgroup of `γ`. -/
@[simp]
theorem rootGroups_rootHom (γ : Fin t.numRoots) :
    D.rootGroups.rootHom γ = D.rootSubgroupCoordinateMap γ :=
  (rfl)

/-- On points, the root group of `γ` is the root subgroup of `γ`. -/
@[simp]
theorem mulEquiv_rootGroups_rootPoints (γ : Fin t.numRoots) (A : Type v) [CommRing A] [Algebra ℤ A]
    (a : Multiplicative A) :
    (D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) (D.rootGroups.rootPoints γ a) =
      D.rootSubgroupPoints γ A a := by
  rw [← ofAdd_toAdd a, SplitMaximalTorus.RootGroups.rootPoints_ofAdd, rootGroups_rootHom,
    mulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply]

end TauCeti.DynkinType.ChevalleyDatum
