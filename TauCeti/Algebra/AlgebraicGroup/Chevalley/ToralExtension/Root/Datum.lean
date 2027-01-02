/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The root datum of a toral extension

Let `E` be a toral extension of a Chevalley datum `D` of type `t`: a split torus with character
lattice `ℤ^κ` that contains the torus of `D` and acts on each root vector through a character. This
file defines the root datum of `E`. Its character lattice is `ℤ^κ`, its roots are the characters
`E.root γ` by which the torus acts on the root vectors, and its coroots are the coroots of `D`, as
cocharacters of the larger torus. The roots and coroots pair as those of `t`.

Restriction of characters to the torus of `D` is a morphism from the root datum of `E` to that of
`D`. Its kernel is the group of characters that pair to zero with all coroots. So the root datum of
`E` is not semisimple unless the two tori agree, and the same roots occur with different lattices.
For instance the root data of `GLₙ` arise in this way from those of `SLₙ`.

If `κ = Fin r`, the root datum is also given on the character lattice `ULift (Fin r) →₀ ℤ` of the
standard split torus.

## Main definitions

* `ToralExtension.rootDatum`: the root datum of `E`.
* `ToralExtension.rootDatumHom`: restriction of characters, as a
  morphism to the root datum of `D`.
* `ToralExtension.rootDatumBase`: the simple roots of `t`, as a
  base of the root datum of `E`.
* `ToralExtension.rootDatumEquivMap`: a change of coordinates on the larger torus, as an
  equivalence of root data.
* `ToralExtension.coordinateRootDatum` and
  `ToralExtension.coordinateRootDatumBase`: the root datum and the
  base on the character lattice of the standard split torus.

## Main results

* `ToralExtension.rootDatum_pairing`: the roots and coroots pair
  as those of `t`.
* `ToralExtension.restrictWeightLattice_weight`, `ToralExtension.restrictWeightLattice_root` and
  `ToralExtension.restrictWeightLattice_simpleRoot`: the weights, the roots and the simple roots
  restrict to those of `D`.
* `ToralExtension.map_restrictWeightLattice`: restriction of characters after a change of
  coordinates on the larger torus.
* `ToralExtension.corootKer_rootDatum` and `ToralExtension.corootKer_coordinateRootDatum`: the
  characters that pair to zero with all coroots are those that are trivial on the torus of `D`.
* `ToralExtension.hasCartanType_rootDatum` and
  `ToralExtension.hasCartanType_coordinateRootDatum`: both root
  data are of type `t`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXI, §6.

The construction follows that of `ChevalleyDatum.rootDatum` and `ChevalleyDatum.coordinateRootDatum`
in `Chevalley.Root.Datum` (The Tau Ceti contributors, Richard Eager).
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type}

section Restrict

variable (E : D.ToralExtension κ)

/-- Restriction of characters from the larger torus to the torus of `D`, whose character lattice is
the lattice `Λ(D)` spanned by the weights of `D`. In the chosen basis of `Λ(D)` this is
`E.restrict`. -/
noncomputable def restrictWeightLattice : (κ → ℤ) →ₗ[ℤ] D.weightLattice :=
  D.weightLatticeBasis.equivFun.symm.toLinearMap ∘ₗ E.restrict

theorem restrictWeightLattice_def : E.restrictWeightLattice =
    D.weightLatticeBasis.equivFun.symm.toLinearMap ∘ₗ E.restrict :=
  (rfl)

/-- After a change of coordinates `f` on the larger torus, restriction of characters is restriction
of the characters in the old coordinates. -/
@[simp]
theorem map_restrictWeightLattice {κ' : Type} (f : (κ → ℤ) ≃ₗ[ℤ] (κ' → ℤ)) :
    (E.map f).restrictWeightLattice = E.restrictWeightLattice ∘ₗ f.symm.toLinearMap := by
  rw [restrictWeightLattice_def, restrictWeightLattice_def, map_restrict, LinearMap.comp_assoc]

@[simp]
theorem weightLatticeBasis_repr_restrictWeightLattice (μ : κ → ℤ) :
    ⇑(D.weightLatticeBasis.repr (E.restrictWeightLattice μ)) = E.restrict μ := by
  rw [restrictWeightLattice, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem restrictWeightLattice_surjective : Function.Surjective E.restrictWeightLattice :=
  D.weightLatticeBasis.equivFun.symm.surjective.comp E.restrict_surjective

/-- The weights of the larger torus restrict to the weights of `D`. -/
@[simp]
theorem restrictWeightLattice_weight (j : Fin D.dim) :
    E.restrictWeightLattice (E.weight j) = ⟨D.weight j, D.weight_mem_weightLattice j⟩ :=
  D.weightLatticeBasis.repr.injective <| DFunLike.coe_injective <| by
    rw [weightLatticeBasis_repr_restrictWeightLattice, restrict_weight, D.coordinateWeight_def]

/-- The roots of the larger torus restrict to the roots of `D`. -/
@[simp]
theorem restrictWeightLattice_root (γ : Fin t.numRoots) :
    E.restrictWeightLattice (E.root γ) = D.rootDatum.root γ :=
  D.weightLatticeBasis.repr.injective <| DFunLike.coe_injective <| by
    rw [weightLatticeBasis_repr_restrictWeightLattice, restrict_root,
      weightLatticeBasis_repr_rootDatum_root]

/-- The simple roots of the larger torus restrict to the simple roots of `D`. -/
@[simp]
theorem restrictWeightLattice_simpleRoot (i : Fin t.rank) :
    E.restrictWeightLattice (E.simpleRoot i) = D.rootDatum.root (t.simpleIndex ht i) := by
  rw [← root_simpleIndex, restrictWeightLattice_root]

@[simp]
theorem ker_restrictWeightLattice :
    LinearMap.ker E.restrictWeightLattice = LinearMap.ker E.restrict := by
  rw [restrictWeightLattice, LinearEquiv.ker_comp]

end Restrict

section RootDatum

variable [Finite κ] (E : D.ToralExtension κ)

/-- **The root datum of a toral extension** `E`: its character lattice is that of the larger torus,
its roots are the characters by which this torus acts on the root vectors, and its coroots are those
of `D`. -/
noncomputable def rootDatum : RootDatum (Fin t.numRoots) (κ → ℤ) (Module.Dual ℤ (κ → ℤ)) :=
  D.rootDatum.liftRoot E.restrictWeightLattice E.root E.restrictWeightLattice_root
    (fun α β ↦ by rw [rootDatum_reflectionPerm, rootDatum_pairing, root_reflectionPerm])
    (D.rootDatum.injective_coroot'_comp_of_surjective _ E.restrictWeightLattice_surjective)

@[simp]
theorem rootDatum_toLinearMap : E.rootDatum.toLinearMap = Module.Dual.eval ℤ (κ → ℤ) := by
  rw [rootDatum, RootPairing.liftRoot_toLinearMap]

/-- The roots of the root datum of `E` are the characters by which the torus acts on the root
vectors. -/
@[simp]
theorem rootDatum_root (γ : Fin t.numRoots) : E.rootDatum.root γ = E.root γ := by
  rw [rootDatum, RootPairing.liftRoot_root]

/-- The coroots of the root datum of `E` are those of `t`, after restriction of characters. -/
@[simp]
theorem rootDatum_coroot_apply (γ : Fin t.numRoots) (μ : κ → ℤ) :
    E.rootDatum.coroot γ μ =
      (t.simplyConnectedRootDatum ht).coroot' γ (E.restrictWeightLattice μ) := by
  rw [rootDatum, RootPairing.liftRoot_coroot, LinearMap.comp_apply]
  simp

/-- The reflections of the root datum of `E` permute the roots as those of `t`. -/
@[simp]
theorem rootDatum_reflectionPerm :
    E.rootDatum.reflectionPerm = (t.simplyConnectedRootDatum ht).reflectionPerm := by
  rw [rootDatum, RootPairing.liftRoot_reflectionPerm, D.rootDatum_reflectionPerm]

/-- The roots and coroots of the root datum of `E` pair as those of `t`. -/
@[simp]
theorem rootDatum_pairing (α β : Fin t.numRoots) :
    E.rootDatum.pairing α β = (t.simplyConnectedRootDatum ht).pairing α β := by
  rw [rootDatum, RootPairing.liftRoot_pairing, D.rootDatum_pairing]

/-- Restriction of characters to the torus of `D`, as a morphism from the root datum of `E` to that
of `D`. -/
noncomputable def rootDatumHom : E.rootDatum.Hom D.rootDatum :=
  D.rootDatum.liftRootHom E.restrictWeightLattice E.root E.restrictWeightLattice_root _ _

@[simp]
theorem rootDatumHom_weightMap : E.rootDatumHom.weightMap = E.restrictWeightLattice :=
  RootPairing.liftRootHom_weightMap ..

@[simp]
theorem rootDatumHom_coweightMap : E.rootDatumHom.coweightMap =
    E.restrictWeightLattice.dualMap ∘ₗ D.rootDatum.toLinearMap.flip :=
  RootPairing.liftRootHom_coweightMap ..

@[simp]
theorem rootDatumHom_indexEquiv : E.rootDatumHom.indexEquiv = .refl _ :=
  RootPairing.liftRootHom_indexEquiv ..

/-- The root datum of a toral extension is reduced. -/
instance isReduced_rootDatum : E.rootDatum.IsReduced :=
  E.rootDatumHom.isReduced_source

/-- A character pairs to zero with all coroots exactly when it is trivial on the torus of `D`. -/
@[simp]
theorem corootKer_rootDatum : E.rootDatum.corootKer = LinearMap.ker E.restrict := by
  rw [rootDatum, RootPairing.corootKer_liftRoot, D.corootKer_rootDatum, Submodule.comap_bot,
    ker_restrictWeightLattice]

/-- The simple roots of `t`, as a base of the root datum of `E`. -/
noncomputable def rootDatumBase : E.rootDatum.Base :=
  (t.simplyConnectedBase ht).ofPairingEq E.rootDatum_pairing

/-- The base of the root datum of `E` has the same indices as the base of the simply connected root
datum. -/
@[simp]
theorem rootDatumBase_support : E.rootDatumBase.support = (t.simplyConnectedBase ht).support :=
  RootPairing.Base.support_ofPairingEq ..

/-- The roots positive for the base of the root datum of `E` are the positive roots of `t`. -/
@[simp]
theorem isPos_rootDatumBase_iff {γ : Fin t.numRoots} :
    E.rootDatumBase.IsPos γ ↔ (t.simplyConnectedBase ht).IsPos γ :=
  RootPairing.Base.isPos_ofPairingEq_iff ..

/-- The root datum of a toral extension of a Chevalley datum of type `t` has Cartan type `t`. -/
theorem hasCartanType_rootDatum : HasCartanType E.rootDatum E.rootDatumBase t :=
  (hasCartanType_simplyConnectedRootDatum t ht).ofPairingEq E.rootDatum_pairing

/-! ### Change of coordinates on the torus -/

variable {κ' : Type} [Finite κ'] (f : (κ → ℤ) ≃ₗ[ℤ] (κ' → ℤ))

/-- **A change of coordinates `f` on the larger torus does not change the root datum**: `f` is an
equivalence from the root datum of `E` to that of `E.map f`. For `κ' = Fin r`, composition with
`(E.map f).rootDatumEquivCoordinate` identifies the root datum of `E` with the root datum in
coordinates of `E.map f`. -/
noncomputable def rootDatumEquivMap : E.rootDatum.Equiv (E.map f).rootDatum :=
  .ofWeightEquiv _ _ f (.refl _) (fun γ ↦ by simp) fun γ μ ↦ by simp [RootPairing.coroot']

@[simp]
theorem rootDatumEquivMap_weightEquiv : (E.rootDatumEquivMap f).weightEquiv = f :=
  RootPairing.Equiv.weightEquiv_ofWeightEquiv ..

@[simp]
theorem rootDatumEquivMap_weightMap : (E.rootDatumEquivMap f).weightMap = f.toLinearMap :=
  RootPairing.Equiv.weightMap_ofWeightEquiv ..

/-- On coweights, a change of coordinates acts by restriction of linear forms along `f`. -/
@[simp]
theorem rootDatumEquivMap_coweightMap :
    (E.rootDatumEquivMap f).coweightMap = f.toLinearMap.dualMap := by
  rw [RootPairing.Hom.coweightMap_eq_dualMap E.rootDatum_toLinearMap
    (E.map f).rootDatum_toLinearMap, rootDatumEquivMap_weightMap]

@[simp]
theorem rootDatumEquivMap_indexEquiv : (E.rootDatumEquivMap f).indexEquiv = .refl _ :=
  RootPairing.Equiv.indexEquiv_ofWeightEquiv ..

/-- A change of coordinates is compatible with restriction of characters to the torus of `D`. -/
@[simp]
theorem rootDatumHom_comp_rootDatumEquivMap :
    (E.map f).rootDatumHom.comp (E.rootDatumEquivMap f).toHom = E.rootDatumHom :=
  RootPairing.Hom.weightMap_injective <| LinearMap.ext fun μ ↦ by simp

/-- A change of coordinates preserves the base of simple roots. -/
@[simp]
theorem map_rootDatumBase_rootDatumEquivMap :
    E.rootDatumBase.map (E.rootDatumEquivMap f) = (E.map f).rootDatumBase :=
  RootPairing.Base.ext <| by
    rw [RootPairing.Base.support_map_eq, rootDatumEquivMap_indexEquiv, Equiv.coe_refl,
      Finset.image_id, rootDatumBase_support, rootDatumBase_support]

end RootDatum

section Coordinates

/-! The character lattice of a standard split torus of rank `r` is `ULift (Fin r) →₀ ℤ`. -/

variable {r : ℕ} (E : D.ToralExtension (Fin r))

/-- **The root datum of a toral extension in coordinates.** It is `E.rootDatum`, transported to the
character lattice of the standard split torus. -/
noncomputable def coordinateRootDatum : RootDatum (Fin t.numRoots)
    (ULift.{0} (Fin r) →₀ ℤ) (Module.Dual ℤ (ULift.{0} (Fin r) →₀ ℤ)) :=
  E.rootDatum.mapDual (.refl _) ((Pi.basisFun ℤ (Fin r)).reindex Equiv.ulift.symm).repr

/-- The identification of `ℤ^r` with the character lattice of the standard split torus, as an
equivalence of root data. -/
noncomputable def rootDatumEquivCoordinate : E.rootDatum.Equiv E.coordinateRootDatum :=
  E.rootDatum.equivMapDual _ _

@[simp]
theorem rootDatumEquivCoordinate_weightEquiv : E.rootDatumEquivCoordinate.weightEquiv =
    ((Pi.basisFun ℤ (Fin r)).reindex Equiv.ulift.symm).repr :=
  RootPairing.equivMapDual_weightEquiv ..

@[simp]
theorem rootDatumEquivCoordinate_weightMap : E.rootDatumEquivCoordinate.weightMap =
    ((Pi.basisFun ℤ (Fin r)).reindex Equiv.ulift.symm).repr.toLinearMap :=
  RootPairing.equivMapDual_weightMap ..

@[simp]
theorem rootDatumEquivCoordinate_indexEquiv :
    E.rootDatumEquivCoordinate.indexEquiv = .refl _ :=
  RootPairing.equivMapDual_indexEquiv ..

/-- The coordinates of the roots are those of the characters by which the torus acts on the root
vectors. -/
@[simp]
theorem coordinateRootDatum_root_apply (γ : Fin t.numRoots) (i : ULift.{0} (Fin r)) :
    E.coordinateRootDatum.root γ i = E.root γ i.down := by
  rw [coordinateRootDatum, RootPairing.mapDual_root_apply, Module.Basis.repr_reindex_apply]
  simp

@[simp]
theorem coordinateRootDatum_toLinearMap :
    E.coordinateRootDatum.toLinearMap = Module.Dual.eval ℤ _ :=
  RootPairing.mapDual_toLinearMap ..

/-- On coweights, the coordinates act by restriction of linear forms along the coordinate map. -/
@[simp]
theorem rootDatumEquivCoordinate_coweightMap : E.rootDatumEquivCoordinate.coweightMap =
    ((Pi.basisFun ℤ (Fin r)).reindex Equiv.ulift.symm).repr.toLinearMap.dualMap := by
  rw [RootPairing.Hom.coweightMap_eq_dualMap E.rootDatum_toLinearMap
    E.coordinateRootDatum_toLinearMap, rootDatumEquivCoordinate_weightMap]

/-- The coordinates of a coroot are its values at the coordinate characters of the torus. -/
@[simp]
theorem coordinateRootDatum_coroot_single (γ : Fin t.numRoots) (i : ULift.{0} (Fin r)) :
    E.coordinateRootDatum.coroot γ (Finsupp.single i 1) =
      (t.simplyConnectedRootDatum ht).coroot' γ
        (E.restrictWeightLattice (Pi.single i.down 1)) := by
  rw [coordinateRootDatum, RootPairing.mapDual_coroot_apply]
  simp [RootPairing.coroot']

/-- The reflections of the root datum in coordinates permute the roots as those of `t`. -/
@[simp]
theorem coordinateRootDatum_reflectionPerm :
    E.coordinateRootDatum.reflectionPerm = (t.simplyConnectedRootDatum ht).reflectionPerm := by
  ext i j : 2
  simp [coordinateRootDatum]

/-- The roots and coroots in coordinates pair as those of `t`. -/
@[simp]
theorem coordinateRootDatum_pairing (α β : Fin t.numRoots) :
    E.coordinateRootDatum.pairing α β = (t.simplyConnectedRootDatum ht).pairing α β := by
  simp [coordinateRootDatum]

/-- The root datum in coordinates is reduced. -/
instance isReduced_coordinateRootDatum : E.coordinateRootDatum.IsReduced :=
  E.rootDatumEquivCoordinate.isReduced

/-- In coordinates, too, a character pairs to zero with all coroots exactly when it is trivial on
the torus of `D`. -/
@[simp]
theorem corootKer_coordinateRootDatum : E.coordinateRootDatum.corootKer =
    (LinearMap.ker E.restrict).map
      ((Pi.basisFun ℤ (Fin r)).reindex Equiv.ulift.symm).repr.toLinearMap := by
  rw [← E.rootDatumEquivCoordinate.map_corootKer, corootKer_rootDatum,
    rootDatumEquivCoordinate_weightMap]

/-- The simple roots of `t`, as a base of the root datum in coordinates. -/
noncomputable def coordinateRootDatumBase : E.coordinateRootDatum.Base :=
  E.rootDatumBase.map E.rootDatumEquivCoordinate

/-- The base of the root datum in coordinates has the same indices as the base of the simply
connected root datum. -/
@[simp]
theorem coordinateRootDatumBase_support :
    E.coordinateRootDatumBase.support = (t.simplyConnectedBase ht).support := by
  rw [coordinateRootDatumBase, RootPairing.Base.support_map_eq, rootDatumEquivCoordinate_indexEquiv,
    Equiv.coe_refl, Finset.image_id, rootDatumBase_support]

/-- The roots positive for the base of the root datum in coordinates are the positive roots of
`t`. -/
@[simp]
theorem isPos_coordinateRootDatumBase_iff {γ : Fin t.numRoots} :
    E.coordinateRootDatumBase.IsPos γ ↔ (t.simplyConnectedBase ht).IsPos γ := by
  simpa [coordinateRootDatumBase] using
    E.rootDatumBase.isPos_map_iff E.rootDatumEquivCoordinate γ

/-- The root datum in coordinates of a toral extension of a Chevalley datum of type `t` has Cartan
type `t`. -/
theorem hasCartanType_coordinateRootDatum :
    HasCartanType E.coordinateRootDatum E.coordinateRootDatumBase t :=
  E.hasCartanType_rootDatum.map E.rootDatumEquivCoordinate

end Coordinates

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
