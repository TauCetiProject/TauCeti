/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
public import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
public import TauCeti.LinearAlgebra.RootSystem.Sublattice
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# The root datum of a Chevalley datum

Let `D` be a Chevalley datum of type `t`. Its weights span a lattice `Λ(D)`, which contains the
roots of `t` and is contained in the weight lattice `Fin t.rank → ℤ`. The torus of `D` has character
lattice `Λ(D)`. This file defines the semisimple root datum of type `t` with character lattice
`Λ(D)`. Its roots are the roots of `t`, and its coroots are the coroots of `t`, restricted to
`Λ(D)`.

The inclusion of `Λ(D)` is a morphism from this root datum to the simply connected root datum of
`t`. It is an equivalence if `Λ(D)` is the whole weight lattice, as for
`TauCeti.DynkinType.scChevalleyDatum`.

The chosen basis of `Λ(D)` identifies `Λ(D)` with the character lattice of a standard split torus.
The root datum is also given in these coordinates.

Nothing is asserted here about the group scheme of `D`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.rootDatum`: the root datum of `D`.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatumHom`: the inclusion of `Λ(D)`, as a morphism to the
  simply connected root datum.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatumEquiv`: this morphism as an equivalence, if `Λ(D)` is
  the whole weight lattice.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatumBase`: the simple roots of `t`, as a base of the root
  datum of `D`.
* `TauCeti.DynkinType.ChevalleyDatum.coordinateRootDatum`: the root datum of `D` on the character
  lattice of the standard split torus.
* `TauCeti.DynkinType.ChevalleyDatum.coordinateRootDatumBase`: the simple roots of `t`, as a base of
  that root datum.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.weightLatticeBasis_repr_rootDatum_root`: the coordinates of the
  roots are the coordinate roots, the characters by which the torus acts on the root subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatum_pairing`: the roots and coroots pair as those of `t`.
* `TauCeti.DynkinType.ChevalleyDatum.isReduced_rootDatum`: the root datum of `D` is reduced.
* `TauCeti.DynkinType.ChevalleyDatum.corootKer_rootDatum`: it is semisimple, in the sense that only
  the character `0` pairs to zero with all coroots.
* `TauCeti.DynkinType.ChevalleyDatum.hasCartanType_rootDatum`: it is of type `t`.
* `TauCeti.DynkinType.ChevalleyDatum.corootKer_coordinateRootDatum` and
  `TauCeti.DynkinType.ChevalleyDatum.hasCartanType_coordinateRootDatum`: the root datum in
  coordinates is also semisimple and of type `t`.
* `TauCeti.DynkinType.ChevalleyDatum.coordinateRootDatum_root_apply` and
  `TauCeti.DynkinType.ChevalleyDatum.coordinateRootDatum_coroot_single`: the roots and coroots in
  coordinates.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXI, Lemme 6.5.1.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- `Λ(D)` is torsion-free, as a subgroup of `Fin t.rank → ℤ`. -/
private instance : HasUniqueDiv D.weightLattice :=
  .of_isTorsionFree ℤ D.weightLattice

private theorem subtype_root (γ : Fin t.numRoots) :
    D.weightLattice.subtype ⟨_, D.root_mem_weightLattice γ⟩ =
      (t.simplyConnectedRootDatum ht).root γ :=
  D.weightLattice.subtype_apply _

/-- **The root datum of a Chevalley datum** `D`: the semisimple root datum of type `t` with
character lattice `Λ(D)`. -/
noncomputable def rootDatum :
    RootDatum (Fin t.numRoots) D.weightLattice (Module.Dual ℤ D.weightLattice) :=
  (t.simplyConnectedRootDatum ht).comapWeight D.weightLattice.subtype
    D.weightLattice.injective_subtype _ D.subtype_root

@[simp]
theorem rootDatum_toLinearMap : D.rootDatum.toLinearMap = Module.Dual.eval ℤ D.weightLattice := by
  rw [rootDatum, RootPairing.comapWeight_toLinearMap]

/-- The roots of the root datum of `D` are the roots of `t`. -/
@[simp]
theorem coe_rootDatum_root (γ : Fin t.numRoots) :
    (D.rootDatum.root γ : Fin t.rank → ℤ) = (t.simplyConnectedRootDatum ht).root γ := by
  rw [rootDatum, RootPairing.comapWeight_root]

/-- In the chosen basis of `Λ(D)`, the roots of the root datum of `D` are the coordinate roots. -/
@[simp]
theorem weightLatticeBasis_repr_rootDatum_root (γ : Fin t.numRoots) :
    ⇑(D.weightLatticeBasis.repr (D.rootDatum.root γ)) = D.coordinateRoot γ := by
  rw [coordinateRoot_def, rootDatum, RootPairing.comapWeight_root]

/-- The coroots of the root datum of `D` are the restrictions of the coroots of `t` to `Λ(D)`. -/
@[simp]
theorem rootDatum_coroot_apply (γ : Fin t.numRoots) (μ : D.weightLattice) :
    D.rootDatum.coroot γ μ = (t.simplyConnectedRootDatum ht).coroot' γ μ := by
  rw [rootDatum, RootPairing.comapWeight_coroot, LinearMap.comp_apply, Submodule.subtype_apply]

/-- The `i`-th simple coroot of the root datum of `D` takes a weight in `Λ(D)` to its `i`-th
fundamental-weight coordinate.

Not a `simp` lemma: `RootPairing.coroot'` is an abbreviation for a `LinearMap.flip`, so `simp`
rewrites the left-hand side with `LinearMap.flip_apply` before this could fire. -/
theorem rootDatum_coroot'_simpleIndex_apply (i : Fin t.rank) (μ : D.weightLattice) :
    D.rootDatum.coroot' (t.simpleIndex ht i) μ = (μ : Fin t.rank → ℤ) i := by
  simp [t.coroot'_simpleIndex_apply ht]

/-- The reflections of the root datum of `D` permute the roots as those of `t`. -/
@[simp]
theorem rootDatum_reflectionPerm :
    D.rootDatum.reflectionPerm = (t.simplyConnectedRootDatum ht).reflectionPerm := by
  rw [rootDatum, RootPairing.comapWeight_reflectionPerm]

/-- The roots and coroots of the root datum of `D` pair as those of `t`. -/
@[simp]
theorem rootDatum_pairing (α β : Fin t.numRoots) :
    D.rootDatum.pairing α β = (t.simplyConnectedRootDatum ht).pairing α β := by
  rw [rootDatum, RootPairing.comapWeight_pairing]

/-- The inclusion of `Λ(D)` in the weight lattice of `t`, as a morphism from the root datum of `D`
to the simply connected root datum. -/
noncomputable def rootDatumHom : D.rootDatum.Hom (t.simplyConnectedRootDatum ht) :=
  (t.simplyConnectedRootDatum ht).comapWeightHom D.weightLattice.subtype
    D.weightLattice.injective_subtype _ D.subtype_root

@[simp]
theorem rootDatumHom_weightMap : D.rootDatumHom.weightMap = D.weightLattice.subtype :=
  RootPairing.comapWeightHom_weightMap ..

@[simp]
theorem rootDatumHom_coweightMap : D.rootDatumHom.coweightMap =
    D.weightLattice.subtype.dualMap ∘ₗ (t.simplyConnectedRootDatum ht).toLinearMap.flip :=
  RootPairing.comapWeightHom_coweightMap ..

@[simp]
theorem rootDatumHom_indexEquiv : D.rootDatumHom.indexEquiv = .refl _ :=
  RootPairing.comapWeightHom_indexEquiv ..

/-- The root datum of a Chevalley datum is reduced. -/
instance isReduced_rootDatum : D.rootDatum.IsReduced :=
  have := t.isReduced_simplyConnectedRootDatum ht
  D.rootDatumHom.isReduced_source

/-- The root datum of a Chevalley datum is semisimple: only the character `0` pairs to zero with
all coroots. -/
@[simp]
theorem corootKer_rootDatum : D.rootDatum.corootKer = ⊥ := by
  rw [rootDatum, RootPairing.corootKer_comapWeight, corootKer_simplyConnectedRootDatum,
    Submodule.comap_bot, Submodule.ker_subtype]

/-- The simple roots of `t`, as a base of the root datum of `D`. -/
noncomputable def rootDatumBase : D.rootDatum.Base :=
  (t.simplyConnectedBase ht).mapOfPairingIn (.refl _)
    (RootPairing.pairingIn_eq_of_pairing_eq (e := Equiv.refl _) D.rootDatum_pairing)

/-- The base of the root datum of `D` has the same indices as the base of the simply connected root
datum. -/
@[simp]
theorem rootDatumBase_support : D.rootDatumBase.support = (t.simplyConnectedBase ht).support := by
  rw [rootDatumBase, RootPairing.Base.support_mapOfPairingIn, Equiv.refl_toEmbedding,
    Finset.map_refl]

/-- The roots positive for the base of the root datum of `D` are the positive roots of `t`. -/
@[simp]
theorem isPos_rootDatumBase_iff {γ : Fin t.numRoots} :
    D.rootDatumBase.IsPos γ ↔ (t.simplyConnectedBase ht).IsPos γ := by
  rw [rootDatumBase]
  exact RootPairing.Base.isPos_mapOfPairingIn_iff _ (.refl _) _ γ

/-- The root datum of a Chevalley datum of type `t` has Cartan type `t`. -/
theorem hasCartanType_rootDatum : HasCartanType D.rootDatum D.rootDatumBase t := by
  rw [rootDatumBase]
  exact (hasCartanType_simplyConnectedRootDatum t ht).mapOfPairingIn _ _

/-- If the weights of `D` span the whole weight lattice of `t`, then the root datum of `D` is
equivalent to the simply connected root datum. -/
noncomputable def rootDatumEquiv (hD : D.weightLattice = ⊤) :
    D.rootDatum.Equiv (t.simplyConnectedRootDatum ht) :=
  (t.simplyConnectedRootDatum ht).comapWeightEquiv D.weightLattice.subtype
    D.weightLattice.injective_subtype _ D.subtype_root <|
    LinearMap.range_eq_top.mp (D.weightLattice.range_subtype.trans hD)

@[simp]
theorem rootDatumEquiv_toHom (hD : D.weightLattice = ⊤) :
    (D.rootDatumEquiv hD).toHom = D.rootDatumHom :=
  RootPairing.comapWeightEquiv_toHom ..

section Coordinates

/-! The character lattice of a standard split torus of rank `r` is `ULift (Fin r) →₀ ℤ`. The chosen
basis of `Λ(D)` identifies `Λ(D)` with this lattice. -/

/-- **The root datum of a Chevalley datum in coordinates.** It is `D.rootDatum`, transported along
the chosen basis of `Λ(D)` to the character lattice of the standard split torus. -/
noncomputable def coordinateRootDatum : RootDatum (Fin t.numRoots)
    (ULift.{0} (Fin t.rank) →₀ ℤ) (Module.Dual ℤ (ULift.{0} (Fin t.rank) →₀ ℤ)) :=
  D.rootDatum.mapDual (.refl _) (D.weightLatticeBasis.reindex Equiv.ulift.symm).repr

/-- The chosen basis of `Λ(D)`, as an equivalence of root data. -/
noncomputable def rootDatumEquivCoordinate : D.rootDatum.Equiv D.coordinateRootDatum :=
  D.rootDatum.equivMapDual _ _

@[simp]
theorem rootDatumEquivCoordinate_weightEquiv : D.rootDatumEquivCoordinate.weightEquiv =
    (D.weightLatticeBasis.reindex Equiv.ulift.symm).repr :=
  RootPairing.equivMapDual_weightEquiv ..

@[simp]
theorem rootDatumEquivCoordinate_weightMap : D.rootDatumEquivCoordinate.weightMap =
    (D.weightLatticeBasis.reindex Equiv.ulift.symm).repr.toLinearMap :=
  RootPairing.equivMapDual_weightMap ..

@[simp]
theorem rootDatumEquivCoordinate_indexEquiv :
    D.rootDatumEquivCoordinate.indexEquiv = .refl _ :=
  RootPairing.equivMapDual_indexEquiv ..

/-- If the weights of `D` span the whole weight lattice of `t`, then the root datum of `D` in
coordinates is equivalent to the simply connected root datum. -/
noncomputable def coordinateRootDatumEquiv (hD : D.weightLattice = ⊤) :
    D.coordinateRootDatum.Equiv (t.simplyConnectedRootDatum ht) :=
  .comp (D.rootDatumEquiv hD) D.rootDatumEquivCoordinate.symm

/-- The equivalence with the simply connected root datum sends the coordinates of a weight in the
chosen basis of `Λ(D)` to this weight. -/
@[simp]
theorem coordinateRootDatumEquiv_weightMap_apply (hD : D.weightLattice = ⊤)
    (x : ULift.{0} (Fin t.rank) →₀ ℤ) :
    (D.coordinateRootDatumEquiv hD).weightMap x =
      ((D.weightLatticeBasis.reindex Equiv.ulift.symm).repr.symm x : Fin t.rank → ℤ) := by
  rw [← RootPairing.Equiv.weightEquiv_apply]
  simp [coordinateRootDatumEquiv]

@[simp]
theorem coordinateRootDatumEquiv_indexEquiv (hD : D.weightLattice = ⊤) :
    (D.coordinateRootDatumEquiv hD).indexEquiv = .refl _ := by
  ext i
  simp [coordinateRootDatumEquiv]

/-- The roots in coordinates are the coordinate roots. -/
@[simp]
theorem coordinateRootDatum_root_apply (γ : Fin t.numRoots) (i : ULift.{0} (Fin t.rank)) :
    D.coordinateRootDatum.root γ i = D.coordinateRoot γ i.down := by
  rw [coordinateRootDatum, RootPairing.mapDual_root_apply, Module.Basis.repr_reindex_apply]
  simp

@[simp]
theorem coordinateRootDatum_toLinearMap :
    D.coordinateRootDatum.toLinearMap = Module.Dual.eval ℤ _ :=
  RootPairing.mapDual_toLinearMap ..

/-- On coweights, the chosen basis of `Λ(D)` acts by restriction along its coordinate map. -/
@[simp]
theorem rootDatumEquivCoordinate_coweightMap : D.rootDatumEquivCoordinate.coweightMap =
    (D.weightLatticeBasis.reindex Equiv.ulift.symm).repr.toLinearMap.dualMap := by
  ext φ x
  simpa using (LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply _ _ φ
    D.rootDatumEquivCoordinate.toHom) x).symm

/-- On coweights, the equivalence with the simply connected root datum sends `y` to the functional
which pairs `y` with the weight of given coordinates. -/
@[simp]
theorem coordinateRootDatumEquiv_coweightMap_apply (hD : D.weightLattice = ⊤)
    (y : Fin t.rank → ℤ) (x : ULift.{0} (Fin t.rank) →₀ ℤ) :
    (D.coordinateRootDatumEquiv hD).coweightMap y x =
      (t.simplyConnectedRootDatum ht).toLinearMap
        ((D.weightLatticeBasis.reindex Equiv.ulift.symm).repr.symm x : Fin t.rank → ℤ) y := by
  simpa using ((D.coordinateRootDatumEquiv hD).toLinearMap_weightEquiv x y).symm

/-- The coordinates of a coroot are its values at the chosen basis of `Λ(D)`. -/
@[simp]
theorem coordinateRootDatum_coroot_single (γ : Fin t.numRoots) (i : ULift.{0} (Fin t.rank)) :
    D.coordinateRootDatum.coroot γ (Finsupp.single i 1) =
      (t.simplyConnectedRootDatum ht).coroot' γ (D.weightLatticeBasis i.down) := by
  rw [coordinateRootDatum, RootPairing.mapDual_coroot_apply]
  simp [RootPairing.coroot']

/-- The reflections of the root datum in coordinates permute the roots as those of `t`. -/
@[simp]
theorem coordinateRootDatum_reflectionPerm :
    D.coordinateRootDatum.reflectionPerm = (t.simplyConnectedRootDatum ht).reflectionPerm := by
  ext i j : 2
  simpa using (D.rootDatumEquivCoordinate.toHom.indexEquiv_reflectionPerm i j).symm

/-- The roots and coroots in coordinates pair as those of `t`. -/
@[simp]
theorem coordinateRootDatum_pairing (α β : Fin t.numRoots) :
    D.coordinateRootDatum.pairing α β = (t.simplyConnectedRootDatum ht).pairing α β := by
  simpa using D.rootDatumEquivCoordinate.toHom.pairing (i := α) (j := β)

/-- The root datum in coordinates is reduced. -/
instance isReduced_coordinateRootDatum : D.coordinateRootDatum.IsReduced :=
  D.rootDatumEquivCoordinate.symm.toHom.isReduced_source

/-- The root datum in coordinates is semisimple: only the character `0` pairs to zero with all
coroots. -/
@[simp]
theorem corootKer_coordinateRootDatum : D.coordinateRootDatum.corootKer = ⊥ := by
  rw [← D.rootDatumEquivCoordinate.map_corootKer, corootKer_rootDatum, Submodule.map_bot]

/-- The simple roots of `t`, as a base of the root datum in coordinates. -/
noncomputable def coordinateRootDatumBase : D.coordinateRootDatum.Base :=
  (t.simplyConnectedBase ht).mapOfPairingIn (.refl _)
    (RootPairing.pairingIn_eq_of_pairing_eq (e := Equiv.refl _) D.coordinateRootDatum_pairing)

/-- The base of the root datum in coordinates has the same indices as the base of the simply
connected root datum. -/
@[simp]
theorem coordinateRootDatumBase_support :
    D.coordinateRootDatumBase.support = (t.simplyConnectedBase ht).support := by
  rw [coordinateRootDatumBase, RootPairing.Base.support_mapOfPairingIn, Equiv.refl_toEmbedding,
    Finset.map_refl]

/-- The roots positive for the base of the root datum in coordinates are the positive roots of
`t`. -/
@[simp]
theorem isPos_coordinateRootDatumBase_iff {γ : Fin t.numRoots} :
    D.coordinateRootDatumBase.IsPos γ ↔ (t.simplyConnectedBase ht).IsPos γ := by
  rw [coordinateRootDatumBase]
  exact RootPairing.Base.isPos_mapOfPairingIn_iff _ (.refl _) _ γ

/-- The root datum in coordinates of a Chevalley datum of type `t` has Cartan type `t`. -/
theorem hasCartanType_coordinateRootDatum :
    HasCartanType D.coordinateRootDatum D.coordinateRootDatumBase t := by
  rw [coordinateRootDatumBase]
  exact (hasCartanType_simplyConnectedRootDatum t ht).mapOfPairingIn _ _

end Coordinates

end TauCeti.DynkinType.ChevalleyDatum
