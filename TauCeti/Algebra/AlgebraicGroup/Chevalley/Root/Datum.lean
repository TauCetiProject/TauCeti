/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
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

Nothing is asserted here about the group scheme of `D`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.rootDatum`: the root datum of `D`.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatumHom`: the inclusion of `Λ(D)`, as a morphism to the
  simply connected root datum.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatumEquiv`: this morphism as an equivalence, if `Λ(D)` is
  the whole weight lattice.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatumBase`: the simple roots of `t`, as a base of the root
  datum of `D`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.weightLatticeBasis_repr_rootDatum_root`: the coordinates of the
  roots are the coordinate roots, the characters by which the torus acts on the root subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.rootDatum_pairing`: the roots and coroots pair as those of `t`.
* `TauCeti.DynkinType.ChevalleyDatum.isReduced_rootDatum`: the root datum of `D` is reduced.
* `TauCeti.DynkinType.ChevalleyDatum.corootKer_rootDatum`: it is semisimple, in the sense that only
  the character `0` pairs to zero with all coroots.
* `TauCeti.DynkinType.ChevalleyDatum.hasCartanType_rootDatum`: it is of type `t`.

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

-- Not a simp lemma: `simp` proves it from `RootPairing.pairingIn_eq_pairing` and
-- `rootDatum_pairing`.
/-- The integral pairings of the roots and coroots of the root datum of `D` are those of `t`. -/
theorem rootDatum_pairingIn (α β : Fin t.numRoots) :
    D.rootDatum.pairingIn ℤ α β = (t.simplyConnectedRootDatum ht).pairingIn ℤ α β := by
  simp only [rootDatum, RootPairing.comapWeight_pairingIn]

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
  (t.simplyConnectedBase ht).mapOfPairingIn (.refl _) fun i j ↦ by
    simp only [Equiv.refl_apply, rootDatum_pairingIn]

/-- The base of the root datum of `D` has the same indices as the base of the simply connected root
datum. -/
@[simp]
theorem rootDatumBase_support : D.rootDatumBase.support = (t.simplyConnectedBase ht).support := by
  rw [rootDatumBase, RootPairing.Base.support_mapOfPairingIn, Equiv.refl_toEmbedding,
    Finset.map_refl]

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

end TauCeti.DynkinType.ChevalleyDatum
