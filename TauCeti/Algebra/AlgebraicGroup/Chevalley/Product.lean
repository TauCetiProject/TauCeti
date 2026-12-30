/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Product
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Products of Chevalley group schemes over `ℤ`

A Chevalley datum has an irreducible Dynkin type. This file treats finite products, and so reducible
types: for a finite family of Chevalley data `D k`, the product over `ℤ` of the group schemes of the
`D k` has a split maximal torus and a system of root groups, for the orthogonal sum of the root data
of the `D k`.

The coordinates of the product torus are indexed by `Fin n`, through a bijection `e` with the
disjoint union of the coordinates of the factors. For `κ = Fin m` one can take `finSigmaFinEquiv`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.piRootDatum`: the root datum of the product in coordinates,
  with the isomorphism `piRootDatumEquiv` from the orthogonal sum and the base `piRootDatumBase` of
  the simple roots of the factors.
* `TauCeti.DynkinType.ChevalleyDatum.piSplitMaximalTorus`: the split maximal torus of the product.
* `TauCeti.DynkinType.ChevalleyDatum.piRootGroups`: the root groups of the product.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXV, Théorème 1.1 (split
  reductive groups with prescribed root datum).
-/

public section

open CategoryTheory

namespace TauCeti.DynkinType.ChevalleyDatum

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {t : κ → DynkinType} {ht : ∀ k, (t k).Valid}
  (D : ∀ k, ChevalleyDatum (t k) (ht k)) {n : ℕ} (e : (Σ k, Fin (t k).rank) ≃ Fin n)

/-- **The root datum of a product of Chevalley group schemes in coordinates**: the orthogonal sum of
the root data of the `D k`, transported to the standard lattice of rank `n` along the bijection `e`
of the coordinates. -/
noncomputable def piRootDatum : RootDatum (Σ k, Fin (t k).numRoots) (ULift.{0} (Fin n) →₀ ℤ)
    (Module.Dual ℤ (ULift.{0} (Fin n) →₀ ℤ)) :=
  (RootPairing.pi fun k ↦ (D k).coordinateRootDatum).mapDual (.refl _) (SplitTorus.piLatticeEquiv e)

/-- The root datum of the product is the orthogonal sum of those of the factors. -/
noncomputable def piRootDatumEquiv :
    (RootPairing.pi fun k ↦ (D k).coordinateRootDatum).Equiv (piRootDatum D e) :=
  RootPairing.equivMapDual _ _ _

/-- On characters, the isomorphism from the orthogonal sum is the presentation of the product of the
lattices as a standard lattice. -/
@[simp]
theorem piRootDatumEquiv_weightEquiv :
    (piRootDatumEquiv D e).weightEquiv = SplitTorus.piLatticeEquiv e :=
  RootPairing.equivMapDual_weightEquiv ..

/-- The isomorphism from the orthogonal sum does not change the indices of the roots. -/
@[simp]
theorem piRootDatumEquiv_indexEquiv : (piRootDatumEquiv D e).indexEquiv = .refl _ :=
  RootPairing.equivMapDual_indexEquiv ..

/-- The root datum of the product pairs the standard lattice with its dual by evaluation. -/
@[simp]
theorem piRootDatum_toLinearMap : (piRootDatum D e).toLinearMap = Module.Dual.eval ℤ _ :=
  RootPairing.mapDual_toLinearMap ..

/-- The root datum of the product is reduced. -/
instance isReduced_piRootDatum : (piRootDatum D e).IsReduced :=
  (piRootDatumEquiv D e).isReduced

/-- The simple roots of the factors, as a base of the root datum of the product. -/
noncomputable def piRootDatumBase : (piRootDatum D e).Base :=
  (RootPairing.Base.pi fun k ↦ (D k).coordinateRootDatumBase).map (piRootDatumEquiv D e)

/-- A root of the product is simple exactly when it is simple in its factor. -/
@[simp]
theorem mem_support_piRootDatumBase_iff {k : κ} {γ : Fin (t k).numRoots} :
    ⟨k, γ⟩ ∈ (piRootDatumBase D e).support ↔
      γ ∈ ((t k).simplyConnectedBase (ht k)).support := by
  rw [piRootDatumBase, RootPairing.Base.support_map_eq, piRootDatumEquiv_indexEquiv]
  simp

/-- The coordinates of the root `⟨k, γ⟩` of the product are those of the root `γ` in the factor `k`
and `0` in the other factors. -/
theorem piRootDatum_root_apply (k : κ) (γ : Fin (t k).numRoots) (l : κ) (i : Fin (t l).rank) :
    (piRootDatum D e).root ⟨k, γ⟩ ⟨e ⟨l, i⟩⟩ =
      (Pi.single k ((D k).coordinateRootDatum.root γ) : ∀ k, ULift.{0} (Fin (t k).rank) →₀ ℤ)
        l ⟨i⟩ := by
  rw [piRootDatum, RootPairing.mapDual_root_apply, SplitTorus.piLatticeEquiv_apply]
  simp

/-- **The split maximal torus of a product of Chevalley group schemes over `ℤ`.** -/
noncomputable def piSplitMaximalTorus : SplitMaximalTorus ℤ
    (CommHopfAlgCat.iteratedTensorProduct.{0, 0} ℤ fun k ↦ (D k).coordinateHopfAlgebra) n :=
  .pi (fun k ↦ (D k).splitMaximalTorus) (piRootDatumEquiv D e).weightEquiv.toAddEquiv

/-- The torus of the product is the product of the tori of the factors, with the coordinates given
by `e`. -/
theorem piSplitMaximalTorus_eq : piSplitMaximalTorus D e =
    .pi (fun k ↦ (D k).splitMaximalTorus) (SplitTorus.piLatticeEquiv e).toAddEquiv := by
  rw [piSplitMaximalTorus, piRootDatumEquiv_weightEquiv]

/-- **The system of root groups of a product of Chevalley group schemes over `ℤ`.** -/
noncomputable def piRootGroups : (piSplitMaximalTorus D e).RootGroups (piRootDatum D e) :=
  .pi (fun k ↦ (D k).rootGroups) (piRootDatumEquiv D e)

/-- The root group of `⟨k, γ⟩` is the root subgroup of `γ` in the factor `k`. -/
@[simp]
theorem piRootGroups_rootHom (k : κ) (γ : Fin (t k).numRoots) :
    (piRootGroups D e).rootHom ⟨k, γ⟩ =
      CommHopfAlgCat.projectFactor.{0, 0} ℤ (fun k ↦ (D k).coordinateHopfAlgebra) k ≫
        (D k).rootSubgroupCoordinateMap γ := by
  have h := SplitMaximalTorus.RootGroups.pi_rootHom (fun k ↦ (D k).rootGroups)
    (piRootDatumEquiv D e) k γ
  rwa [piRootDatumEquiv_indexEquiv, rootGroups_rootHom] at h

end TauCeti.DynkinType.ChevalleyDatum
