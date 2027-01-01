/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.RootGroups
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ChevalleySystem.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Product
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ChevalleySystem
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ChevalleySystem.Product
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

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.piRootDatum_root_apply` and
  `TauCeti.DynkinType.ChevalleyDatum.piRootDatum_coroot_apply`: the roots and coroots of the product
  in coordinates. The pairing and the reflections of `piRootDatum` are likewise given by those of
  the factors.
* `TauCeti.DynkinType.ChevalleyDatum.piRootGroups_rootPoints` and
  `TauCeti.DynkinType.ChevalleyDatum.piSplitMaximalTorus_corootPoints`: the root groups and coroots
  of the product on points.
* `TauCeti.DynkinType.ChevalleyDatum.isChevalleySystem_piRootGroups`: the root groups of the product
  are a Chevalley system.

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

/-- The map of weights of the isomorphism from the orthogonal sum is the presentation of the product
of the lattices as a standard lattice. -/
@[simp]
theorem piRootDatumEquiv_weightMap :
    (piRootDatumEquiv D e).weightMap = (SplitTorus.piLatticeEquiv e).toLinearMap :=
  RootPairing.equivMapDual_weightMap ..

/-- The isomorphism from the orthogonal sum does not change the indices of the roots. -/
@[simp]
theorem piRootDatumEquiv_indexEquiv : (piRootDatumEquiv D e).indexEquiv = .refl _ :=
  RootPairing.equivMapDual_indexEquiv ..

/-- The root datum of the product pairs the standard lattice with its dual by evaluation. -/
@[simp]
theorem piRootDatum_toLinearMap : (piRootDatum D e).toLinearMap = Module.Dual.eval ℤ _ :=
  RootPairing.mapDual_toLinearMap ..

/-- On coweights, the component at `k` of the isomorphism from the orthogonal sum is the restriction
of a functional to the character lattice of the factor `k`. -/
@[simp]
theorem piRootDatumEquiv_coweightMap_apply (φ : Module.Dual ℤ (ULift.{0} (Fin n) →₀ ℤ)) (k : κ) :
    (piRootDatumEquiv D e).coweightMap φ k =
      φ.comp ((SplitTorus.piLatticeEquiv e).toLinearMap.comp
        (LinearMap.single ℤ (fun k ↦ ULift.{0} (Fin (t k).rank) →₀ ℤ) k)) := by
  refine LinearMap.ext fun x ↦ ?_
  have h := RootPairing.Equiv.toLinearMap_weightEquiv (piRootDatumEquiv D e) (Pi.single k x) φ
  rw [RootPairing.toLinearMap_pi_single_left, piRootDatumEquiv_weightEquiv, piRootDatum_toLinearMap,
    coordinateRootDatum_toLinearMap, Module.Dual.eval_apply, Module.Dual.eval_apply,
    RootPairing.Equiv.coweightEquiv_apply] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply,
    LinearEquiv.coe_toLinearMap, h]

/-- The coroot `⟨k, γ⟩` of the product is the coroot `γ` of the factor `k`, evaluated at the
component at `k`. -/
@[simp]
theorem piRootDatum_coroot_apply (k : κ) (γ : Fin (t k).numRoots) (χ : ULift.{0} (Fin n) →₀ ℤ) :
    (piRootDatum D e).coroot ⟨k, γ⟩ χ =
      (D k).coordinateRootDatum.coroot γ ((SplitTorus.piLatticeEquiv e).symm χ k) := by
  rw [piRootDatum, RootPairing.mapDual_coroot_apply]
  simp [RootPairing.coroot']

/-- Two roots of one factor pair as in that factor. -/
@[simp]
theorem piRootDatum_pairing_mk_mk (k : κ) (β γ : Fin (t k).numRoots) :
    (piRootDatum D e).pairing ⟨k, β⟩ ⟨k, γ⟩ = (D k).coordinateRootDatum.pairing β γ := by
  have h := (piRootDatumEquiv D e).toHom.pairing (i := ⟨k, β⟩) (j := ⟨k, γ⟩)
  rwa [piRootDatumEquiv_indexEquiv, Equiv.refl_apply, Equiv.refl_apply,
    RootPairing.pairing_pi_mk_mk] at h

/-- Roots of different factors are orthogonal. -/
@[simp]
theorem piRootDatum_pairing_of_ne {i j : Σ k, Fin (t k).numRoots} (h : i.1 ≠ j.1) :
    (piRootDatum D e).pairing i j = 0 := by
  have h' := (piRootDatumEquiv D e).toHom.pairing (i := i) (j := j)
  rwa [piRootDatumEquiv_indexEquiv, Equiv.refl_apply, Equiv.refl_apply,
    RootPairing.pairing_pi_of_ne _ h] at h'

/-- The reflection in a root of the factor `k` permutes the roots of that factor as in the
factor. -/
@[simp]
theorem piRootDatum_reflectionPerm_mk_mk (k : κ) (β γ : Fin (t k).numRoots) :
    (piRootDatum D e).reflectionPerm ⟨k, β⟩ ⟨k, γ⟩ =
      ⟨k, (D k).coordinateRootDatum.reflectionPerm β γ⟩ := by
  have h := (piRootDatumEquiv D e).toHom.indexEquiv_reflectionPerm ⟨k, β⟩ ⟨k, γ⟩
  rw [RootPairing.reflectionPerm_pi_mk_mk, piRootDatumEquiv_indexEquiv, Equiv.refl_apply,
    Equiv.refl_apply, Equiv.refl_apply] at h
  exact h.symm

/-- The reflection in a root fixes the roots of the other factors. -/
@[simp]
theorem piRootDatum_reflectionPerm_of_ne {i j : Σ k, Fin (t k).numRoots} (h : j.1 ≠ i.1) :
    (piRootDatum D e).reflectionPerm i j = j := by
  have h' := (piRootDatumEquiv D e).toHom.indexEquiv_reflectionPerm i j
  rw [RootPairing.reflectionPerm_pi_of_ne _ h, piRootDatumEquiv_indexEquiv, Equiv.refl_apply,
    Equiv.refl_apply] at h'
  exact h'.symm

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
@[simp]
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

/-- **The root groups of a finite product of Chevalley group schemes over `ℤ` are a Chevalley
system.** -/
theorem isChevalleySystem_piRootGroups : (piRootGroups D e).IsChevalleySystem :=
  (SplitMaximalTorus.RootGroups.isChevalleySystem_pi_iff _ _).mpr fun k ↦
    (D k).isChevalleySystem_rootGroups

section Points

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- On points, the root group of `⟨k, γ⟩` is the root group of `γ` in the factor `k`, embedded in
the product. -/
theorem piRootGroups_rootPoints (k : κ) (γ : Fin (t k).numRoots) (a : Multiplicative A) :
    (piRootGroups D e).rootPoints ⟨k, γ⟩ a =
      (CommHopfAlgCat.projectFactor.{0, 0} ℤ (fun k ↦ (D k).coordinateHopfAlgebra) k).hom.mapDomain
        ((D k).rootGroups.rootPoints γ a) := by
  have h := SplitMaximalTorus.RootGroups.pi_rootPoints (fun k ↦ (D k).rootGroups)
    (piRootDatumEquiv D e) k γ a
  rwa [piRootDatumEquiv_indexEquiv] at h

/-- On points, the coroot of `⟨k, γ⟩` is the coroot of `γ` in the factor `k`, embedded in the
product. -/
theorem piSplitMaximalTorus_corootPoints (k : κ) (γ : Fin (t k).numRoots) (c : Aˣ) :
    (piSplitMaximalTorus D e).corootPoints (piRootDatum D e) ⟨k, γ⟩ c =
      (CommHopfAlgCat.projectFactor.{0, 0} ℤ (fun k ↦ (D k).coordinateHopfAlgebra) k).hom.mapDomain
        ((D k).splitMaximalTorus.corootPoints (D k).coordinateRootDatum γ c) := by
  have h := SplitMaximalTorus.corootPoints_pi (fun k ↦ (D k).splitMaximalTorus)
    (piRootDatumEquiv D e) k γ c
  rwa [piRootDatumEquiv_indexEquiv] at h

end Points

end TauCeti.DynkinType.ChevalleyDatum
