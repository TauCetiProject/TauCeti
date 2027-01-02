/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.CorootKer
public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Basic
public import TauCeti.LinearAlgebra.RootSystem.ProdTorus
public import TauCeti.LinearAlgebra.RootSystem.Sublattice
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Pi.Automorphism
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The simply connected cover of a based root datum, and its product with a torus

Let `P` be a finite reduced root datum with a base, on lattices `X` and `Y`. Every irreducible
component of `P` has a Dynkin type (`RootPairing.Base.componentDynkinType`). The *simply connected
cover* of `P` is the orthogonal sum of the pinned simply connected root data of these types, and it
comes with a morphism from `P`. Its coweights embed in `Y` with image the coroot lattice, and a
weight `x` of `P` has as coordinates its values on the simple coroots. If the coroots span `Y`, then
the morphism is an equivalence.

In general let `Z ⊆ Y` be the lattice of the coweights killed by every root. The product of the
simply connected cover with the torus of cocharacter lattice `Z` is isogenous to `P`, by the maps

* `X → (∏ C, ℤ ^ rank C) × Hom(Z, ℤ)`, sending `x` to its values on the simple coroots and its
  restriction to `Z`, and
* `(∏ C, ℤ ^ rank C) × Z → Y`, sending `(y, z)` to the sum of `z` and the combination of the simple
  coroots with coefficients `y`.

Both are injective with image of finite index, and they match the roots and coroots without
rescaling. So by `RootPairing.Hom.equivComapWeight` every finite reduced root datum is the one
induced on a sublattice of finite index that contains the roots, by a product of pinned simply
connected root data and a torus. For the root datum of a split reductive group `G` this is the
description of `G` as the quotient of the product of a simply connected semisimple group and a torus
by a finite central subgroup.

`TauCeti.CartanDatum.simplyConnectedProdTorus` is the analogous construction for a Cartan datum,
which records only the simple roots and coroots. Here the target is a root datum, with all its
roots, and its semisimple part is written in terms of the pinned data of the Dynkin types.

## Main definitions

* `RootPairing.Base.simplyConnectedCover`: the simply connected cover.
* `RootPairing.Base.simplyConnectedCoverHom`: the morphism from the root datum to its cover.
* `RootPairing.Base.equivSimplyConnectedCover`: this morphism as an equivalence, if the coroots span
  the coweights.
* `RootPairing.Base.simplyConnectedCoverUniqueHom`: for a root datum with one irreducible component,
  the morphism to the pinned simply connected root datum of its Dynkin type.
* `RootPairing.Base.simplyConnectedProdTorus`: the simply connected cover times a torus.
* `RootPairing.Base.piProdTorusEquivSimplyConnectedProdTorus`: the presentations of the simply
  connected cover times a torus by other models of its factors.
* `RootPairing.Base.simplyConnectedProdTorusHom`: the morphism from the root datum to it.
* `RootPairing.Base.equivSimplyConnectedProdTorus`: this morphism as an equivalence, if the
  coroots and the coweights killed by every root generate the coweights.
* `RootPairing.Base.simplyConnectedProdTorusIsogeny`: this morphism as an isogeny.
* `RootPairing.Base.simplyConnectedProdTorusEquivComapWeight`: the root datum as the one that the
  simply connected cover times a torus induces on a sublattice of its weights.

## Main results

* `RootPairing.Base.sigmaComponentIndexEquiv_mem_support_iff`: the simple roots of the root datum
  are matched with the Bourbaki-numbered simple roots of the cover.
* `RootPairing.Base.range_simplyConnectedCoverHom_coweightMap`: the image of the coweights of the
  cover is the coroot lattice.
* `RootPairing.Base.simplyConnectedProdTorusHom_weightMap_injective` and
  `RootPairing.Base.simplyConnectedProdTorusHom_coweightMap_injective`: the morphism to the cover
  times a torus is injective on weights and on coweights.
* `RootPairing.Base.finiteIndex_range_simplyConnectedProdTorusHom_weightMap`: its image on weights
  has finite index.
* `RootPairing.Base.exists_simplyConnectedProdTorus_equiv`: the simply connected cover times a torus
  is equivalent to a root datum on the standard lattice of the same rank as the weights of the root
  datum.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §6.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §19.d and Appendix C.
-/

public section

open Function Module Set TauCeti

universe w

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  [Finite ι] [P.IsReduced] [Module.Finite ℤ Y] (b : P.Base)
  [Fintype P.Component] [DecidableEq P.Component]

/-! ### The simply connected cover -/

/-- **The simply connected cover of a based root datum**: the orthogonal sum, over the irreducible
components, of the pinned simply connected root data of their Dynkin types. -/
noncomputable def simplyConnectedCover :
    RootDatum (Σ C : P.Component, Fin (b.componentDynkinType C).numRoots)
      (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ)
      (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) :=
  RootPairing.pi fun C ↦
    (b.componentDynkinType C).simplyConnectedRootDatum (b.valid_componentDynkinType C)

theorem simplyConnectedCover_def : b.simplyConnectedCover = RootPairing.pi fun C ↦
    (b.componentDynkinType C).simplyConnectedRootDatum (b.valid_componentDynkinType C) :=
  (rfl)

@[simp]
theorem simplyConnectedCover_toLinearMap_apply
    (x y : ∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) :
    b.simplyConnectedCover.toLinearMap x y =
      ∑ C, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).toLinearMap (x C) (y C) :=
  toLinearMap_pi_apply _ x y

@[simp]
theorem simplyConnectedCover_root
    (i : Σ C : P.Component, Fin (b.componentDynkinType C).numRoots) :
    b.simplyConnectedCover.root i =
      Pi.single i.1 (((b.componentDynkinType i.1).simplyConnectedRootDatum
        (b.valid_componentDynkinType i.1)).root i.2) :=
  root_pi _ i

@[simp]
theorem simplyConnectedCover_coroot
    (i : Σ C : P.Component, Fin (b.componentDynkinType C).numRoots) :
    b.simplyConnectedCover.coroot i =
      Pi.single i.1 (((b.componentDynkinType i.1).simplyConnectedRootDatum
        (b.valid_componentDynkinType i.1)).coroot i.2) :=
  coroot_pi _ i

/-- Two roots of the simply connected cover from one component pair as in the pinned simply
connected root datum of that component. -/
@[simp]
theorem simplyConnectedCover_pairing_mk_mk (C : P.Component)
    (i j : Fin (b.componentDynkinType C).numRoots) :
    b.simplyConnectedCover.pairing ⟨C, i⟩ ⟨C, j⟩ =
      ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).pairing i j :=
  pairing_pi_mk_mk (fun C ↦ (b.componentDynkinType C).simplyConnectedRootDatum
    (b.valid_componentDynkinType C)) C i j

/-- Roots of the simply connected cover from different components are orthogonal. -/
@[simp]
theorem simplyConnectedCover_pairing_of_ne
    {i j : Σ C : P.Component, Fin (b.componentDynkinType C).numRoots} (h : i.1 ≠ j.1) :
    b.simplyConnectedCover.pairing i j = 0 :=
  pairing_pi_of_ne _ h

/-- The coroots of the simply connected cover span its coweights. -/
@[simp]
theorem corootSpan_simplyConnectedCover : b.simplyConnectedCover.corootSpan ℤ = ⊤ :=
  corootSpan_pi_eq_top _ fun _ ↦ DynkinType.span_coroot_simplyConnectedRootDatum _ _

/-- Only the weight `0` of the simply connected cover is killed by every coroot. -/
@[simp]
theorem corootKer_simplyConnectedCover : b.simplyConnectedCover.corootKer = ⊥ :=
  corootKer_eq_bot_of_corootSpan_eq_top _ b.corootSpan_simplyConnectedCover

/-- The simply connected cover is reduced. -/
instance isReduced_simplyConnectedCover : b.simplyConnectedCover.IsReduced :=
  have (C : P.Component) := (b.componentDynkinType C).isReduced_simplyConnectedRootDatum
    (b.valid_componentDynkinType C)
  inferInstanceAs (RootPairing.pi fun C ↦
    (b.componentDynkinType C).simplyConnectedRootDatum _).IsReduced

/-- The base of the simply connected cover formed by the Bourbaki-numbered simple roots of the
components. -/
noncomputable def simplyConnectedCoverBase : b.simplyConnectedCover.Base :=
  Base.pi fun C ↦ (b.componentDynkinType C).simplyConnectedBase (b.valid_componentDynkinType C)

/-- The simple roots of the simply connected cover are the Bourbaki-numbered simple roots of the
components. -/
@[simp]
theorem mk_mem_support_simplyConnectedCoverBase_iff {C : P.Component}
    {k : Fin (b.componentDynkinType C).numRoots} :
    ⟨C, k⟩ ∈ b.simplyConnectedCoverBase.support ↔ k ∈ ((b.componentDynkinType C).simplyConnectedBase
      (b.valid_componentDynkinType C)).support :=
  mem_support_pi_iff _

/-- The bijection between the roots of a based root datum and those of its simply connected cover
matches the simple roots. -/
@[simp]
theorem sigmaComponentIndexEquiv_mem_support_iff (i : ι) :
    b.sigmaComponentIndexEquiv i ∈ b.simplyConnectedCoverBase.support ↔ i ∈ b.support :=
  b.sigmaComponentIndexEquiv_apply i ▸ b.mk_mem_support_simplyConnectedCoverBase_iff.trans
    (b.componentIndexEquiv_mem_support_iff _ _)

/-- The coordinates of a root in the simply connected cover are its pairings with the simple
coroots. -/
private theorem root_simplyConnectedCover_apply (i : ι) (C : P.Component)
    (k : Fin (b.componentDynkinType C).rank) :
    b.simplyConnectedCover.root (b.sigmaComponentIndexEquiv i) C k =
      P.pairing i ((b.componentSupportEquiv C).symm k) := by
  rw [sigmaComponentIndexEquiv_apply, simplyConnectedCover_root]
  by_cases h : P.componentOf i = C
  · subst h
    rw [Pi.single_eq_same]
    refine (DynkinType.coroot'_simpleIndex_apply _ (b.valid_componentDynkinType _)
      k _).symm.trans ?_
    rw [root_coroot'_eq_pairing, ← val_componentIndexEquiv_symm_simpleIndex,
      ← b.pairing_componentIndexEquiv _ ⟨i, _⟩, Equiv.apply_symm_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.zero_apply]
    refine (P.isOrthogonal_of_componentOf_ne ?_).1.symm
    rwa [((b.componentSupportEquiv C).symm k).property]

/-- The coordinates of a coroot in the simply connected cover are its coefficients in the simple
coroots. -/
private theorem sum_coroot_simplyConnectedCover_smul (i : ι) :
    ∑ C, ∑ k, b.simplyConnectedCover.coroot (b.sigmaComponentIndexEquiv i) C k •
      P.coroot ((b.componentSupportEquiv C).symm k) = P.coroot i := by
  rw [Fintype.sum_eq_single (P.componentOf i) fun C hC ↦ by
    simp [sigmaComponentIndexEquiv_apply, Pi.single_eq_of_ne hC]]
  simpa [sigmaComponentIndexEquiv_apply] using
    (b.coroot_eq_sum_componentIndexEquiv (P.componentOf i)
      ⟨i, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩).symm

/-- **The morphism from a based root datum to its simply connected cover.** The coordinates of a
weight are its values on the simple coroots, and a coweight of the cover is sent to the combination
of the simple coroots with its coordinates as coefficients. -/
noncomputable def simplyConnectedCoverHom : P.Hom b.simplyConnectedCover where
  weightMap := .pi fun C ↦ .pi fun k ↦ P.coroot' ((b.componentSupportEquiv C).symm k)
  coweightMap := .lsum ℤ _ ℤ fun C ↦
    Fintype.linearCombination ℤ fun k ↦ P.coroot ((b.componentSupportEquiv C).symm k)
  indexEquiv := b.sigmaComponentIndexEquiv
  weight_coweight_transpose := by
    refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
    simp [Fintype.linearCombination_apply,
      DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply, dotProduct, mul_comm]
  root_weightMap := by
    ext i C k
    simp [root_simplyConnectedCover_apply]
  coroot_coweightMap := by
    ext j
    obtain ⟨i, rfl⟩ := b.sigmaComponentIndexEquiv.surjective j
    simpa [Fintype.linearCombination_apply] using b.sum_coroot_simplyConnectedCover_smul i

@[simp]
theorem simplyConnectedCoverHom_weightMap_apply (x : X) (C : P.Component)
    (k : Fin (b.componentDynkinType C).rank) :
    b.simplyConnectedCoverHom.weightMap x C k = P.coroot' ((b.componentSupportEquiv C).symm k) x :=
  (rfl)

@[simp]
theorem simplyConnectedCoverHom_coweightMap_apply
    (y : ∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) :
    b.simplyConnectedCoverHom.coweightMap y =
      ∑ C, ∑ k, y C k • P.coroot ((b.componentSupportEquiv C).symm k) := by
  simp [simplyConnectedCoverHom, Fintype.linearCombination_apply]

@[simp]
theorem simplyConnectedCoverHom_indexEquiv :
    b.simplyConnectedCoverHom.indexEquiv = b.sigmaComponentIndexEquiv :=
  (rfl)

/-- The roots of a based root datum pair as the corresponding roots of its simply connected
cover. -/
@[simp]
theorem simplyConnectedCover_pairing_sigmaComponentIndexEquiv (i j : ι) :
    b.simplyConnectedCover.pairing (b.sigmaComponentIndexEquiv i) (b.sigmaComponentIndexEquiv j) =
      P.pairing i j :=
  b.simplyConnectedCoverHom.pairing

/-- The coweights of the simply connected cover embed in those of the root datum, since the simple
coroots are linearly independent. -/
theorem simplyConnectedCoverHom_coweightMap_injective :
    Injective b.simplyConnectedCoverHom.coweightMap := by
  let e : (Σ C : P.Component, Fin (b.componentDynkinType C).rank) ≃ b.support :=
    (Equiv.sigmaCongrRight fun C ↦ (b.componentSupportEquiv C).symm).trans
      (Equiv.sigmaFiberEquiv fun i : b.support ↦ P.componentOf i)
  have h : LinearIndependent ℤ fun j ↦ P.coroot (e j) :=
    b.linearIndepOn_coroot.linearIndependent.comp e e.injective
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  ext C k
  refine Fintype.linearIndependent_iff.mp h (fun j ↦ y j.1 j.2) ?_ ⟨C, k⟩
  rw [Fintype.sum_sigma]
  exact (b.simplyConnectedCoverHom_coweightMap_apply y).symm.trans hy

/-- The image of the coweights of the simply connected cover is the coroot lattice. -/
@[simp]
theorem range_simplyConnectedCoverHom_coweightMap :
    LinearMap.range b.simplyConnectedCoverHom.coweightMap = P.corootSpan ℤ := by
  rw [← b.simplyConnectedCoverHom.map_corootSpan, corootSpan_simplyConnectedCover,
    Submodule.map_top, LinearMap.restrictScalars_self]

/-- A weight is killed by the map to the weights of the simply connected cover exactly when it is
killed by every coroot. -/
@[simp]
theorem ker_simplyConnectedCoverHom_weightMap :
    LinearMap.ker b.simplyConnectedCoverHom.weightMap = P.corootKer := by
  rw [← b.simplyConnectedCoverHom.comap_corootKer, corootKer_simplyConnectedCover,
    Submodule.comap_bot]

/-- **A based root datum whose coroots span the coweights is the orthogonal sum of the pinned simply
connected root data of its components.** -/
noncomputable def equivSimplyConnectedCover (h : P.corootSpan ℤ = ⊤) :
    P.Equiv b.simplyConnectedCover :=
  have hbij : Bijective b.simplyConnectedCoverHom.coweightMap :=
    ⟨b.simplyConnectedCoverHom_coweightMap_injective, LinearMap.range_eq_top.mp <|
      b.range_simplyConnectedCoverHom_coweightMap.trans h⟩
  { b.simplyConnectedCoverHom with
    bijective_weightMap := b.simplyConnectedCoverHom.bijective_weightMap_iff_coweightMap.mpr hbij
    bijective_coweightMap := hbij }

@[simp]
theorem equivSimplyConnectedCover_toHom (h : P.corootSpan ℤ = ⊤) :
    (b.equivSimplyConnectedCover h).toHom = b.simplyConnectedCoverHom :=
  (rfl)

/-! ### Root data with one irreducible component -/

section Unique

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  [Finite ι] [P.IsReduced] [Module.Finite ℤ Y] (b : P.Base) [Unique P.Component]

/-- The simply connected cover of a based root datum with one irreducible component is the pinned
simply connected root datum of the Dynkin type of that component. -/
noncomputable def simplyConnectedCoverUniqueEquiv :
    b.simplyConnectedCover.Equiv ((b.componentDynkinType default).simplyConnectedRootDatum
      (b.valid_componentDynkinType default)) :=
  piUniqueEquiv _

@[simp]
theorem simplyConnectedCoverUniqueEquiv_weightMap :
    b.simplyConnectedCoverUniqueEquiv.weightMap = LinearMap.proj default :=
  piUniqueEquiv_weightMap _

@[simp]
theorem simplyConnectedCoverUniqueEquiv_coweightMap :
    b.simplyConnectedCoverUniqueEquiv.coweightMap =
      LinearMap.single ℤ (fun C : P.Component ↦ Fin (b.componentDynkinType C).rank → ℤ) default :=
  piUniqueEquiv_coweightMap _

@[simp]
theorem simplyConnectedCoverUniqueEquiv_indexEquiv :
    b.simplyConnectedCoverUniqueEquiv.indexEquiv = .uniqueSigma _ :=
  piUniqueEquiv_indexEquiv _

/-- **The morphism from a based root datum with one irreducible component to the pinned simply
connected root datum of its Dynkin type.** The coordinates of a weight are its values on the simple
coroots. -/
noncomputable def simplyConnectedCoverUniqueHom :
    P.Hom ((b.componentDynkinType default).simplyConnectedRootDatum
      (b.valid_componentDynkinType default)) :=
  b.simplyConnectedCoverUniqueEquiv.toHom.comp b.simplyConnectedCoverHom

/-- The morphism is the one to the simply connected cover, followed by the identification of the
cover with the pinned datum of the only component. -/
theorem simplyConnectedCoverUniqueHom_def : b.simplyConnectedCoverUniqueHom =
    b.simplyConnectedCoverUniqueEquiv.toHom.comp b.simplyConnectedCoverHom :=
  (rfl)

@[simp]
theorem simplyConnectedCoverUniqueHom_weightMap_apply (x : X)
    (k : Fin (b.componentDynkinType (default : P.Component)).rank) :
    b.simplyConnectedCoverUniqueHom.weightMap x k =
      P.coroot' ((b.componentSupportEquiv default).symm k) x := by
  rw [simplyConnectedCoverUniqueHom, Hom.comp_weightMap_apply,
    simplyConnectedCoverUniqueEquiv_weightMap, LinearMap.proj_apply,
    simplyConnectedCoverHom_weightMap_apply]

@[simp]
theorem simplyConnectedCoverUniqueHom_coweightMap_apply
    (y : Fin (b.componentDynkinType (default : P.Component)).rank → ℤ) :
    b.simplyConnectedCoverUniqueHom.coweightMap y =
      ∑ k, y k • P.coroot ((b.componentSupportEquiv default).symm k) := by
  rw [simplyConnectedCoverUniqueHom, Hom.comp_coweightMap_apply,
    simplyConnectedCoverUniqueEquiv_coweightMap, simplyConnectedCoverHom_coweightMap_apply,
    Fintype.sum_unique, LinearMap.single_apply, Pi.single_eq_same]

/-- The bijection on roots is the numbering of the roots of the only component. -/
@[simp]
theorem simplyConnectedCoverUniqueHom_indexEquiv :
    b.simplyConnectedCoverUniqueHom.indexEquiv =
      b.sigmaComponentIndexEquiv.trans (Equiv.uniqueSigma _) := by
  ext i
  rw [simplyConnectedCoverUniqueHom, Hom.comp_indexEquiv_apply,
    simplyConnectedCoverUniqueEquiv_indexEquiv, simplyConnectedCoverHom_indexEquiv,
    Equiv.trans_apply]

/-- The bijection on roots matches the simple roots with their numbers in the pinned datum. -/
@[simp↓]
theorem simplyConnectedCoverUniqueHom_indexEquiv_componentSupportEquiv_symm
    (k : Fin (b.componentDynkinType (default : P.Component)).rank) :
    b.simplyConnectedCoverUniqueHom.indexEquiv ((b.componentSupportEquiv default).symm k) =
      (b.componentDynkinType default).simpleIndex (b.valid_componentDynkinType default) k := by
  rw [simplyConnectedCoverUniqueHom_indexEquiv, ← val_componentIndexEquiv_symm_simpleIndex,
    Equiv.trans_apply, sigmaComponentIndexEquiv_coe, Equiv.uniqueSigma_apply]
  simp

end Unique

/-! ### The simply connected cover times a torus -/

/-- **The simply connected cover of a based root datum times a torus.** The cocharacters of the
torus are the coweights killed by every root, and its characters are the linear forms on them. -/
noncomputable def simplyConnectedProdTorus :
    RootDatum (Σ C : P.Component, Fin (b.componentDynkinType C).numRoots)
      ((∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × Dual ℤ P.flip.corootKer)
      ((∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × P.flip.corootKer) :=
  b.simplyConnectedCover.prodTorus (.id : Dual ℤ P.flip.corootKer →ₗ[ℤ] _)

theorem simplyConnectedProdTorus_def : b.simplyConnectedProdTorus =
    b.simplyConnectedCover.prodTorus (.id : Dual ℤ P.flip.corootKer →ₗ[ℤ] _) :=
  (rfl)

@[simp]
theorem simplyConnectedProdTorus_toLinearMap_apply
    (x : (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × Dual ℤ P.flip.corootKer)
    (y : (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × P.flip.corootKer) :
    b.simplyConnectedProdTorus.toLinearMap x y =
      b.simplyConnectedCover.toLinearMap x.1 y.1 + x.2 y.2 :=
  prodTorus_toLinearMap_apply _ _ x y

@[simp]
theorem simplyConnectedProdTorus_root (i) :
    b.simplyConnectedProdTorus.root i = (b.simplyConnectedCover.root i, 0) :=
  prodTorus_root _ _ i

@[simp]
theorem simplyConnectedProdTorus_coroot (i) :
    b.simplyConnectedProdTorus.coroot i = (b.simplyConnectedCover.coroot i, 0) :=
  prodTorus_coroot _ _ i

@[simp]
theorem simplyConnectedProdTorus_pairing (i j) :
    b.simplyConnectedProdTorus.pairing i j = b.simplyConnectedCover.pairing i j :=
  prodTorus_pairing _ _ i j

/-- The weights of the simply connected cover times a torus which are killed by every coroot are the
characters of the torus. -/
@[simp↓]
theorem mem_corootKer_simplyConnectedProdTorus
    {x : (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × Dual ℤ P.flip.corootKer} :
    x ∈ b.simplyConnectedProdTorus.corootKer ↔ x.1 = 0 := by
  rw [simplyConnectedProdTorus_def, mem_corootKer_prodTorus, corootKer_simplyConnectedCover,
    Submodule.mem_bot]

/-- The simply connected cover times a torus is reduced. -/
instance isReduced_simplyConnectedProdTorus : b.simplyConnectedProdTorus.IsReduced :=
  isReduced_prodTorus _ _

section OfPi

variable {κ : P.Component → Type*} {V W : P.Component → Type*}
  [∀ C, AddCommGroup (V C)] [∀ C, AddCommGroup (W C)] {S : ∀ C, RootPairing (κ C) ℤ (V C) (W C)}
  (e : ∀ C, (S C).Equiv ((b.componentDynkinType C).simplyConnectedRootDatum
    (b.valid_componentDynkinType C)))
  {U U' : Type*} [AddCommGroup U] [AddCommGroup U'] (q : U →ₗ[ℤ] U' →ₗ[ℤ] ℤ) [q.IsPerfPair]
  (f : U ≃ₗ[ℤ] Dual ℤ P.flip.corootKer)

/-- Root data `S C` which are equivalent to the pinned simply connected root data of the
components `C`, and an isomorphism `f` of a lattice with the characters of the torus, give an
equivalence with the simply connected cover times a torus. -/
noncomputable def piProdTorusEquivSimplyConnectedProdTorus :
    ((RootPairing.pi S).prodTorus q).Equiv b.simplyConnectedProdTorus :=
  (Equiv.pi e).prodTorus q (.id : Dual ℤ P.flip.corootKer →ₗ[ℤ] _) f

@[simp]
theorem piProdTorusEquivSimplyConnectedProdTorus_weightMap_apply (x : (∀ C, V C) × U) :
    (b.piProdTorusEquivSimplyConnectedProdTorus e q f).weightMap x =
      (fun C ↦ (e C).weightMap (x.1 C), f x.2) :=
  (Equiv.prodTorus_weightMap_apply ..).trans
    (Prod.ext (funext fun C ↦ Equiv.weightMap_pi_apply e x.1 C) rfl)

/-- On coweights, the equivalence acts by `e C` on the component `C` and by the transpose of `f` on
the torus. -/
@[simp]
theorem piProdTorusEquivSimplyConnectedProdTorus_coweightMap_apply
    (y : (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × P.flip.corootKer) :
    (b.piProdTorusEquivSimplyConnectedProdTorus e q f).coweightMap y =
      (fun C ↦ (e C).coweightMap (y.1 C),
        q.flip.toPerfPair.symm (Dual.eval ℤ P.flip.corootKer y.2 ∘ₗ f.toLinearMap)) :=
  (Equiv.prodTorus_coweightMap_apply ..).trans
    (Prod.ext (funext fun C ↦ Equiv.coweightMap_pi_apply e y.1 C) rfl)

@[simp]
theorem piProdTorusEquivSimplyConnectedProdTorus_indexEquiv :
    (b.piProdTorusEquivSimplyConnectedProdTorus e q f).indexEquiv =
      _root_.Equiv.sigmaCongrRight fun C ↦ (e C).indexEquiv :=
  (Equiv.prodTorus_indexEquiv ..).trans (Equiv.indexEquiv_pi e)

end OfPi

/-- The base of the simply connected cover times a torus, with the simple roots of the cover. -/
noncomputable def simplyConnectedProdTorusBase : b.simplyConnectedProdTorus.Base :=
  b.simplyConnectedCoverBase.prodTorus _

@[simp]
theorem simplyConnectedProdTorusBase_support :
    b.simplyConnectedProdTorusBase.support = b.simplyConnectedCoverBase.support :=
  Base.prodTorus_support _ _

/-- **The morphism from a based root datum to its simply connected cover times a torus.** On weights
it is `x ↦ (f x, x|_Z)`, and on coweights it is `(y, z) ↦ f y + z`, where `f` is
`RootPairing.Base.simplyConnectedCoverHom` and `Z` is the lattice of the coweights killed by every
root. -/
noncomputable def simplyConnectedProdTorusHom : P.Hom b.simplyConnectedProdTorus :=
  b.simplyConnectedCoverHom.prodTorus (.id : Dual ℤ P.flip.corootKer →ₗ[ℤ] _)
    (P.flip.corootKer.dualRestrict ∘ₗ P.toLinearMap)
    P.flip.corootKer.subtype (fun _ _ ↦ by simp) fun i ↦ by
      ext z
      simpa using mem_corootKer.mp z.property i

@[simp]
theorem simplyConnectedProdTorusHom_weightMap : b.simplyConnectedProdTorusHom.weightMap =
    b.simplyConnectedCoverHom.weightMap.prod (P.flip.corootKer.dualRestrict ∘ₗ P.toLinearMap) :=
  Hom.prodTorus_weightMap ..

@[simp]
theorem simplyConnectedProdTorusHom_coweightMap : b.simplyConnectedProdTorusHom.coweightMap =
    b.simplyConnectedCoverHom.coweightMap.coprod P.flip.corootKer.subtype :=
  Hom.prodTorus_coweightMap ..

@[simp]
theorem simplyConnectedProdTorusHom_indexEquiv :
    b.simplyConnectedProdTorusHom.indexEquiv = b.sigmaComponentIndexEquiv :=
  Hom.prodTorus_indexEquiv ..

/-- The weights of a based root datum embed in those of its simply connected cover times a
torus. -/
theorem simplyConnectedProdTorusHom_weightMap_injective :
    Injective b.simplyConnectedProdTorusHom.weightMap := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  rw [simplyConnectedProdTorusHom_weightMap, LinearMap.prod_apply, Prod.mk_eq_zero] at hx
  exact P.eq_zero_of_mem_corootKer_of_forall_mem_corootKer_flip
    (b.ker_simplyConnectedCoverHom_weightMap.le hx.1)
    fun y hy ↦ by simpa using LinearMap.congr_fun hx.2 ⟨y, hy⟩

/-- The coweights of the simply connected cover times a torus embed in those of the based root
datum. -/
theorem simplyConnectedProdTorusHom_coweightMap_injective :
    Injective b.simplyConnectedProdTorusHom.coweightMap := by
  have : IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv Y := .of_isTorsionFree ℤ Y
  rw [simplyConnectedProdTorusHom_coweightMap, ← LinearMap.ker_eq_bot,
    LinearMap.ker_coprod_of_disjoint_range, Submodule.ker_subtype,
    LinearMap.ker_eq_bot.mpr b.simplyConnectedCoverHom_coweightMap_injective, Submodule.prod_bot]
  rw [range_simplyConnectedCoverHom_coweightMap, Submodule.range_subtype, ← rootSpan_flip]
  exact P.flip.disjoint_rootSpan_corootKer

/-- **A based root datum whose coweights are generated by the coroots and by the coweights killed by
every root** is the product of its simply connected cover with a torus. The sum of the two lattices
is always direct, and it has finite index in the coweights. -/
noncomputable def equivSimplyConnectedProdTorus (h : P.corootSpan ℤ ⊔ P.flip.corootKer = ⊤) :
    P.Equiv b.simplyConnectedProdTorus :=
  have hbij : Bijective b.simplyConnectedProdTorusHom.coweightMap :=
    ⟨b.simplyConnectedProdTorusHom_coweightMap_injective, LinearMap.range_eq_top.mp <| by
      rw [simplyConnectedProdTorusHom_coweightMap, LinearMap.range_coprod, Submodule.range_subtype,
        range_simplyConnectedCoverHom_coweightMap, h]⟩
  { b.simplyConnectedProdTorusHom with
    bijective_weightMap :=
      b.simplyConnectedProdTorusHom.bijective_weightMap_iff_coweightMap.mpr hbij
    bijective_coweightMap := hbij }

@[simp]
theorem equivSimplyConnectedProdTorus_toHom (h : P.corootSpan ℤ ⊔ P.flip.corootKer = ⊤) :
    (b.equivSimplyConnectedProdTorus h).toHom = b.simplyConnectedProdTorusHom :=
  (rfl)

/-- **A based root datum is isogenous to its simply connected cover times a torus**, by an isogeny
whose exponents are all `1`. -/
noncomputable def simplyConnectedProdTorusIsogeny :
    RootPairingIsogeny P b.simplyConnectedProdTorus :=
  .ofHom b.simplyConnectedProdTorusHom b.simplyConnectedProdTorusHom_weightMap_injective
    b.simplyConnectedProdTorusHom_coweightMap_injective

@[simp]
theorem simplyConnectedProdTorusIsogeny_weightMap :
    b.simplyConnectedProdTorusIsogeny.weightMap = b.simplyConnectedProdTorusHom.weightMap := by
  simp [simplyConnectedProdTorusIsogeny]

@[simp]
theorem simplyConnectedProdTorusIsogeny_coweightMap :
    b.simplyConnectedProdTorusIsogeny.coweightMap = b.simplyConnectedProdTorusHom.coweightMap := by
  simp [simplyConnectedProdTorusIsogeny]

@[simp]
theorem simplyConnectedProdTorusIsogeny_indexEquiv :
    b.simplyConnectedProdTorusIsogeny.indexEquiv = b.sigmaComponentIndexEquiv := by
  simp [simplyConnectedProdTorusIsogeny]

@[simp]
theorem simplyConnectedProdTorusIsogeny_exponent (i : ι) :
    b.simplyConnectedProdTorusIsogeny.exponent i = 1 := by
  simp [simplyConnectedProdTorusIsogeny]

/-- The weights of a based root datum form a sublattice of finite index in those of its simply
connected cover times a torus. -/
theorem finiteIndex_range_simplyConnectedProdTorusHom_weightMap :
    (LinearMap.range b.simplyConnectedProdTorusHom.weightMap).toAddSubgroup.FiniteIndex :=
  b.simplyConnectedProdTorusIsogeny_weightMap ▸
    b.simplyConnectedProdTorusIsogeny.weightMap_finiteIndex

/-- **The simply connected cover times a torus in coordinates**: it is equivalent to a root datum on
the standard lattice of the same rank as the weight lattice `X` of `P`. The lattice is indexed by
`ULift (Fin _)`, as the character lattice of a split torus over a ring in any universe is. -/
theorem exists_simplyConnectedProdTorus_equiv :
    ∃ Q : RootDatum ι (ULift.{w} (Fin (finrank ℤ X)) →₀ ℤ)
      (Dual ℤ (ULift.{w} (Fin (finrank ℤ X)) →₀ ℤ)),
      Nonempty (b.simplyConnectedProdTorus.Equiv Q) := by
  have : IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  let L := (∀ C : P.Component, Fin (b.componentDynkinType C).rank → ℤ) × Dual ℤ P.flip.corootKer
  have hrank : finrank ℤ L = finrank ℤ X := by
    have := b.finiteIndex_range_simplyConnectedProdTorusHom_weightMap
    rw [← LinearMap.finrank_range_of_inj b.simplyConnectedProdTorusHom_weightMap_injective]
    exact (AddSubgroup.finrank_eq_of_finiteIndex
      (LinearMap.range b.simplyConnectedProdTorusHom.weightMap).toAddSubgroup).symm
  exact ⟨_, ⟨b.simplyConnectedProdTorus.equivMapDual b.sigmaComponentIndexEquiv.symm
    ((finBasisOfFinrankEq ℤ L hrank).reindex _root_.Equiv.ulift.symm).repr⟩⟩

section ComapWeight

variable [IsReflexive ℤ X] [HasUniqueDiv X]

/-- **A based root datum is the root datum that its simply connected cover times a torus induces on
a sublattice of its weights.** The sublattice has finite index, by
`RootPairing.Base.finiteIndex_range_simplyConnectedProdTorusHom_weightMap`.

The two instances on `X` are needed to state this and hold for every `P`, by
`Module.IsReflexive.of_isPerfPair P.toLinearMap` and `HasUniqueDiv.of_isTorsionFree ℤ X`. -/
noncomputable def simplyConnectedProdTorusEquivComapWeight :
    P.Equiv (b.simplyConnectedProdTorus.comapWeight b.simplyConnectedProdTorusHom.weightMap
      b.simplyConnectedProdTorusHom_weightMap_injective
      (P.root ∘ b.simplyConnectedProdTorusHom.indexEquiv.symm)
      (by simp [Hom.root_weightMap_apply, -simplyConnectedProdTorusHom_weightMap])) :=
  b.simplyConnectedProdTorusHom.equivComapWeight b.simplyConnectedProdTorusHom_weightMap_injective

@[simp]
theorem simplyConnectedProdTorusEquivComapWeight_weightMap :
    b.simplyConnectedProdTorusEquivComapWeight.weightMap = .id :=
  Hom.equivComapWeight_weightMap ..

@[simp]
theorem simplyConnectedProdTorusEquivComapWeight_coweightMap :
    b.simplyConnectedProdTorusEquivComapWeight.coweightMap =
      P.flip.toPerfPair.symm.toLinearMap :=
  Hom.equivComapWeight_coweightMap ..

@[simp]
theorem simplyConnectedProdTorusEquivComapWeight_indexEquiv :
    b.simplyConnectedProdTorusEquivComapWeight.indexEquiv = b.sigmaComponentIndexEquiv :=
  (Hom.equivComapWeight_indexEquiv ..).trans b.simplyConnectedProdTorusHom_indexEquiv

end ComapWeight

end RootPairing.Base
