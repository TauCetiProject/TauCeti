/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Base.Basic
import TauCeti.LinearAlgebra.RootSystem.Component.Base
import TauCeti.LinearAlgebra.RootSystem.Component.BaseChange.Rationalization
import TauCeti.LinearAlgebra.RootSystem.Component.RootString
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.CartanType

/-!
# Dynkin types of the irreducible components of an integral root datum

Each irreducible component of a based finite reduced integral root datum has a unique valid Dynkin
type `t`, and its root indices are identified with those of the pinned simply connected root datum
of type `t`, matching simple roots and all integer root-coroot pairings. The identification is one
of root indices only: the roots and coroots of the component may span sublattices that are not
direct summands of the ambient lattices, and the ambient datum may have central directions.

The type is found on the rational root and coroot spans, where each component is an irreducible
root system to which the Cartan-Killing classification applies.

## Main definitions

* `RootPairing.Base.componentDynkinType`: the Dynkin type of an irreducible component.
* `RootPairing.Base.componentIndexEquiv`: a bijection from the roots of the component to the roots
  of the pinned simply connected root datum of that type.
* `RootPairing.Base.sigmaComponentIndexEquiv`: these bijections for all components together, as a
  bijection from the roots of the root datum.
* `RootPairing.Base.componentSupportEquiv`: a bijection from the simple roots of the component to
  the nodes of the Dynkin diagram of that type.

## Main results

* `RootPairing.Base.pairing_componentIndexEquiv`: the bijection preserves the integer pairings.
* `RootPairing.Base.componentIndexEquiv_mem_support_iff`: it matches the simple roots.
* `RootPairing.Base.cartanMatrix_componentSupportEquiv`: the bijection on simple roots matches the
  Cartan matrices.
* `RootPairing.Base.coroot_eq_sum_componentIndexEquiv`: it matches the coordinates of the coroots in
  the simple coroots.
* `RootPairing.Base.coroot'_eq_sum_componentIndexEquiv`: the value of a weight on a coroot of the
  component, from its values on the simple coroots of the component.
* `RootPairing.Base.componentDynkinType_eq_of_equiv`: the integer pairings of the component
  determine its type.
* `RootPairing.Base.componentDynkinType_eq_componentDynkinType`: the type does not depend on the
  base.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1 and §4.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

section Rational

variable [Finite ι] [Module.Free ℤ Y] [Module.Finite ℤ Y]

/-- The base of the rational root system of a component that is cut out by an integral base. -/
private noncomputable def rationalComponentBase (b : P.Base) (C : P.Component) :
    (((P.baseChange ℚ).restrictScalars' ℚ).componentPairing (P.rationalComponentEquiv C)).Base :=
  ((b.baseChange ℚ).restrictScalars' ℚ).componentBase (P.rationalComponentEquiv C)

private theorem mem_support_rationalComponentBase (b : P.Base) (C : P.Component) (i : C.supp) :
    P.rationalComponentSupportEquiv C i ∈ (b.rationalComponentBase C).support ↔
      (i : ι) ∈ b.support := by
  simp [rationalComponentBase]

end Rational

variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

/-- The roots of an irreducible component are those of a pinned simply connected root datum. -/
private theorem exists_dynkinType_equiv (b : P.Base) (C : P.Component) :
    ∃ (t : DynkinType) (ht : t.Valid) (e : C.supp ≃ Fin t.numRoots),
      (∀ i j, (t.simplyConnectedRootDatum ht).pairing (e i) (e j) = P.pairing i j) ∧
        ∀ i, e i ∈ (t.simplyConnectedBase ht).support ↔ (i : ι) ∈ b.support := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.Free ℤ Y := inferInstance
  have : (P.baseChange ℚ).IsReduced := P.isReduced_baseChange_of_charZero ℚ
  let b' := b.rationalComponentBase C
  let t := classifiedDynkinType b'
  have ht : t.Valid := valid_classifiedDynkinType b'
  obtain ⟨s, hs⟩ := (hasCartanType_classifiedDynkinType b').exists_supportEquiv_cartanMatrix_eq
    (t.hasCartanType_rationalRootSystem ht)
  let f := b'.indexEquivOfCartanMatrixEq (t.rationalBase ht) s hs
  refine ⟨t, ht, (P.rationalComponentSupportEquiv C).trans f, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [← pairingIn_eq_pairing, ← pairingIn_eq_pairing (P := P),
      ← t.pairingIn_rationalRootSystem ht,
      ← P.componentPairing_pairingIn_rationalComponentSupportEquiv C]
    exact b'.pairingIn_indexEquivOfCartanMatrixEq _ s hs _ _
  · rw [← t.support_rationalBase ht]
    exact (b'.indexEquivOfCartanMatrixEq_mem_support_iff _ s hs _).trans
      (b.mem_support_rationalComponentBase C i)

/-- The **Dynkin type of an irreducible component** of a based finite reduced integral root
datum. It is characterized by `RootPairing.Base.componentDynkinType_eq_of_equiv`. -/
noncomputable def componentDynkinType (b : P.Base) (C : P.Component) : DynkinType :=
  (b.exists_dynkinType_equiv C).choose

/-- The Dynkin type of an irreducible component is valid. -/
theorem valid_componentDynkinType (b : P.Base) (C : P.Component) :
    (b.componentDynkinType C).Valid :=
  (b.exists_dynkinType_equiv C).choose_spec.choose

/-- A bijection from the roots of an irreducible component to the roots of the pinned simply
connected root datum of its Dynkin type. It preserves integer pairings
(`RootPairing.Base.pairing_componentIndexEquiv`) and matches the simple roots
(`RootPairing.Base.componentIndexEquiv_mem_support_iff`). -/
noncomputable def componentIndexEquiv (b : P.Base) (C : P.Component) :
    C.supp ≃ Fin (b.componentDynkinType C).numRoots :=
  (b.exists_dynkinType_equiv C).choose_spec.choose_spec.choose

/-- `RootPairing.Base.componentIndexEquiv` preserves the integer root-coroot pairings. -/
@[simp]
theorem pairing_componentIndexEquiv (b : P.Base) (C : P.Component) (i j : C.supp) :
    ((b.componentDynkinType C).simplyConnectedRootDatum (b.valid_componentDynkinType C)).pairing
      (b.componentIndexEquiv C i) (b.componentIndexEquiv C j) = P.pairing i j :=
  (b.exists_dynkinType_equiv C).choose_spec.choose_spec.choose_spec.1 i j

/-- `RootPairing.Base.componentIndexEquiv` matches the simple roots of the component with those of
the pinned base. -/
theorem componentIndexEquiv_mem_support_iff (b : P.Base) (C : P.Component) (i : C.supp) :
    b.componentIndexEquiv C i ∈ ((b.componentDynkinType C).simplyConnectedBase
      (b.valid_componentDynkinType C)).support ↔ (i : ι) ∈ b.support :=
  (b.exists_dynkinType_equiv C).choose_spec.choose_spec.choose_spec.2 i

/-- The simp-normal form of `RootPairing.Base.componentIndexEquiv_mem_support_iff`: the simple roots
of the component are those whose index in the pinned root datum is less than the rank. -/
@[simp]
theorem componentIndexEquiv_lt_rank_iff (b : P.Base) (C : P.Component) (i : C.supp) :
    (b.componentIndexEquiv C i : ℕ) < (b.componentDynkinType C).rank ↔ (i : ι) ∈ b.support := by
  rw [← b.componentIndexEquiv_mem_support_iff C i, DynkinType.mem_support_simplyConnectedBase]

/-- The roots of a based root datum are the roots of the pinned simply connected root data of its
irreducible components, by `RootPairing.Base.componentIndexEquiv`. -/
noncomputable def sigmaComponentIndexEquiv (b : P.Base) :
    ι ≃ Σ C : P.Component, Fin (b.componentDynkinType C).numRoots :=
  P.nonorthogonalGraph.verticesEquivSigmaConnectedComponent.trans <|
    Equiv.sigmaCongrRight fun C ↦ b.componentIndexEquiv C

/-- The bijection sends a root of a component `C` to its index in the root datum of `C`. -/
@[simp]
theorem sigmaComponentIndexEquiv_coe (b : P.Base) (C : P.Component) (i : C.supp) :
    b.sigmaComponentIndexEquiv i = ⟨C, b.componentIndexEquiv C i⟩ := by
  obtain ⟨i, rfl⟩ := i
  -- By definition, a vertex is sent to its component and to itself as a vertex of that component.
  rfl

/-- The inverse of the bijection is on each factor the inverse of
`RootPairing.Base.componentIndexEquiv`. -/
@[simp]
theorem sigmaComponentIndexEquiv_symm_apply (b : P.Base) (C : P.Component)
    (k : Fin (b.componentDynkinType C).numRoots) :
    b.sigmaComponentIndexEquiv.symm ⟨C, k⟩ = ((b.componentIndexEquiv C).symm k : ι) := by
  simp [Equiv.symm_apply_eq]

theorem sigmaComponentIndexEquiv_apply (b : P.Base) (i : ι) :
    b.sigmaComponentIndexEquiv i =
      ⟨P.componentOf i, b.componentIndexEquiv (P.componentOf i)
        ⟨i, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩ :=
  b.sigmaComponentIndexEquiv_coe _ ⟨i, _⟩

/-- The bijection sends a root to a root of the factor of its component. -/
@[simp]
theorem sigmaComponentIndexEquiv_fst (b : P.Base) (i : ι) :
    (b.sigmaComponentIndexEquiv i).1 = P.componentOf i :=
  (rfl)

/-- The simple roots in an irreducible component are the nodes of the diagram of its Dynkin type:
this is the restriction of `RootPairing.Base.componentIndexEquiv` to the simple roots. The bijection
is an arbitrary choice among those that match the Cartan matrices
(`RootPairing.Base.cartanMatrix_componentSupportEquiv`), which differ by automorphisms of the
diagram. -/
noncomputable def componentSupportEquiv (b : P.Base) (C : P.Component) :
    {i : b.support // P.componentOf i = C} ≃ Fin (b.componentDynkinType C).rank :=
  -- Exchange the two conditions on an index: to lie in `b.support`, and to lie in `C`.
  calc {i : b.support // P.componentOf i = C}
    _ ≃ {i : ι // i ∈ b.support ∧ P.componentOf i = C} :=
      Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ b.support) (P.componentOf · = C)
    _ ≃ {i : ι // i ∈ C.supp ∧ i ∈ b.support} :=
      Equiv.subtypeEquivRight fun i ↦ by rw [C.mem_supp_iff, and_comm]
    _ ≃ {i : C.supp // (i : ι) ∈ b.support} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ C.supp) (· ∈ b.support)).symm
    _ ≃ ((b.componentDynkinType C).simplyConnectedBase (b.valid_componentDynkinType C)).support :=
      (b.componentIndexEquiv C).subtypeEquiv fun i ↦
        (b.componentIndexEquiv_mem_support_iff C i).symm
    _ ≃ Fin (b.componentDynkinType C).rank :=
      ((b.componentDynkinType C).simpleSupportEquivSimplyConnectedBase
        (b.valid_componentDynkinType C)).symm

/-- The node of a simple root is its index in the pinned root datum of its component. -/
theorem val_componentSupportEquiv (b : P.Base) (C : P.Component)
    (i : {i : b.support // P.componentOf i = C}) :
    (b.componentSupportEquiv C i : ℕ) = b.componentIndexEquiv C ⟨i, i.property⟩ :=
  -- By definition, the node is the one that the pinned base attaches to this index.
  DynkinType.val_simpleSupportEquivSimplyConnectedBase_symm _ _ _

/-- The index of a simple root in the pinned root datum of its component is the simple index of the
corresponding node. -/
theorem componentIndexEquiv_eq_simpleIndex (b : P.Base) (C : P.Component)
    (i : {i : b.support // P.componentOf i = C}) :
    b.componentIndexEquiv C ⟨i, i.property⟩ = (b.componentDynkinType C).simpleIndex
      (b.valid_componentDynkinType C) (b.componentSupportEquiv C i) :=
  (DynkinType.simpleIndex_simpleSupportEquivSimplyConnectedBase_symm _ _
    ⟨_, (b.componentIndexEquiv_mem_support_iff C ⟨i, i.property⟩).mpr i.val.property⟩).symm

/-- The root of a component whose index in the pinned root datum is the simple index of a node is
the simple root of that node. This is the inverse form of
`RootPairing.Base.componentIndexEquiv_eq_simpleIndex`. -/
@[simp]
theorem val_componentIndexEquiv_symm_simpleIndex (b : P.Base) (C : P.Component)
    (k : Fin (b.componentDynkinType C).rank) :
    (((b.componentIndexEquiv C).symm ((b.componentDynkinType C).simpleIndex
      (b.valid_componentDynkinType C) k) : C.supp) : ι) = (b.componentSupportEquiv C).symm k := by
  have h := b.componentIndexEquiv_eq_simpleIndex C ((b.componentSupportEquiv C).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, Equiv.symm_apply_apply]

/-- `RootPairing.Base.componentSupportEquiv` matches the Cartan matrix of the base with the standard
Cartan matrix of the Dynkin type of the component. -/
@[simp]
theorem cartanMatrix_componentSupportEquiv (b : P.Base) (C : P.Component)
    (i j : {i : b.support // P.componentOf i = C}) :
    (b.componentDynkinType C).cartanMatrix (b.componentSupportEquiv C i)
      (b.componentSupportEquiv C j) = b.cartanMatrix i j := by
  rw [← DynkinType.pairing_simpleIndex _ (b.valid_componentDynkinType C),
    ← componentIndexEquiv_eq_simpleIndex, ← componentIndexEquiv_eq_simpleIndex,
    pairing_componentIndexEquiv, cartanMatrix, cartanMatrixIn_def, pairingIn_eq_pairing]

/-- **The coordinates of a coroot in the simple coroots are those of its Dynkin type**: a coroot of
an irreducible component is the combination of the simple coroots of the component whose
coefficients are the coordinates of the corresponding coroot in the pinned simply connected root
datum. -/
theorem coroot_eq_sum_componentIndexEquiv (b : P.Base) (C : P.Component) (j : C.supp) :
    P.coroot j = ∑ k, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).coroot (b.componentIndexEquiv C j) k •
      P.coroot ((b.componentIndexEquiv C).symm
        ((b.componentDynkinType C).simpleIndex (b.valid_componentDynkinType C) k)) := by
  set t := b.componentDynkinType C
  set ht := b.valid_componentDynkinType C
  set e := b.componentIndexEquiv C with he
  set Q := t.simplyConnectedRootDatum ht
  have hQ : Q.coroot (e j) = ∑ k, Q.coroot (e j) k • Q.coroot (t.simpleIndex ht k) := by
    simp only [Q, DynkinType.coroot_simpleIndex]
    exact pi_eq_sum_univ' _
  -- The relation between coroots `-β^∨ + ∑ cₖ αₖ^∨ = 0` holds in `Q`, so it holds in `P`.
  have h := (sum_zsmul_root_eq_zero_iff_of_pairingIn (P := (P.ambientComponentPairing C).flip)
    (P₂ := Q.flip) e (fun i k ↦ by
      rw [pairingIn_eq_pairing, pairingIn_eq_pairing, pairing_flip, pairing_flip,
        ambientComponentPairing_pairing, he, b.pairing_componentIndexEquiv])
    (fun a : Option (Fin t.rank) ↦ a.elim (-1) (Q.coroot (e j)))
    (fun a ↦ a.elim j fun k ↦ e.symm (t.simpleIndex ht k))).mp (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, flip_root,
        Equiv.apply_symm_apply, ← hQ, neg_one_zsmul, neg_add_cancel])
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, flip_root,
    ambientComponentPairing_coroot, neg_one_zsmul] at h
  exact neg_add_eq_zero.mp h

/-- The value of a weight on a coroot of an irreducible component is the combination of its values
on the simple coroots of the component whose coefficients are the coordinates of the corresponding
coroot in the pinned simply connected root datum. -/
theorem coroot'_eq_sum_componentIndexEquiv (b : P.Base) (C : P.Component) (j : C.supp) (x : X) :
    P.coroot' j x = ∑ k, ((b.componentDynkinType C).simplyConnectedRootDatum
        (b.valid_componentDynkinType C)).coroot (b.componentIndexEquiv C j) k *
      P.coroot' ((b.componentSupportEquiv C).symm k) x := by
  have h := congrArg (P.toLinearMap x) (b.coroot_eq_sum_componentIndexEquiv C j)
  simpa only [map_sum, map_smul, smul_eq_mul, val_componentIndexEquiv_symm_simpleIndex,
    RootPairing.coroot', LinearMap.flip_apply] using h

/-- **Uniqueness of the Dynkin type of a component.** A valid type whose pinned simply connected
root datum matches the roots of the component with their integer pairings is the Dynkin type of the
component. -/
theorem componentDynkinType_eq_of_equiv (b : P.Base) (C : P.Component) {t : DynkinType}
    (ht : t.Valid) (e : C.supp ≃ Fin t.numRoots)
    (he : ∀ i j, (t.simplyConnectedRootDatum ht).pairing (e i) (e j) = P.pairing i j) :
    b.componentDynkinType C = t := by
  have ht' := b.valid_componentDynkinType C
  have := t.isReduced_simplyConnectedRootDatum ht
  have h := ((b.componentDynkinType C).hasCartanType_simplyConnectedRootDatum ht').mapOfPairingIn
    (P₂ := t.simplyConnectedRootDatum ht) ((b.componentIndexEquiv C).symm.trans e) fun i j ↦ by
      rw [pairingIn_eq_pairing, pairingIn_eq_pairing, Equiv.trans_apply, Equiv.trans_apply, he,
        ← b.pairing_componentIndexEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (h.of_base (t.simplyConnectedBase ht)).eq_of_valid
    (t.hasCartanType_simplyConnectedRootDatum ht) ht' ht

/-- **The Dynkin type of a component does not depend on the base.** -/
theorem componentDynkinType_eq_componentDynkinType (b b' : P.Base) (C : P.Component) :
    b.componentDynkinType C = b'.componentDynkinType C :=
  b.componentDynkinType_eq_of_equiv C (b'.valid_componentDynkinType C) (b'.componentIndexEquiv C)
    (b'.pairing_componentIndexEquiv C)

end RootPairing.Base
