/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
public import TauCeti.Data.Fin.DistinctPairs.Two

/-!
# The two roots of the simply connected datum of type `A₁`

This file enumerates the two roots `α` and `-α` of the simply connected root datum of type `A₁`. It
checks that the two weights of the standard module of `SL₂` differ by `α`, and that the first of
them pairs with the coroot of `α` to `1`. These are the data from which the standard module is
constructed in other examples.
-/

public section

open TauCeti.DynkinType (root_typeAIndexEquiv coroot_typeAIndexEquiv typeAIndexEquiv
  typeASimplyConnectedRootDatum toLinearMap_typeASimplyConnectedRootDatum)

namespace TauCeti.Examples

/-- The two roots of type `A₁`: first `α`, then `-α`. -/
noncomputable def typeAOneRoots : Fin 2 ≃ Fin (1 * (1 + 1)) :=
  finTwoDistinctPairsEquiv.trans (typeAIndexEquiv 1)

/-- The root with the index `a` is the root of the pair `(a, a + 1)`. -/
theorem typeAOneRoots_apply (a : Fin 2) :
    typeAOneRoots a = typeAIndexEquiv 1 (finTwoDistinctPairsEquiv a) :=
  (rfl)

/-- The root `α` takes the value `2`. -/
theorem typeAOne_root_apply (k : Fin 1) :
    (typeASimplyConnectedRootDatum 1).root (typeAOneRoots 0) k = 2 := by
  rw [Subsingleton.elim k 0]
  exact (root_typeAIndexEquiv _ _).trans (by simp)

/-- The root `α` is the difference of the two weights of the standard module. -/
theorem typeAOne_root : (typeASimplyConnectedRootDatum 1).root (typeAOneRoots 0) =
    SlStd.weight 1 0 - SlStd.weight 1 1 := by
  ext k
  rw [typeAOne_root_apply, Subsingleton.elim k 0]
  simp

/-- The first weight of the standard module pairs with the coroot of `α` to `1`. -/
theorem typeAOne_coroot : (typeASimplyConnectedRootDatum 1).toLinearMap (SlStd.weight 1 0)
    ((typeASimplyConnectedRootDatum 1).coroot (typeAOneRoots 0)) = 1 := by
  have h : (typeASimplyConnectedRootDatum 1).coroot (typeAOneRoots 0) 0 = 1 :=
    (coroot_typeAIndexEquiv _ _).trans (by simp)
  simp [h, dotProduct]

end TauCeti.Examples
