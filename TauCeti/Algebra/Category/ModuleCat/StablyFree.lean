/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.StablyFree.Basic
public import TauCeti.Algebra.Category.ModuleCat.FreeFinite
public import TauCeti.CategoryTheory.ObjectProperty.Stably
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Module.StablyFree.Prod
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finitely generated stably free modules

For a ring `R`, `TauCeti.isStablyFreeFiniteModule R` is the object property of `ModuleCat R` of
being a finitely generated stably free `R`-module. These are the objects which are stably in the
class of finitely generated free modules (`TauCeti.stably_isFreeFiniteModule`). They are closed
under cancellation: if `M ⊞ N` and `N` are finitely generated stably free, then so is `M`. They are
in general not stable under retracts, since every finitely generated projective module is a retract
of a finitely generated free one.

## Main definitions

* `TauCeti.isStablyFreeFiniteModule`: the finitely generated stably free modules.

## Main results

* `TauCeti.isStablyFreeFiniteModule_iff`: membership.
* The finitely generated stably free modules are closed under isomorphisms, cancellation and finite
  products.
* `TauCeti.stably_isFreeFiniteModule`: they are the modules stably in the class of finitely
  generated free modules.
-/

public section

universe v u

open CategoryTheory Limits Module

namespace TauCeti

variable (R : Type u) [Ring R]

/-- Finitely generated stably free modules, as a property of objects of `ModuleCat R`. -/
def isStablyFreeFiniteModule : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.Finite R M ∧ IsStablyFree R M

variable {R}

@[simp]
theorem isStablyFreeFiniteModule_iff {M : ModuleCat.{v} R} :
    isStablyFreeFiniteModule R M ↔ Module.Finite R M ∧ IsStablyFree R M :=
  Iff.rfl

instance (M : (isStablyFreeFiniteModule.{v} R).FullSubcategory) : Module.Finite R M.obj :=
  (isStablyFreeFiniteModule_iff.1 M.property).1

instance (M : (isStablyFreeFiniteModule.{v} R).FullSubcategory) : IsStablyFree R M.obj :=
  (isStablyFreeFiniteModule_iff.1 M.property).2

/-- The class of finitely generated stably free modules is closed under isomorphisms. -/
instance : (isStablyFreeFiniteModule.{v} R).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨_, _⟩ := isStablyFreeFiniteModule_iff.1 h
    exact isStablyFreeFiniteModule_iff.2 ⟨.equiv e.toLinearEquiv, .equiv e.toLinearEquiv⟩

/-- **Cancellation for finitely generated stably free modules**: if `M ⊞ N` and `N` are finitely
generated stably free, then so is `M`. -/
instance : (isStablyFreeFiniteModule.{v} R).IsClosedUnderCancellation where
  prop_of_biprod {M N} h hN := by
    obtain ⟨_, _⟩ := isStablyFreeFiniteModule_iff.1 h
    obtain ⟨_, _⟩ := isStablyFreeFiniteModule_iff.1 hN
    have : IsStablyFree R (M × N) := .equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv
    exact isStablyFreeFiniteModule_iff.2
      ⟨(BinaryBiproduct.bicone M N).retract_left.moduleFinite, .of_prod_left (N := N)⟩

instance : (isStablyFreeFiniteModule.{v} R).ContainsZero where
  exists_zero := ⟨.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    isStablyFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩⟩

/-- The class of finitely generated stably free modules is closed under binary products. -/
instance : (isStablyFreeFiniteModule.{v} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    obtain ⟨_, _⟩ := isStablyFreeFiniteModule_iff.1 hM
    obtain ⟨_, _⟩ := isStablyFreeFiniteModule_iff.1 hN
    let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm
    exact isStablyFreeFiniteModule_iff.2 ⟨.equiv e, .equiv e⟩

instance : (isStablyFreeFiniteModule.{v} R).IsClosedUnderFiniteProducts :=
  .mk'

variable (R) in
/-- **Stably free modules**: a module is stably in the class of finitely generated free modules if
and only if it is finitely generated and stably free. -/
@[simp]
theorem stably_isFreeFiniteModule :
    (isFreeFiniteModule.{u} R).stably = isStablyFreeFiniteModule.{u} R := by
  refine le_antisymm (ObjectProperty.stably_le fun M hM ↦ ?_) fun M hM ↦ ?_
  · obtain ⟨_, _⟩ := isFreeFiniteModule_iff.1 hM
    exact isStablyFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩
  · obtain ⟨_, _⟩ := isStablyFreeFiniteModule_iff.1 hM
    obtain ⟨N, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R M
    exact (ObjectProperty.stably_iff _).2 ⟨.of R N, .of R (M × N),
      isFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩,
      isFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩,
      ⟨ModuleCat.biprodIsoProd M (.of R N)⟩⟩

end TauCeti
