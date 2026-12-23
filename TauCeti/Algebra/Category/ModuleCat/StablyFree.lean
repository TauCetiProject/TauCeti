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

/-!
# Stably free modules as a class of objects

The finitely generated stably free modules over a ring `R` are the objects of `ModuleCat R` which
are stably in the class of finitely generated free modules
(`ModuleCat.stably_isFreeFiniteModule`). They are closed under cancellation: if `M × N` and `N` are
finitely generated stably free, then so is `M`
(`ModuleCat.isClosedUnderCancellation_finite_isStablyFree`). They are in general not stable under
retracts, since every finitely generated projective module is a retract of a finitely generated free
one.
-/

public section

universe v u

open CategoryTheory Limits Module

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- The class of finitely generated stably free modules is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_finite_isStablyFree :
    ObjectProperty.IsClosedUnderIsomorphisms
      fun M : ModuleCat.{v} R ↦ Module.Finite R M ∧ IsStablyFree R M where
  of_iso e := fun ⟨_, _⟩ ↦ ⟨.equiv e.toLinearEquiv, .equiv e.toLinearEquiv⟩

/-- **Cancellation for finitely generated stably free modules**: if `M ⊞ N` and `N` are finitely
generated stably free, then so is `M`. -/
instance isClosedUnderCancellation_finite_isStablyFree :
    ObjectProperty.IsClosedUnderCancellation
      fun M : ModuleCat.{v} R ↦ Module.Finite R M ∧ IsStablyFree R M where
  prop_of_biprod {M N} h hN := by
    obtain ⟨_, _⟩ := h
    obtain ⟨_, _⟩ := hN
    have : IsStablyFree R (M × N) := .equiv (biprodIsoProd M N).toLinearEquiv
    exact ⟨(BinaryBiproduct.bicone M N).retract_left.moduleFinite, .of_prod_left (N := N)⟩

/-- **Stably free modules**: a module is stably in the class of finitely generated free modules if
and only if it is finitely generated and stably free. -/
theorem stably_isFreeFiniteModule :
    (TauCeti.isFreeFiniteModule.{u} R).stably =
      fun M : ModuleCat.{u} R ↦ Module.Finite R M ∧ IsStablyFree R M := by
  refine le_antisymm (ObjectProperty.stably_le fun M hM ↦ ?_) ?_
  · obtain ⟨_, _⟩ := TauCeti.isFreeFiniteModule_iff.1 hM
    exact ⟨inferInstance, inferInstance⟩
  rintro M ⟨_, _⟩
  obtain ⟨N, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R M
  exact (ObjectProperty.stably_iff _).2 ⟨of R N, of R (M × N),
    TauCeti.isFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩,
    TauCeti.isFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩, ⟨biprodIsoProd M (of R N)⟩⟩

end ModuleCat
