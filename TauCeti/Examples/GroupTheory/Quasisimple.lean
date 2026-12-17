/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.AlmostSimple
public import TauCeti.GroupTheory.Quasisimple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.GroupTheory.IsPerfect

/-!
# Quasisimple and almost simple groups: examples

Checks for `TauCeti.IsQuasisimple` and `TauCeti.IsAlmostSimple`:

* the alternating group `Aₙ` on at least five letters is quasisimple and almost simple, being a
  nonabelian simple group; in particular `A₅` is, and it is the smallest such group;
* no symmetric group is quasisimple: the sign is a nontrivial homomorphism to a commutative group,
  so a symmetric group on at least two letters is not perfect, and the others are trivial. In
  particular `S₅` is not quasisimple;
* `A₅ × A₅` is not quasisimple: it is perfect with trivial centre, but each factor is a proper
  normal subgroup that is not central;
* the cyclic group `C₂` is not quasisimple, since it is commutative, and the trivial group is
  neither quasisimple nor almost simple, since both notions include nontriviality.

The group `C₂` is written multiplicatively, as `Multiplicative (ZMod 2)`.
-/

public section

namespace TauCeti.QuasisimpleExamples

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The alternating group on at least five letters is quasisimple. -/
theorem isQuasisimple_alternatingGroup (h5 : 5 ≤ Nat.card α) :
    IsQuasisimple (alternatingGroup α) := by
  have := alternatingGroup.isSimpleGroup h5
  have : Group.IsPerfect (alternatingGroup α) := ⟨commutator_alternatingGroup_eq_top h5⟩
  exact IsSimpleGroup.isQuasisimple_iff.2 (Group.IsPerfect.not_isMulCommutative _)

/-- The alternating group on at least five letters is almost simple. -/
theorem isAlmostSimple_alternatingGroup (h5 : 5 ≤ Nat.card α) :
    IsAlmostSimple (alternatingGroup α) :=
  have := alternatingGroup.isSimpleGroup h5
  IsSimpleGroup.isAlmostSimple_of_not_isMulCommutative
    (isQuasisimple_alternatingGroup h5).not_isMulCommutative

/-- `A₅` is quasisimple and almost simple. -/
example : IsQuasisimple (alternatingGroup (Fin 5)) ∧ IsAlmostSimple (alternatingGroup (Fin 5)) :=
  ⟨isQuasisimple_alternatingGroup (by simp), isAlmostSimple_alternatingGroup (by simp)⟩

/-- **No symmetric group on a finite type is quasisimple.** -/
theorem not_isQuasisimple_perm {β : Type*} [Finite β] : ¬IsQuasisimple (Perm β) := by
  classical
  have := Fintype.ofFinite β
  -- A perfect group has only trivial homomorphisms to the commutative group `ℤˣ`, while the sign
  -- of a transposition is `-1`.
  intro h
  have := h.isPerfect
  obtain ⟨σ, hσ⟩ := @exists_ne _ h.nontrivial 1
  obtain ⟨a, ha⟩ := not_forall.1 fun h' ↦ hσ (Equiv.ext h')
  have ha' : a ≠ σ a := fun e ↦ ha e.symm
  have hsign : Perm.sign (swap a (σ a)) = 1 := by
    rw [Subsingleton.elim (Perm.sign : Perm β →* ℤˣ) 1, MonoidHom.one_apply]
  rw [Perm.sign_swap ha'] at hsign
  exact absurd hsign (by decide)

/-- `S₅` is not quasisimple. -/
example : ¬IsQuasisimple (Perm (Fin 5)) := not_isQuasisimple_perm

/-- `A₅ × A₅` is not quasisimple, although it is perfect. -/
example : ¬IsQuasisimple (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :=
  have := (isQuasisimple_alternatingGroup (α := Fin 5) (by simp)).nontrivial
  not_isQuasisimple_prod

/-- The cyclic group `C₂` is not quasisimple, being commutative. -/
example : ¬IsQuasisimple (Multiplicative (ZMod 2)) :=
  fun h ↦ h.not_isMulCommutative inferInstance

/-- The trivial group is neither quasisimple nor almost simple. -/
example : ¬IsQuasisimple PUnit ∧ ¬IsAlmostSimple PUnit :=
  ⟨fun h ↦ not_nontrivial PUnit h.nontrivial, fun h ↦ not_nontrivial PUnit h.nontrivial⟩

end TauCeti.QuasisimpleExamples
