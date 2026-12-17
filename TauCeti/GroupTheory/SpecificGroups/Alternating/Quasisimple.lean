/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import TauCeti.GroupTheory.AlmostSimple
public import TauCeti.GroupTheory.Quasisimple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import TauCeti.GroupTheory.IsPerfect

/-!
# Alternating and symmetric groups: perfectness, quasisimplicity and almost simplicity

The alternating group on at least five letters is perfect (`alternatingGroup.isPerfect`). Being a
nonabelian simple group, it is quasisimple (`alternatingGroup.isQuasisimple`) and almost simple
(`alternatingGroup.isAlmostSimple`).

No symmetric group on a finite type is quasisimple (`Equiv.Perm.not_isQuasisimple`): the sign is a
nontrivial homomorphism to a commutative group as soon as there are two letters, so the symmetric
group is not perfect, while on fewer letters it is trivial.
-/

public section

open Equiv TauCeti

namespace alternatingGroup

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The alternating group on at least five letters is perfect. -/
theorem isPerfect (h5 : 5 ≤ Nat.card α) : Group.IsPerfect (alternatingGroup α) :=
  ⟨commutator_alternatingGroup_eq_top h5⟩

/-- The alternating group on at least five letters is quasisimple. -/
theorem isQuasisimple (h5 : 5 ≤ Nat.card α) : IsQuasisimple (alternatingGroup α) := by
  have := isSimpleGroup h5
  have := isPerfect h5
  exact IsSimpleGroup.isQuasisimple_iff.2 (Group.IsPerfect.not_isMulCommutative _)

/-- The alternating group on at least five letters is almost simple. -/
theorem isAlmostSimple (h5 : 5 ≤ Nat.card α) : IsAlmostSimple (alternatingGroup α) :=
  have := isSimpleGroup h5
  IsSimpleGroup.isAlmostSimple_of_not_isMulCommutative (isQuasisimple h5).not_isMulCommutative

end alternatingGroup

namespace Equiv.Perm

/-- **No symmetric group on a finite type is quasisimple.** -/
theorem not_isQuasisimple {β : Type*} [Finite β] : ¬IsQuasisimple (Perm β) := by
  classical
  have := Fintype.ofFinite β
  -- A perfect group has only trivial homomorphisms to the commutative group `ℤˣ`, while the sign
  -- of a transposition is `-1`.
  intro h
  have := h.isPerfect
  obtain ⟨σ, hσ⟩ := @exists_ne _ h.nontrivial 1
  obtain ⟨a, ha⟩ := not_forall.1 fun h' ↦ hσ (Equiv.ext h')
  have ha' : a ≠ σ a := fun e ↦ ha e.symm
  have hsign : sign (swap a (σ a)) = 1 := by
    rw [Subsingleton.elim (sign : Perm β →* ℤˣ) 1, MonoidHom.one_apply]
  rw [sign_swap ha'] at hsign
  exact absurd hsign (by decide)

end Equiv.Perm
