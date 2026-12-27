/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Sets of finitely generated subgroups

This file defines the condition that all members of a set of subgroups are finitely generated. For
the set of peripheral subgroups of a relatively hyperbolic group, or of a convergence action, this
is a condition that some definitions of relative hyperbolicity include and others do not.

## Main definitions

* `TauCeti.HasFinitelyGeneratedMembers ℋ`: all members of the set `ℋ` of subgroups are finitely
  generated.

## Main results

* `MonoidHom.hasFinitelyGeneratedMembers_image_map_iff`: an injective homomorphism preserves and
  reflects this condition.
* `TauCeti.hasFinitelyGeneratedMembers_of_commGroup`: every set of subgroups of a finitely generated
  commutative group satisfies this condition.
-/

public section

open Function Set

namespace TauCeti

variable {G H : Type*} [Group G] [Group H] {ℋ : Set (Subgroup G)}

/-- A set of subgroups has finitely generated members if each subgroup in it is finitely
generated. -/
def HasFinitelyGeneratedMembers (ℋ : Set (Subgroup G)) : Prop :=
  ∀ P ∈ ℋ, IsMulFG P

/-- The defining characterization of a set of subgroups with finitely generated members. -/
theorem hasFinitelyGeneratedMembers_iff :
    HasFinitelyGeneratedMembers ℋ ↔ ∀ P ∈ ℋ, IsMulFG P := Iff.rfl

/-- The empty set of subgroups has finitely generated members. -/
@[simp]
theorem hasFinitelyGeneratedMembers_empty :
    HasFinitelyGeneratedMembers (∅ : Set (Subgroup G)) :=
  fun _ ↦ False.elim

/-- Every set of subgroups of a finitely generated commutative group has finitely generated
members. -/
theorem hasFinitelyGeneratedMembers_of_commGroup {G : Type*} [CommGroup G] [IsMulFG G]
    (ℋ : Set (Subgroup G)) : HasFinitelyGeneratedMembers ℋ :=
  fun _ _ ↦ inferInstance

/-- An injective homomorphism preserves and reflects that the members of a set of subgroups are
finitely generated. -/
theorem _root_.MonoidHom.hasFinitelyGeneratedMembers_image_map_iff (φ : G →* H)
    (hφ : Injective φ) :
    HasFinitelyGeneratedMembers (Subgroup.map φ '' ℋ) ↔ HasFinitelyGeneratedMembers ℋ :=
  forall_mem_image.trans <|
    forall₂_congr fun P _ ↦ (isMulFG_congr (P.equivMapOfInjective φ hφ)).symm

end TauCeti
