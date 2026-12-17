/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.SpecificGroups.Alternating.Quasisimple

/-!
# Quasisimple and almost simple groups: examples

Checks for `TauCeti.IsQuasisimple` and `TauCeti.IsAlmostSimple`:

* `A₅` is quasisimple and almost simple, being a nonabelian simple group
  (`alternatingGroup.isQuasisimple`, `alternatingGroup.isAlmostSimple`);
* no symmetric group on a finite type is quasisimple (`Equiv.Perm.not_isQuasisimple`): the sign is
  a nontrivial homomorphism to a commutative group, so a symmetric group on at least two letters is
  not perfect, and the others are trivial. In particular `S₅` is not quasisimple;
* `A₅ × A₅` is not quasisimple: it is perfect with trivial centre, but each factor is a proper
  normal subgroup that is not central;
* the cyclic group `C₂` is not quasisimple, since it is commutative, and the trivial group is
  neither quasisimple nor almost simple, since both notions include nontriviality.

The group `C₂` is written multiplicatively, as `Multiplicative (ZMod 2)`.
-/

public section

namespace TauCeti.QuasisimpleExamples

open Equiv

/-- `A₅` is quasisimple and almost simple. -/
example : IsQuasisimple (alternatingGroup (Fin 5)) ∧ IsAlmostSimple (alternatingGroup (Fin 5)) :=
  ⟨alternatingGroup.isQuasisimple (by simp), alternatingGroup.isAlmostSimple (by simp)⟩

/-- `S₅` is not quasisimple. -/
example : ¬IsQuasisimple (Perm (Fin 5)) := Perm.not_isQuasisimple

/-- `A₅ × A₅` is not quasisimple, although it is perfect. -/
example : ¬IsQuasisimple (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :=
  have := (alternatingGroup.isQuasisimple (α := Fin 5) (by simp)).nontrivial
  not_isQuasisimple_prod

/-- The cyclic group `C₂` is not quasisimple, being commutative. -/
example : ¬IsQuasisimple (Multiplicative (ZMod 2)) :=
  fun h ↦ h.not_isMulCommutative inferInstance

/-- The trivial group is neither quasisimple nor almost simple. -/
example : ¬IsQuasisimple PUnit ∧ ¬IsAlmostSimple PUnit :=
  ⟨fun h ↦ not_nontrivial PUnit h.nontrivial, fun h ↦ not_nontrivial PUnit h.nontrivial⟩

end TauCeti.QuasisimpleExamples
