/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Order.Interval.Set.Nat

/-!
# Finiteness of bounded-conductor families

Primitive Dirichlet characters of bounded conductor form a finite set, so counts of such
families do not require choosing an ambient multiple of all their levels.
-/

public section

namespace TauCeti.PrimitiveDirichletCharacter

/-- There are only finitely many primitive Dirichlet characters of conductor at most `N`. -/
theorem finite_setOf_level_le (N : ℕ) :
    {ξ : PrimitiveDirichletCharacter | (ξ.level : ℕ) ≤ N}.Finite := by
  apply Set.Finite.of_finite_fibers (fun ξ : PrimitiveDirichletCharacter ↦ (ξ.level : ℕ))
  · exact (Set.finite_Iic N).subset fun _ ⟨_, hξ, h⟩ ↦ h ▸ hξ
  · rintro n ⟨ξ, _, rfl⟩
    refine (Set.finite_range (of (N := ξ.level))).subset ?_
    rintro ⟨n, χ, hχ⟩ ⟨_, he⟩
    have hn : n = ξ.level := PNat.eq he
    subst n
    exact ⟨χ, of_character ⟨ξ.level, χ, hχ⟩⟩

end TauCeti.PrimitiveDirichletCharacter
