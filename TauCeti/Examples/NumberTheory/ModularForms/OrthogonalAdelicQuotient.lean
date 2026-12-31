/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.ConnectedComponents

/-!
# Checks for the double quotient `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`

These are checks of the two adelic quotients of `GL₂` at principal level `K(3)`.

* The quotient by `ℝ^×SO(2)` has two connected components.
* The involution induced by `z ↦ -conj z` has no fixed point.
* The quotient by `ℝ^×O(2)` is connected.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open TauCeti.AdelicExamples.GL2
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti.Examples.OrthogonalAdelicQuotient

/-- The principal level `K(3)`. -/
abbrev K3 : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
  principalLevel ℚ (Fin 2) (Ideal.span {((3 : ℕ) : ℤ)})

/-- At level `K(3)` the quotient by `ℝ^×SO(2)` has two connected components. -/
theorem card_connectedComponents_adelicQuotient :
    Nat.card (ConnectedComponents (AdelicQuotient K3)) = 2 :=
  card_connectedComponents_adelicQuotient_principalLevel 3

/-- At level `K(3)` the quotient by `ℝ^×O(2)` has one connected component. -/
theorem card_connectedComponents_orthogonalAdelicQuotient :
    Nat.card (ConnectedComponents (OrthogonalAdelicQuotient K3)) = 1 := by
  have h : Nat.card (ConnectedComponents (OrthogonalAdelicQuotient K3)) * 2 = 2 :=
    card_connectedComponents_orthogonalAdelicQuotient_principalLevel_mul_two (by norm_num)
  lia

/-- At level `K(3)` the involution of the level space has no fixed point. -/
theorem levelConj_ne_self (x : LevelSpace K3) : levelConj K3 x ≠ x :=
  levelConj_principalLevel_ne_self (by norm_num) x

end TauCeti.Examples.OrthogonalAdelicQuotient
