/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.ConnectedComponents
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Checks for the double quotient `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`

These are checks of the two adelic quotients of `GL₂` at principal level `K(3)`.

* The quotient by `ℝ^×SO(2)` has two connected components, and the involution induced by
  `z ↦ -conj z` has no fixed point, since it exchanges them.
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

/-- `K(3)` is open in `GL₂(𝔸_f)`. -/
theorem isOpen_K3 : IsOpen (K3 : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
  isOpen_principalLevel ℚ (Fin 2) (Ideal.span_singleton_natCast_ne_bot three_ne_zero)

/-- At level `K(3)` the quotient by `ℝ^×SO(2)` has two connected components. -/
theorem card_connectedComponents_adelicQuotient :
    Nat.card (ConnectedComponents (AdelicQuotient K3)) = 2 := by
  rw [Nat.card_congr (connectedComponentsAdelicQuotientEquiv isOpen_K3)]
  exact card_components_principalLevel 3

/-- At level `K(3)` the quotient by `ℝ^×O(2)` has one connected component. -/
theorem card_connectedComponents_orthogonalAdelicQuotient :
    Nat.card (ConnectedComponents (OrthogonalAdelicQuotient K3)) = 1 := by
  rw [Nat.card_congr (connectedComponentsOrthogonalAdelicQuotientEquiv isOpen_K3)]
  have h : Nat.card (RationalComponents K3) * 2 = 2 :=
    card_rationalComponents_principalLevel_mul_two 3 (by norm_num)
  lia

/-- At level `K(3)` the involution of the level space exchanges the two components, so it has no
fixed point. -/
theorem levelConj_ne_self (x : LevelSpace K3) : levelConj K3 x ≠ x := by
  induction x using Quotient.inductionOn with | _ x
  intro h
  have h' := congrArg (componentsPrincipalLevelEquiv 3 ∘ levelSpaceToComponents K3) h
  rw [levelConj_mk, Function.comp_apply, Function.comp_apply, levelSpaceToComponents_mk,
    levelSpaceToComponents_mk, componentsPrincipalLevelEquiv_ratJ_mul] at h'
  exact absurd h' ((by decide : ∀ a : (ZMod 3)ˣ, -a ≠ a) _)

end TauCeti.Examples.OrthogonalAdelicQuotient
