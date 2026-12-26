/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Matching lifts for simplicial spaces

A simplicial space admits matching lifts if its space of vertices is Kan and a
family of simplices over a subcomplex extends over any weakly equivalent larger
complex when compatible extensions of its faces are given. This is the lifting
condition for the matching maps written without a choice of matching objects.

It will be used to assemble diagrams over the simplices of a simplicial set.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace CategoryTheory.SimplicialObject

/-- The extension conditions for a simplicial space, expressed in terms of its faces. -/
public structure HasMatchingLifts (A : SimplicialObject SSet.{u}) : Prop where
  /-- A family of vertices takes values in a Kan complex. -/
  kan : SSet.KanComplex (A _⦋0⦌)
  /-- A family with prescribed faces extends along a monic weak homotopy equivalence. -/
  lift {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] [SSet.IsWeakHomotopyEquivalence i]
      (n : ℕ) (u : X ⟶ A _⦋n + 1⦌) (b : Fin (n + 2) → (Y ⟶ A _⦋n⦌))
      (h : ∀ k : ℕ, k ≤ n → ∀ (s t : ⦋k⦌ ⟶ ⦋n⦌) (j l : Fin (n + 2)),
        s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l →
        b j ≫ A.map s.op = b l ≫ A.map t.op)
      (e : ∀ j, i ≫ b j = u ≫ A.δ j) :
      ∃ v : Y ⟶ A _⦋n + 1⦌, i ≫ v = u ∧ ∀ j, v ≫ A.δ j = b j

open HomotopicalAlgebra MorphismProperty SSet SSet.modelCategoryQuillen

/-- A monic weak homotopy equivalence lifts against Kan fibrations over Kan complexes.
Factor the bottom map to replace the target of the inclusion by a Kan complex. -/
public theorem hasLiftingProperty_of_weakHomotopyEquivalence {X Y E B : SSet.{u}}
    (i : X ⟶ Y) [Mono i] [IsWeakHomotopyEquivalence i] (p : E ⟶ B)
    [Fibration p] [KanComplex B] : HasLiftingProperty i p := by
  constructor
  intro a b sq
  let h := factorizationData anodyneExtensions (fibrations SSet.{u}) b
  have : Fibration h.p := (fibration_iff _).2 h.hp
  have : KanComplex h.Z := isFibrant_of_fibration h.p
  have : Mono h.i := anodyneExtensions_le_monomorphisms _ h.hi
  have := h.hi.isWeakHomotopyEquivalence
  have hi : anodyneExtensions (i ≫ h.i) :=
    (anodyneExtensions_iff_isWeakHomotopyEquivalence _).2 inferInstance
  have := hi p (mem_fibrations p)
  have sq' : CommSq a (i ≫ h.i) p h.p := ⟨by rw [Category.assoc, h.fac, sq.w]⟩
  exact ⟨⟨h.i ≫ sq'.lift, by rw [← Category.assoc, sq'.fac_left],
    by rw [Category.assoc, sq'.fac_right, h.fac]⟩⟩

end CategoryTheory.SimplicialObject
