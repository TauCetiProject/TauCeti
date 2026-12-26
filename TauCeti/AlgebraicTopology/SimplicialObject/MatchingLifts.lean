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

The relative condition on a map of simplicial spaces also prescribes the image
of the extension. Both conditions allow diagrams over the simplices of a
simplicial set to be assembled.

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

/-- The matching lift conditions for a map, with the image of each lift prescribed. -/
public structure HasRelativeMatchingLifts {Z W : SimplicialObject SSet.{u}} (p : Z ⟶ W) :
    Prop where
  /-- In degree zero there are no boundary conditions. -/
  zero {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] [SSet.IsWeakHomotopyEquivalence i]
      (u : X ⟶ Z _⦋0⦌) (w : Y ⟶ W _⦋0⦌) (h : u ≫ p.app (op ⦋0⦌) = i ≫ w) :
      ∃ v : Y ⟶ Z _⦋0⦌, i ≫ v = u ∧ v ≫ p.app (op ⦋0⦌) = w
  /-- In positive degrees prescribe a compatible family of faces over the base. -/
  lift {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] [SSet.IsWeakHomotopyEquivalence i]
      (n : ℕ) (u : X ⟶ Z _⦋n + 1⦌) (b : Fin (n + 2) → (Y ⟶ Z _⦋n⦌))
      (h : ∀ k : ℕ, k ≤ n → ∀ (s t : ⦋k⦌ ⟶ ⦋n⦌) (j l : Fin (n + 2)),
        s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l →
        b j ≫ Z.map s.op = b l ≫ Z.map t.op)
      (e : ∀ j, i ≫ b j = u ≫ Z.δ j)
      (w : Y ⟶ W _⦋n + 1⦌) (hw : u ≫ p.app (op ⦋n + 1⦌) = i ≫ w)
      (hb : ∀ j, b j ≫ p.app (op ⦋n⦌) = w ≫ W.δ j) :
      ∃ v : Y ⟶ Z _⦋n + 1⦌, i ≫ v = u ∧ (∀ j, v ≫ Z.δ j = b j) ∧
        v ≫ p.app (op ⦋n + 1⦌) = w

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

open Limits

/-- Absolute matching lifts give relative matching lifts over the terminal simplicial space. -/
public theorem HasMatchingLifts.toRelative {Z : SimplicialObject SSet.{u}}
    (hz : HasMatchingLifts Z) : HasRelativeMatchingLifts (terminal.from Z) := by
  have ht (a : SimplexCategoryᵒᵖ) : IsTerminal ((⊤_ (SimplicialObject SSet.{u})).obj a) :=
    IsTerminal.isTerminalObj ((evaluation _ _).obj a) _ terminalIsTerminal
  constructor
  · intro X Y i _ _ u w _
    have := hz.kan
    have := kanComplex_of_isTerminal (terminalIsTerminal (C := SSet.{u}))
    have := hasLiftingProperty_of_weakHomotopyEquivalence i (terminal.from (Z _⦋0⦌))
    have sq : CommSq u i (terminal.from _) (terminal.from _) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left, (ht _).hom_ext _ _⟩
  · intro X Y i _ _ n u b h e w _ _
    obtain ⟨v, hv, hb⟩ := hz.lift i n u b h e
    exact ⟨v, hv, hb, (ht _).hom_ext _ _⟩

end CategoryTheory.SimplicialObject
