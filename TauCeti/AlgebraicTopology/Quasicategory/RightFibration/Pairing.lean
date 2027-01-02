/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# The pullback of a left and a right fibration

For a left fibration with initial vertex and a right fibration with terminal
vertex, their pullback computes both fibres at the images of these vertices.
The comparison maps are natural for maps over the common base that preserve
the chosen vertex on the opposite side.
-/

public section

open CategoryTheory Limits Simplicial

universe u

namespace SSet

variable {E R B : SSet.{u}}

/-- The inclusion of a terminal vertex is right anodyne. -/
theorem IsTerminalVertex.rightAnodyneExtensions_const {r : R _⦋0⦌} (hr : R.IsTerminalVertex r) :
    rightAnodyneExtensions (const r : Δ[0] ⟶ R) := by
  rw [← leftAnodyneExtensions_opFunctor_map_iff, opFunctor_map_const,
    ← MorphismProperty.cancel_left_of_respectsIso leftAnodyneExtensions
      (stdSimplex.opIso ⦋0⦌).inv, comp_const]
  exact ((isInitialVertex_op_iff r).2 hr).leftAnodyneExtensions_const

namespace fiber

variable (p : E ⟶ B) (q : R ⟶ B) {x y : B _⦋0⦌} {a : E _⦋0⦌} {r : R _⦋0⦌}

/-- Include a fibre of the left fibration, holding the right coordinate fixed. -/
noncomputable def toPairLeft (hr : q.app _ r = y) :
    (fiber p y : SSet.{u}) ⟶ pullback p q :=
  pullback.lift (fiber p y).ι (const r) (by rw [ι_comp, const_comp, hr])

/-- Include a fibre of the right fibration, holding the left coordinate fixed. -/
noncomputable def toPairRight (ha : p.app _ a = x) :
    (fiber q x : SSet.{u}) ⟶ pullback p q :=
  pullback.lift (const a) (fiber q x).ι (by rw [ι_comp, const_comp, ha])

@[reassoc (attr := simp)]
theorem toPairLeft_fst (hr : q.app _ r = y) :
    toPairLeft p q hr ≫ pullback.fst p q = (fiber p y).ι := by simp [toPairLeft]

@[reassoc (attr := simp)]
theorem toPairLeft_snd (hr : q.app _ r = y) :
    toPairLeft p q hr ≫ pullback.snd p q = const r := by simp [toPairLeft]

@[reassoc (attr := simp)]
theorem toPairRight_fst (ha : p.app _ a = x) :
    toPairRight p q ha ≫ pullback.fst p q = const a := by simp [toPairRight]

@[reassoc (attr := simp)]
theorem toPairRight_snd (ha : p.app _ a = x) :
    toPairRight p q ha ≫ pullback.snd p q = (fiber q x).ι := by simp [toPairRight]

theorem isWeakHomotopyEquivalence_toPairLeft [LeftFibration p] (hr : q.app _ r = y)
    (ht : R.IsTerminalVertex r) : IsWeakHomotopyEquivalence (toPairLeft p q hr) := by
  have : LeftFibration (pullback.snd p q) :=
    LeftFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have h : IsPullback (toPairLeft p q hr) (stdSimplex.isTerminalObj₀.from _)
      (pullback.snd p q) (const r : Δ[0] ⟶ R) := by
    refine .of_right ?_ (by simp) (IsPullback.of_hasPullback p q)
    rw [toPairLeft_fst, const_comp, hr]
    exact isPullback p y
  exact (rightAnodyneExtensions_le_anodyneExtensions _
    (ht.rightAnodyneExtensions_const.of_isPullback h.flip)).isWeakHomotopyEquivalence

theorem isWeakHomotopyEquivalence_toPairRight [RightFibration q] (ha : p.app _ a = x)
    (hi : E.IsInitialVertex a) : IsWeakHomotopyEquivalence (toPairRight p q ha) := by
  have : RightFibration (pullback.fst p q) :=
    RightFibration.of_isPullback (IsPullback.of_hasPullback _ _).flip
  have h : IsPullback (toPairRight p q ha) (stdSimplex.isTerminalObj₀.from _)
      (pullback.fst p q) (const a : Δ[0] ⟶ E) := by
    refine .of_right ?_ (by simp) (IsPullback.of_hasPullback p q).flip
    rw [toPairRight_snd, const_comp, ha]
    exact isPullback q x
  exact (leftAnodyneExtensions_le_anodyneExtensions _
    (hi.leftAnodyneExtensions_const.of_isPullback h.flip)).isWeakHomotopyEquivalence

variable {p} {E' : SSet.{u}} {p' : E' ⟶ B}

/-- The map on pullbacks induced by a map of left fibrations. -/
noncomputable def pairMap (k : E' ⟶ E) (hk : k ≫ p = p') :
    pullback p' q ⟶ pullback p q :=
  pullback.lift (pullback.fst p' q ≫ k) (pullback.snd p' q)
    (by rw [Category.assoc, hk, pullback.condition])

@[reassoc (attr := simp)]
lemma pairMap_fst (k : E' ⟶ E) (hk : k ≫ p = p') :
    pairMap q k hk ≫ pullback.fst p q = pullback.fst p' q ≫ k := by simp [pairMap]

@[reassoc (attr := simp)]
lemma pairMap_snd (k : E' ⟶ E) (hk : k ≫ p = p') :
    pairMap q k hk ≫ pullback.snd p q = pullback.snd p' q := by simp [pairMap]

/-- Naturality of the inclusion with fixed right coordinate. -/
lemma toPairLeft_pairMap (k : E' ⟶ E) (hk : k ≫ p = p') (hr : q.app _ r = y) :
    toPairLeft p' q hr ≫ pairMap q k hk = map k hk y ≫ toPairLeft p q hr := by
  apply pullback.hom_ext <;> simp

end fiber

/-- In a homotopy commutative square with two parallel sides weak homotopy
equivalences, the other two sides are weak homotopy equivalences together. -/
theorem Homotopy.isWeakHomotopyEquivalence_iff_of_square {A : SSet.{u}}
    {i : A ⟶ E} {j : R ⟶ B} {f : A ⟶ R} {g : E ⟶ B}
    (H : Homotopy (f ≫ j) (i ≫ g)) (hi : IsWeakHomotopyEquivalence i)
    (hj : IsWeakHomotopyEquivalence j) :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence g := by
  have h₀ := (leftAnodyneExtensions_le_anodyneExtensions _
    (leftAnodyneExtensions_ι₀ A)).isWeakHomotopyEquivalence
  have h₁ := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions_ι₁ A)).isWeakHomotopyEquivalence
  constructor
  · intro hf
    have : IsWeakHomotopyEquivalence (ι₀ ≫ H.h) := H.h₀.symm ▸
      IsWeakHomotopyEquivalence.comp f j
    have := IsWeakHomotopyEquivalence.of_precomp ι₀ H.h
    have : IsWeakHomotopyEquivalence (i ≫ g) := H.h₁ ▸ IsWeakHomotopyEquivalence.comp ι₁ H.h
    exact IsWeakHomotopyEquivalence.of_precomp i g
  · intro hg
    have : IsWeakHomotopyEquivalence (ι₁ ≫ H.h) := H.h₁.symm ▸
      IsWeakHomotopyEquivalence.comp i g
    have := IsWeakHomotopyEquivalence.of_precomp ι₁ H.h
    have : IsWeakHomotopyEquivalence (f ≫ j) := H.h₀ ▸ IsWeakHomotopyEquivalence.comp ι₀ H.h
    exact IsWeakHomotopyEquivalence.of_postcomp f j

end SSet
