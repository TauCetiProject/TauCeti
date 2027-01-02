/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Retracts and weak homotopy equivalences

Testing against a Kan complex sends retracts of arrows to retracts of functions. Thus weak
homotopy equivalences are closed under retracts. In particular, to check that base change of a
map along a projection is a weak homotopy equivalence, it suffices to check this after replacing
the projection by one of which it is a retract.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalClosed

universe u

namespace SSet

instance : weakHomotopyEquivalences.{u}.IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := by
    rw [weakHomotopyEquivalences_iff] at hg ⊢
    refine ⟨fun V _ ↦ ?_⟩
    let F : SSet.{u}ᵒᵖ ⥤ Type u := internalHom.flip.obj V ⋙ π₀Functor
    exact (isIso_iff_bijective (F.map f.op)).1
      (of_retract (P := isomorphisms _) (RetractArrow.map (RetractArrow.op h) F)
        ((isIso_iff_bijective (F.map g.op)).2
          (IsWeakHomotopyEquivalence.bijective_mapπ₀_pre_app (f := g) V)))

variable {A A' B E X : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B}

/-- If a map over `B` becomes a weak homotopy equivalence after base change along `ρ`,
it also does so after base change along any retract of `ρ` over `B`. -/
lemma isWeakHomotopyEquivalence_pullback_map_of_retract
    {ρ : E ⟶ B} {π : X ⟶ B} (r : E ⟶ X) [IsSplitEpi r]
    (hr : r ≫ π = ρ) (a : A' ⟶ A) (h : a ≫ i = i')
    (hw : IsWeakHomotopyEquivalence
      (pullback.map i' ρ i ρ a (𝟙 E) (𝟙 B) (by simp [h]) (by simp))) :
    IsWeakHomotopyEquivalence
      (pullback.map i' π i π a (𝟙 X) (𝟙 B) (by simp [h]) (by simp)) := by
  have hs : section_ r ≫ ρ = π := by rw [← hr, IsSplitEpi.id_assoc]
  let s {K : SSet.{u}} (p : K ⟶ B) :=
    pullback.map p π p ρ (𝟙 K) (section_ r) (𝟙 B) (by simp) (by simp [hs])
  let t {K : SSet.{u}} (p : K ⟶ B) :=
    pullback.map p ρ p π (𝟙 K) r (𝟙 B) (by simp) (by simp [hr])
  have st {K : SSet.{u}} (p : K ⟶ B) : s p ≫ t p = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [s, t]
  rw [← weakHomotopyEquivalences_iff] at hw ⊢
  refine of_retract ?_ hw
  exact {
    i := Arrow.homMk (s i') (s i) (by apply pullback.hom_ext <;> simp [s])
    r := Arrow.homMk (t i') (t i) (by apply pullback.hom_ext <;> simp [t])
    retract := by ext <;> simp [st] }

end SSet
