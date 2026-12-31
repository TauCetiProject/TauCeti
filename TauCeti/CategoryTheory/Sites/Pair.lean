/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Gluing along a cover by two morphisms

Let `i : U ⟶ X` be a monomorphism and `f : V ⟶ X` a morphism that together generate a covering
sieve. Suppose that two morphisms to `V` with the same composite to `X` agree locally, away from the
places where the composite factors through `i`. Then sections of a sheaf over `U` and over `V` glue
to a unique section over `X` as soon as they agree on every object mapping compatibly to `U` and `V`
(`CategoryTheory.Presieve.IsSheaf.existsUnique_map_eq_of_ofTwoArrows_mem`): no agreement on
`V ×_X V` has to be required.

The condition holds when `f` is a monomorphism too, as for a cover of a scheme by two opens. It also
holds for an open immersion `i` and an étale morphism `f` that is an isomorphism over the complement
of `i`.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Two morphisms of `Over S` generate a covering sieve for `J.over S` if and only if the underlying
morphisms of `C` generate a covering sieve for `J`. -/
theorem GrothendieckTopology.ofTwoArrows_mem_over_iff (J : GrothendieckTopology C) {S : C}
    {U V X : Over S} (f : U ⟶ X) (g : V ⟶ X) :
    Sieve.ofTwoArrows f g ∈ J.over S X ↔ Sieve.ofTwoArrows f.left g.left ∈ J X.left := by
  rw [J.ofArrows_mem_over_iff]
  refine Iff.of_eq (congrArg (· ∈ J X.left) (le_antisymm ?_ ?_)) <;>
    refine Sieve.ofArrows_le_iff.2 ?_ <;> rintro (_ | _)
  exacts [Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right,
    Sieve.ofArrows_mk _ _ WalkingPair.left, Sieve.ofArrows_mk _ _ WalkingPair.right]

/-- **Gluing along a cover by two morphisms.** Let `i : U ⟶ X` be a monomorphism and `f : V ⟶ X` a
morphism that together generate a covering sieve, and suppose that for any two morphisms
`k₁ k₂ : Y ⟶ V` with the same composite to `X`, the object `Y` is covered by morphisms that equalize
`k₁` and `k₂` or whose composite to `X` factors through `i`. Sections of a sheaf over `U` and over
`V` that agree on every object mapping compatibly to both are the restrictions of a unique section
over `X`. -/
theorem Presieve.IsSheaf.existsUnique_map_eq_of_ofTwoArrows_mem {J : GrothendieckTopology C}
    {P : Cᵒᵖ ⥤ Type w} (hP : Presieve.IsSheaf J P) {U V X : C} {i : U ⟶ X} {f : V ⟶ X} [Mono i]
    (hX : Sieve.ofTwoArrows i f ∈ J X)
    (hf : ∀ ⦃Y : C⦄ (k₁ k₂ : Y ⟶ V), k₁ ≫ f = k₂ ≫ f →
      Sieve.equalizer k₁ k₂ ⊔ (Sieve.generate (.singleton i)).pullback (k₁ ≫ f) ∈ J Y)
    (s₁ : P.obj (op U)) (s₂ : P.obj (op V))
    (h : ∀ ⦃Y : C⦄ (k₁ : Y ⟶ U) (k₂ : Y ⟶ V), k₁ ≫ i = k₂ ≫ f → P.map k₁.op s₁ = P.map k₂.op s₂) :
    ∃! t : P.obj (op X), P.map i.op t = s₁ ∧ P.map f.op t = s₂ := by
  have hV ⦃Y : C⦄ (k₁ k₂ : Y ⟶ V) (hk : k₁ ≫ f = k₂ ≫ f) : P.map k₁.op s₂ = P.map k₂.op s₂ := by
    refine (hP.isSeparated _ (hf k₁ k₂ hk)).ext fun A g hg ↦ ?_
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    obtain hg | ⟨_, l, _, ⟨⟩, hl⟩ := (Sieve.union_apply _).1 hg
    · rw [show g ≫ k₁ = g ≫ k₂ from hg]
    · rw [← h l (g ≫ k₁) (by rw [hl, Category.assoc]),
        h l (g ≫ k₂) (by rw [hl, hk, Category.assoc])]
  obtain ⟨t, ht, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 (hP _ hX)) (fun k ↦ WalkingPair.casesOn k s₁ s₂) (by
      rintro (_ | _) (_ | _) Y k₁ k₂ hk
      · exact congrArg (fun k ↦ P.map (Quiver.Hom.op k) s₁) ((cancel_mono i).1 hk)
      · exact h k₁ k₂ hk
      · exact (h k₂ k₁ hk.symm).symm
      · exact hV k₁ k₂ hk)
  exact ⟨t, ⟨ht .left, ht .right⟩, fun t' ht' ↦ huniq t' (by rintro (_ | _); exacts [ht'.1, ht'.2])⟩

end CategoryTheory
