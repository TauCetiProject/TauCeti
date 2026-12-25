/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Colimit stability of morphism properties

Stability under colimits of a fixed shape is preserved by intersections and by
inverse image along a functor preserving those colimits. Intersections also preserve
stability under filtered colimits and under coproducts. These rules allow closure
properties of quasi-isomorphisms to be deduced from those of isomorphisms.

For a property stable under coproducts, `sigmaMap_mem` gives closure under coproduct maps
and `IsInvertedBy.isIso_map_sigmaMap` shows that any functor inverting the property also
inverts these maps. If a property is stable under limits of a fixed shape, its opposite is
stable under colimits of the opposite shape; in particular, stability under products gives
stability of the opposite property under coproducts. For a property stable under cobase change,
`colimMap_mem_of_isIso_of_ne` treats a map of discrete diagrams with only one component that is not
an isomorphism.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

universe w w'

/-- A coproduct of morphisms of `W` belongs to `W`, if `W` is stable under these coproducts. -/
theorem sigmaMap_mem {C : Type*} [Category* C] (W : MorphismProperty C) {J : Type*}
    [W.IsStableUnderCoproductsOfShape J] {X Y : J → C}
    [HasCoproduct X] [HasCoproduct Y]
    {f : ∀ j, X j ⟶ Y j} (hf : ∀ j, W (f j)) : W (Limits.Sigma.map f) :=
  MorphismProperty.colimMap _ fun j ↦ hf j.as

/-- A functor inverting `W` also inverts coproducts of morphisms of `W`. -/
theorem IsInvertedBy.isIso_map_sigmaMap {C D : Type*} [Category* C] [Category* D]
    {W : MorphismProperty C} {L : C ⥤ D} {J : Type*} [W.IsStableUnderCoproductsOfShape J]
    (hL : W.IsInvertedBy L) {X Y : J → C}
    [HasCoproduct X] [HasCoproduct Y]
    {f : ∀ j, X j ⟶ Y j} (hf : ∀ j, W (f j)) :
    IsIso (L.map (Limits.Sigma.map f)) :=
  hL _ (W.sigmaMap_mem hf)

/-- If `W` is stable under limits of shape `J'`, and `J'` is equivalent to `Jᵒᵖ`, then `W.op` is
stable under colimits of shape `J`. -/
theorem IsStableUnderLimitsOfShape.op_of_equivalence {C : Type*} [Category* C]
    (W : MorphismProperty C) {J J' : Type*} [Category* J] [Category* J'] (e : J' ≌ Jᵒᵖ)
    [W.IsStableUnderLimitsOfShape J'] : W.op.IsStableUnderColimitsOfShape J where
  condition _ _ s t hs ht f hf φ hφ :=
    IsStableUnderLimitsOfShape.condition (W := W) _ _
      ((coneLeftOpOfCocone t).whisker e.functor) ((coneLeftOpOfCocone s).whisker e.functor)
      ((isLimitConeLeftOpOfCocone _ ht).whiskerEquivalence e)
      ((isLimitConeLeftOpOfCocone _ hs).whiskerEquivalence e)
      (Functor.whiskerLeft e.functor (NatTrans.leftOp f)) (fun j ↦ hf (e.functor.obj j).unop)
      φ.unop (fun j ↦ congrArg Quiver.Hom.unop (hφ (e.functor.obj j).unop))

/-- If `W` is stable under products indexed by `J`, then `W.op` is stable under coproducts
indexed by `J`. -/
instance IsStableUnderProductsOfShape.op {C : Type*} [Category* C] (W : MorphismProperty C)
    (J : Type*) [W.IsStableUnderProductsOfShape J] : W.op.IsStableUnderCoproductsOfShape J :=
  IsStableUnderLimitsOfShape.op_of_equivalence W (Discrete.opposite J).symm

/-- If one component of a natural transformation between discrete diagrams with colimits
satisfies `K`, and every other component is an isomorphism, then the induced map on colimits
satisfies `K`, provided `K` is stable under cobase change. -/
lemma colimMap_mem_of_isIso_of_ne {C : Type*} [Category* C] (K : MorphismProperty C)
    [K.IsStableUnderCobaseChange] {α : Type*} {X Y : Discrete α ⥤ C} [HasColimit X]
    [HasColimit Y] (τ : X ⟶ Y) (i : α) (hi : K (τ.app ⟨i⟩)) (h : ∀ k, k ≠ i → IsIso (τ.app ⟨k⟩)) :
    K (colimMap τ) := by
  classical
  have sq : IsPushout (colimit.ι X ⟨i⟩) (τ.app ⟨i⟩) (colimMap τ)
      (colimit.ι Y ⟨i⟩) := by
    refine ⟨⟨by simp⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ colimit.desc Y ⟨s.pt, Discrete.natTrans fun ⟨k⟩ ↦
        if hk : k = i then Y.map (eqToHom (by rw [hk])) ≫ s.inr
        else
          have := h k hk
          inv (τ.app ⟨k⟩) ≫ colimit.ι X ⟨k⟩ ≫ s.inl⟩) ?_ ?_ ?_⟩⟩
    · intro s
      ext ⟨k⟩
      by_cases hk : k = i
      · subst hk
        simp [s.condition]
      · simp [hk]
    · intro s
      simp
    · intro s m h₁ h₂
      ext ⟨k⟩
      by_cases hk : k = i
      · subst hk
        simp [h₂]
      · have := h k hk
        simp [hk, ← h₁]
  exact K.of_isPushout sq hi

variable {C D : Type*} [Category* C] [Category* D] {J : Type*} [Category* J]

/-- The intersection of two properties stable under colimits of shape `J` is stable
under those colimits. -/
instance IsStableUnderColimitsOfShape.inf {P Q : MorphismProperty C}
    [P.IsStableUnderColimitsOfShape J] [Q.IsStableUnderColimitsOfShape J] :
    (P ⊓ Q).IsStableUnderColimitsOfShape J where
  condition F G s t hs ht f hf φ hφ :=
    ⟨IsStableUnderColimitsOfShape.condition F G s t hs ht f (fun j ↦ (hf j).1) φ hφ,
      IsStableUnderColimitsOfShape.condition F G s t hs ht f (fun j ↦ (hf j).2) φ hφ⟩

/-- The intersection of two properties stable under filtered colimits is stable
under filtered colimits. -/
instance IsStableUnderFilteredColimits.inf {P Q : MorphismProperty C}
    [P.IsStableUnderFilteredColimits.{w, w'}] [Q.IsStableUnderFilteredColimits.{w, w'}] :
    (P ⊓ Q).IsStableUnderFilteredColimits.{w, w'} where
  isStableUnderColimitsOfShape J _ _ := by infer_instance

/-- The intersection of two properties stable under coproducts is stable under coproducts. -/
instance IsStableUnderCoproducts.inf {P Q : MorphismProperty C}
    [P.IsStableUnderCoproducts.{w}] [Q.IsStableUnderCoproducts.{w}] :
    (P ⊓ Q).IsStableUnderCoproducts.{w} where

/-- Inverse image along a colimit-preserving functor preserves stability under
colimits of the same shape. -/
instance IsStableUnderColimitsOfShape.inverseImage (P : MorphismProperty D) (H : C ⥤ D)
    [PreservesColimitsOfShape J H] [P.IsStableUnderColimitsOfShape J] :
    (P.inverseImage H).IsStableUnderColimitsOfShape J where
  condition F G s t hs ht f hf φ hφ :=
    IsStableUnderColimitsOfShape.condition
      (W := P) (F ⋙ H) (G ⋙ H) (H.mapCocone s) (H.mapCocone t)
      (isColimitOfPreserves H hs) (isColimitOfPreserves H ht)
      (Functor.whiskerRight f H) hf (H.map φ)
      (fun j ↦ by simpa using congrArg H.map (hφ j))

end CategoryTheory.MorphismProperty
