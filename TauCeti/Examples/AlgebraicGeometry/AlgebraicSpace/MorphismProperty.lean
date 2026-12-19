/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.AlgebraicSpace.MorphismProperty
import TauCeti.Examples.AlgebraicGeometry.Sites.Etale.MorphismProperty

/-!
# Examples for étale-local properties of morphisms of algebraic spaces

The identity of an algebraic space is étale, and a morphism of schemes is smooth as a morphism of
algebraic spaces exactly when it is smooth. Closed immersions show that the hypotheses of
`Spaces.EtaleLocal.iff_forall_square` cannot be dropped: over the identity of the affine line
`𝔸¹_ℤ`, the square with the identity on top has a closed immersion on top, and the square with
the fold `𝔸¹ ⨿ 𝔸¹ ⟶ 𝔸¹` on top has none. And the fold itself has `EtaleLocal @IsClosedImmersion`,
through the square with the identity of `𝔸¹ ⨿ 𝔸¹` on top over the étale fold, while it is not a
closed immersion, so `EtaleLocal @IsClosedImmersion` is not the property of being a closed
immersion.
-/

open CategoryTheory Limits AlgebraicGeometry MorphismProperty TauCeti.AlgebraicGeometry Spaces

universe u

-- The identity of every algebraic space is étale. Instance search does not recover the parent
-- `ContainsIdentities` of the `IsMultiplicative` instance of étale morphisms, so the instance
-- `EtaleLocal.containsIdentities` is named.
example (F : AlgSpace.{u}) : EtaleLocal @Etale (𝟙 F) :=
  have : ContainsIdentities @Etale.{u} := IsMultiplicative.toContainsIdentities
  (EtaleLocal.containsIdentities @Etale).id_mem F

-- A morphism of schemes is smooth as a morphism of algebraic spaces iff it is smooth.
example {X Y : Scheme.{u}} (f : X ⟶ Y) :
    EtaleLocal @Smooth (AlgSpace.ofScheme.map f) ↔ Smooth f :=
  EtaleLocal.ofScheme_iff f

-- Smooth morphisms of algebraic spaces are stable under composition, with the hypotheses on
-- étale morphisms supplied by the locality of smoothness, and under base change.
example {F G H : AlgSpace.{u}} {f : F ⟶ G} {g : G ⟶ H} (hf : EtaleLocal @Smooth f)
    (hg : EtaleLocal @Smooth g) : EtaleLocal @Smooth (f ≫ g) :=
  have := respectsLeft_etale_of_isLocalAtSource (P := @Smooth.{u})
  have := isStableUnderBaseChangeAgainst_etale_of_isLocalAtTarget (P := @Smooth.{u})
  hf.comp hg

example {F G H : AlgSpace.{u}} {f : F ⟶ H} (hf : EtaleLocal @Smooth f) (g : G ⟶ H) :
    EtaleLocal @Smooth (pullback.snd f g) :=
  hf.baseChange g

-- Over the identity of the affine line `𝔸¹_ℤ = Spec ℤ[t]`, one square has a closed immersion on
-- top, and another square, with the étale atlas given by the fold `𝔸¹ ⨿ 𝔸¹ ⟶ 𝔸¹` on the left and
-- the identity on the right, has the fold on top, which is no closed immersion: the condition of
-- `EtaleLocal @IsClosedImmersion` depends on the square.
example :
    EtaleLocal @IsClosedImmersion (AlgSpace.ofScheme.map (𝟙 (Spec (.of (Polynomial ℤ))))) ∧
      ¬ ∀ ⦃U V : Scheme⦄ (a : yoneda.obj U ⟶ yoneda.obj (Spec (.of (Polynomial ℤ))))
        (b : yoneda.obj V ⟶ yoneda.obj (Spec (.of (Polynomial ℤ)))) (h : U ⟶ V),
          presheaf @Etale a → presheaf @Etale b →
            a ≫ (AlgSpace.ofScheme.map (𝟙 (Spec (.of (Polynomial ℤ))))).hom = yoneda.map h ≫ b →
              IsClosedImmersion h := by
  obtain ⟨_, _, _, hfold⟩ := etale_surjective_commSq_coprodDesc_id (Spec (.of (Polynomial ℤ)))
  refine ⟨EtaleLocal.ofScheme (inferInstanceAs (IsClosedImmersion (𝟙 _))), fun H ↦ hfold ?_⟩
  exact H (yoneda.map _) (𝟙 _) _ (relative_map ‹_›) (EtaleAtlas.of_isIso (𝟙 _)).etale
    (Category.comp_id _)

-- The fold `𝔸¹ ⨿ 𝔸¹ ⟶ 𝔸¹` has `EtaleLocal @IsClosedImmersion`, through the square with the
-- identity of `𝔸¹ ⨿ 𝔸¹` on top over the étale fold, but it is not a closed immersion.
example :
    EtaleLocal @IsClosedImmersion (AlgSpace.ofScheme.map
        (coprod.desc (𝟙 (Spec (.of (Polynomial ℤ)))) (𝟙 (Spec (.of (Polynomial ℤ)))))) ∧
      ¬ IsClosedImmersion
        (coprod.desc (𝟙 (Spec (.of (Polynomial ℤ)))) (𝟙 (Spec (.of (Polynomial ℤ))))) := by
  obtain ⟨_, _, _, hfold⟩ := etale_surjective_commSq_coprodDesc_id (Spec (.of (Polynomial ℤ)))
  refine ⟨EtaleLocal.of_commSq (h := 𝟙 _) (.of_isIso (𝟙 _)) (relative_map ‹_›) ?_
    (inferInstanceAs (IsClosedImmersion (𝟙 _))), hfold⟩
  -- The two sides differ only in how the type of the identity is written: `yoneda.obj` or
  -- `(AlgSpace.ofScheme.obj _).obj`, which agree by `AlgSpace.ofScheme_obj_obj`.
  rw [CategoryTheory.Functor.map_id, AlgSpace.ofScheme_map_hom]
  rfl
