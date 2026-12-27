/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Twisted pullback from a projection formula

For an adjunction `L ⊣ R` and a pullback `P`, the trace on the tensor unit gives a map
from the pushforward of `R (𝟙_ C) ⊗ P X` to `X`. Its adjoint is the twisted pullback
transformation of DiamondSixOperations S3.4, at the level of monoidal categories.
See Scholze, *Étale cohomology of diamonds*, Proposition 23.4(i), p. 141.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {L : D ⥤ C} {R : C ⥤ D} (a : L ⊣ R) (P : C ⥤ D)
  (e : (𝟭 D).prod P ⋙ tensor D ⋙ L ≅ L.prod (𝟭 C) ⋙ tensor C)

/-- Tensor the pullback on the left by the exceptional pullback of the unit. -/
@[expose] def twistedPullbackSource (R P : C ⥤ D) : C ⥤ D where
  obj X := R.obj (𝟙_ C) ⊗ P.obj X
  map f := R.obj (𝟙_ C) ◁ P.map f
  map_id X := by simp
  map_comp f g := by simp

/-- Apply the projection formula and then the trace on the unit. -/
def twistedPullbackTrace (X : C) :
    L.obj ((twistedPullbackSource R P).obj X) ⟶ X :=
  (e.app (R.obj (𝟙_ C), X)).hom ≫ (a.counit.app (𝟙_ C) ▷ X) ≫ (λ_ X).hom

/-- The adjoint of the trace composite is natural in the coefficient object. -/
def twistedPullback : twistedPullbackSource R P ⟶ R where
  app X := a.homEquiv _ _ (a.twistedPullbackTrace P e X)
  naturality {X Y} f := by
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
    apply congrArg
    have h := e.hom.naturality (X := (R.obj (𝟙_ C), X)) (Y := (R.obj (𝟙_ C), Y))
      (𝟙 (R.obj (𝟙_ C)), f)
    simp only [Functor.comp_map, Functor.prod_map, Functor.id_map, tensor_map,
      Functor.map_id, id_tensorHom, Functor.comp_obj, Functor.prod_obj, Functor.id_obj] at h
    simp only [twistedPullbackSource, twistedPullbackTrace, Iso.app_hom,
      Category.assoc, ← leftUnitor_naturality]
    rw [reassoc_of% h, whisker_exchange_assoc]
    rfl

/-- The trace equation characterizes the twisted pullback component. -/
lemma twistedPullback_eq_iff (X : C) (g : (twistedPullbackSource R P).obj X ⟶ R.obj X) :
    g = (a.twistedPullback P e).app X ↔
      L.map g ≫ a.counit.app X = a.twistedPullbackTrace P e X := by
  change g = a.homEquiv _ _ (a.twistedPullbackTrace P e X) ↔ _
  rw [← Equiv.symm_apply_eq]
  rfl

/-- For identity functors with the identity projection formula, the component is the
left unitor. -/
lemma twistedPullback_id (X : C) :
    ((Adjunction.id (C := C)).twistedPullback (𝟭 C) (Iso.refl _)).app X =
      (λ_ X).hom := by
  exact ((twistedPullback_eq_iff (Adjunction.id (C := C)) (𝟭 C) (Iso.refl _) X
    (λ_ X).hom).mpr (by
      change (λ_ X).hom ≫ 𝟙 X = 𝟙 _ ≫ (𝟙 (𝟙_ C) ▷ X) ≫ (λ_ X).hom
      simp)).symm

end CategoryTheory.Adjunction
