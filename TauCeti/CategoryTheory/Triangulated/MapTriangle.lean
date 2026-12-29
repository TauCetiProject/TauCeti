/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Natural transformations and triangles

Let `F₁` and `F₂` be functors which commute with the shifts by `ℤ`. A natural
transformation `τ : F₁ ⟶ F₂` compatible with the shifts gives a morphism of triangles
`F₁(T) ⟶ F₂(T)` for every triangle `T`, naturally in `T`
(`CategoryTheory.NatTrans.mapTriangle`). For an isomorphism `τ` this is Mathlib's
`CategoryTheory.Functor.mapTriangleIso`.
-/

public section

namespace CategoryTheory.NatTrans

open Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {F₁ F₂ F₃ : C ⥤ D} [F₁.CommShift ℤ] [F₂.CommShift ℤ] [F₃.CommShift ℤ]

/-- The natural transformation `F₁.mapTriangle ⟶ F₂.mapTriangle` induced by a natural transformation
`F₁ ⟶ F₂` which is compatible with the shifts. -/
@[expose, simps]
def mapTriangle (τ : F₁ ⟶ F₂) [NatTrans.CommShift τ ℤ] : F₁.mapTriangle ⟶ F₂.mapTriangle where
  app T :=
    { hom₁ := τ.app T.obj₁
      hom₂ := τ.app T.obj₂
      hom₃ := τ.app T.obj₃
      comm₃ := by simp [NatTrans.shift_app_comm] }

@[simp]
lemma mapTriangle_id : mapTriangle (𝟙 F₁) = 𝟙 F₁.mapTriangle := by
  cat_disch

@[reassoc]
lemma mapTriangle_comp (τ : F₁ ⟶ F₂) (σ : F₂ ⟶ F₃) [NatTrans.CommShift τ ℤ]
    [NatTrans.CommShift σ ℤ] : mapTriangle (τ ≫ σ) = mapTriangle τ ≫ mapTriangle σ := by
  cat_disch

/-- The isomorphism `Functor.mapTriangleIso` is given by `NatTrans.mapTriangle`. -/
lemma _root_.CategoryTheory.Functor.mapTriangleIso_hom (e : F₁ ≅ F₂) [NatTrans.CommShift e.hom ℤ] :
    (Functor.mapTriangleIso e).hom = mapTriangle e.hom := by
  cat_disch

end CategoryTheory.NatTrans
