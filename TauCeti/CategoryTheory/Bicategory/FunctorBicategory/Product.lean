/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Product
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

/-! # Products as a pseudofunctor on bicategories of pseudofunctors

The canonical product acts on objects, strong transformations and modifications.
The complete product identity/composition equalities supply its invertible
comparisons; all five remaining two-cell coherence fields are componentwise.

Evaluation at a pair of objects commutes with this operation as an equality
of whole pseudofunctors, including identity and composition comparisons.
This allows a weak binary tensor to act on coherent families of
pseudofunctors, strong transformations and modifications.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University
  Press (2021), for bicategories of pseudofunctors.
* Christopher Schommer-Pries, *The Classification of Two-Dimensional Extended
  Topological Field Theories*, arXiv:1112.1000v2, Definitions 2.3 and 2.26,
  for the monoidal and semistrict structures motivating the tensor application.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped StrongTrans

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄


attribute [-instance] CategoryTheory.uniformProd Bicategory.uniformProd in
/-- Product on the canonical bicategories of pseudofunctors and modifications. -/
@[expose]
def prodOnPseudofunctors (A : Type u₁) (B : Type u₂) (C : Type u₃) (D : Type u₄)
    [Bicategory.{w₁, v₁} A] [Bicategory.{w₂, v₂} B]
    [Bicategory.{w₃, v₃} C] [Bicategory.{w₄, v₄} D] :
    ((A ⥤ᵖ C) × (B ⥤ᵖ D)) ⥤ᵖ ((A × B) ⥤ᵖ (C × D)) where
  obj F := F.1.prod F.2
  map η := StrongTrans.prod η.1 η.2
  map₂ m := StrongTrans.prod₂ m.1 m.2
  map₂_id η := StrongTrans.prod₂_id η.1 η.2
  map₂_comp m n := StrongTrans.prod₂_comp m.1 n.1 m.2 n.2
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intro _ _ _ η _ _ m
    exact (StrongTrans.prod₂_whiskerLeft η.1 η.2 m.1 m.2).trans
      ((id ((A × B) ⥤ᵖ (C × D))).map₂_whisker_left _ _)
  map₂_whisker_right := by
    intro _ _ _ _ _ m η
    exact (StrongTrans.prod₂_whiskerRight m.1 m.2 η.1 η.2).trans
      ((id ((A × B) ⥤ᵖ (C × D))).map₂_whisker_right _ _)
  map₂_associator := by
    intro _ _ _ _ η θ ι
    exact (StrongTrans.prod₂_associator_hom η.1 θ.1 ι.1 η.2 θ.2 ι.2).trans
      ((id ((A × B) ⥤ᵖ (C × D))).map₂_associator _ _ _)
  map₂_left_unitor := by
    intro _ _ η
    exact (StrongTrans.prod₂_leftUnitor_hom η.1 η.2).trans
      ((id ((A × B) ⥤ᵖ (C × D))).map₂_left_unitor _)
  map₂_right_unitor := by
    intro _ _ η
    exact (StrongTrans.prod₂_rightUnitor_hom η.1 η.2).trans
      ((id ((A × B) ⥤ᵖ (C × D))).map₂_right_unitor _)

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Bicategory.{w₁, v₁} A] [Bicategory.{w₂, v₂} B]
  [Bicategory.{w₃, v₃} C] [Bicategory.{w₄, v₄} D]

/-- The object map is the complete canonical product pseudofunctor. -/
@[simp]
theorem prodOnPseudofunctors_obj (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) :
    (prodOnPseudofunctors A B C D).obj (F, G) = F.prod G := rfl

/-- Mapped transformation components are the original pair. -/
@[simp]
theorem prodOnPseudofunctors_map_app {F G : (A ⥤ᵖ C) × (B ⥤ᵖ D)}
    (η : F ⟶ G) (a : A × B) :
    ((prodOnPseudofunctors A B C D).map η).app a =
      (η.1.app a.1, η.2.app a.2) := rfl

/-- Mapped modification components are the original pair. -/
@[simp]
theorem prodOnPseudofunctors_map₂_as_app {F G : (A ⥤ᵖ C) × (B ⥤ᵖ D)}
    {η θ : F ⟶ G} (m : η ⟶ θ) (a : A × B) :
    ((prodOnPseudofunctors A B C D).map₂ m).as.app a =
      (m.1.as.app a.1, m.2.as.app a.2) := rfl

attribute [-instance] CategoryTheory.uniformProd Bicategory.uniformProd in
/-- Evaluation of the product retains the full pseudofunctor structure. -/
theorem prodOnPseudofunctors_comp_eval (a : A) (b : B) :
    (prodOnPseudofunctors A B C D).comp
      (TauCeti.CategoryTheory.Pseudofunctor.eval (C × D) (a, b)) =
    (TauCeti.CategoryTheory.Pseudofunctor.eval C a).prod
      (TauCeti.CategoryTheory.Pseudofunctor.eval D b) := by
  -- The local functors agree; the composite comparisons still contain two identities.
  change Pseudofunctor.mk _ _ _ _ _ _ _ _ = Pseudofunctor.mk _ _ _ _ _ _ _ _
  congr 1
  · funext F
    apply Iso.ext
    change (𝟙 (𝟙 (F.1.obj a), 𝟙 (F.2.obj b)) ≫ 𝟙 _) = 𝟙 _
    simp
  · funext F G H η θ
    apply Iso.ext
    change (𝟙 (η.1.app a ≫ θ.1.app a, η.2.app b ≫ θ.2.app b) ≫ 𝟙 _) = 𝟙 _
    simp

/-- Evaluation maps the genuine product modification to its pair of components. -/
theorem eval_product_map₂ {F G : (A ⥤ᵖ C) × (B ⥤ᵖ D)}
    {η θ : F ⟶ G} (m : η ⟶ θ) (a : A) (b : B) :
    (TauCeti.CategoryTheory.Pseudofunctor.eval (C × D) (a, b)).map₂
      ((prodOnPseudofunctors A B C D).map₂ m) =
    (m.1.as.app a, m.2.as.app b) := rfl

end CategoryTheory.Pseudofunctor
