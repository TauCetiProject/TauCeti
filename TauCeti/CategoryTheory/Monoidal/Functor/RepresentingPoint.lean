/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The extension of a monoidal functor along a functor with a representing point

Let `K : A ⥤ D` be a monoidal functor, and let `d : 𝟙 ⟶ K(C)` be a point such that each morphism
`K(V) ⟶ K(U)` comes from exactly one morphism `V ⊗ C ⟶ U`. For example, `K` is the restriction of
representations to a normal subgroup with finite quotient `Q`, and `C` is the regular representation
of `Q`. Let `F : A ⥤ E` be another monoidal functor. Each point `c : 𝟙 ⟶ F(C)` gives a family of
maps from the morphisms `K(V) ⟶ K(U)` to the morphisms `F(V) ⟶ F(U)`: insert the point `c` and apply
`F` to the morphism `V ⊗ C ⟶ U`. For an arbitrary point `c` this family need not extend `F`.

If both points are group-like, that is, compatible with a counit `C ⟶ 𝟙` and a comultiplication
`C ⟶ C ⊗ C`, the family agrees with `F` on the morphisms `K(j)` and respects identities and
composition. The family always respects the tensor product with an object on the left. If both
points are also compatible with the braiding, it respects the tensor product with an object on the
right.
Each extension of `F` that respects composition and the tensor product on the left and that sends
`d` to `c` is this family. The docstrings below call the family the extension of `F`.

## Main definitions

* `CategoryTheory.Functor.tensorPoint`: the insertion of a point, as a morphism `F(V) ⟶ F(V ⊗ C)`.
* `CategoryTheory.Functor.IsGroupLikePoint`: a point that is compatible with a counit and a
  comultiplication.
* `CategoryTheory.Functor.IsCentralPoint`: a group-like point that is compatible with the braiding.
* `CategoryTheory.Functor.IsRepresentingPoint`: a point that represents the morphisms between the
  values of a functor.
* `CategoryTheory.Functor.IsRepresentingPoint.extend` and
  `CategoryTheory.Functor.IsRepresentingPoint.extendLinearMap`: the family of maps, and its maps as
  linear maps.

## Main results

* `CategoryTheory.Functor.IsRepresentingPoint.eq_extend`: the extension is unique.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v₀ v₁ v₂ u₀ u₁ u₂

namespace CategoryTheory.Functor

section TensorPoint

variable {A : Type u₀} [Category.{v₀} A] [MonoidalCategory A]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (F : A ⥤ E)

section Lax

variable [F.LaxMonoidal]

/-- A morphism `c : 𝟙 ⟶ F(C)` gives the morphism `F(V) ⟶ F(V ⊗ C)` that inserts `c` on the
right. -/
def tensorPoint (V : A) {C : A} (c : 𝟙_ E ⟶ F.obj C) : F.obj V ⟶ F.obj (V ⊗ C) :=
  (ρ_ _).inv ≫ F.obj V ◁ c ≫ μ F V C

/-- The insertion of a point is the right unitor, the point and the tensor map of the functor. -/
theorem tensorPoint_def (V : A) {C : A} (c : 𝟙_ E ⟶ F.obj C) :
    F.tensorPoint V c = (ρ_ _).inv ≫ F.obj V ◁ c ≫ μ F V C :=
  (rfl)

variable {F} {V U Z C C' : A}

/-- The insertion of a point is natural in the second factor. -/
theorem tensorPoint_comp_map_whiskerLeft (c : 𝟙_ E ⟶ F.obj C) (f : C ⟶ C') :
    F.tensorPoint V c ≫ F.map (V ◁ f) = F.tensorPoint V (c ≫ F.map f) := by
  simp only [tensorPoint, Category.assoc, MonoidalCategory.whiskerLeft_comp, μ_natural_right]

/-- The insertion of a point is natural in the first factor. -/
theorem tensorPoint_comp_map_whiskerRight (c : 𝟙_ E ⟶ F.obj C) (j : V ⟶ U) :
    F.tensorPoint V c ≫ F.map (j ▷ C) = F.map j ≫ F.tensorPoint U c := by
  simp only [tensorPoint, Category.assoc]
  rw [← μ_natural_left, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The insertion of the unit map is the image under `F` of the inverse right unitor of `V`. -/
theorem tensorPoint_ε (V : A) : F.tensorPoint V (ε F) = F.map (ρ_ V).inv :=
  Functor.LaxMonoidal.right_unitality_inv F V

/-- The insertion of two points is the insertion of their tensor product. -/
theorem tensorPoint_comp_tensorPoint (c : 𝟙_ E ⟶ F.obj C) (c' : 𝟙_ E ⟶ F.obj C') :
    F.tensorPoint V c ≫ F.tensorPoint (V ⊗ C) c' ≫ F.map (α_ V C C').hom =
      F.tensorPoint V ((λ_ _).inv ≫ (c ⊗ₘ c') ≫ μ F C C') := by
  have h1 : μ F V C ≫ (ρ_ _).inv ≫ F.obj (V ⊗ C) ◁ c' =
      (ρ_ _).inv ≫ (F.obj V ⊗ F.obj C) ◁ c' ≫ μ F V C ▷ F.obj C' := by
    rw [rightUnitor_inv_naturality_assoc, whisker_exchange]
  have h2 : (F.obj V ◁ c) ≫ (ρ_ _).inv ≫ (F.obj V ⊗ F.obj C) ◁ c' ≫ (α_ _ _ _).hom =
      F.obj V ◁ ((λ_ _).inv ≫ (c ⊗ₘ c')) := by
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  simp only [tensorPoint, Category.assoc]
  rw [reassoc_of% h1, Functor.LaxMonoidal.associativity, reassoc_of% h2]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

private theorem μ_comp_tensorPoint (c : 𝟙_ E ⟶ F.obj C) : μ F Z U ≫ F.tensorPoint (Z ⊗ U) c =
    (ρ_ _).inv ≫ (F.obj Z ⊗ F.obj U) ◁ c ≫ μ F Z U ▷ F.obj C ≫ μ F (Z ⊗ U) C := by
  rw [tensorPoint, rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

/-- The insertion of a point respects the tensor product with an object on the left. -/
theorem whiskerLeft_tensorPoint (c : 𝟙_ E ⟶ F.obj C) :
    F.obj Z ◁ F.tensorPoint U c ≫ μ F Z (U ⊗ C) ≫ F.map (α_ Z U C).inv =
      μ F Z U ≫ F.tensorPoint (Z ⊗ U) c := by
  have h4 : F.obj Z ◁ ((ρ_ (F.obj U)).inv ≫ F.obj U ◁ c) ≫ (α_ _ _ _).inv =
      (ρ_ _).inv ≫ (F.obj Z ⊗ F.obj U) ◁ c := by monoidal
  rw [μ_comp_tensorPoint, tensorPoint, ← Category.assoc (ρ_ (F.obj U)).inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.associativity_inv,
    reassoc_of% h4]

/-- The insertion of a point respects the tensor product with an object on the right, if the
morphism `s` exchanges the point with this object. -/
theorem tensorPoint_whiskerRight (c : 𝟙_ E ⟶ F.obj C) (s : C ⊗ Z ⟶ Z ⊗ C)
    (hs : (λ_ (F.obj Z)).inv ≫ c ▷ F.obj Z ≫ μ F C Z ≫ F.map s = F.tensorPoint Z c) :
    F.tensorPoint U c ▷ F.obj Z ≫ μ F (U ⊗ C) Z ≫
      F.map ((α_ U C Z).hom ≫ U ◁ s ≫ (α_ U Z C).inv) = μ F U Z ≫ F.tensorPoint (U ⊗ Z) c := by
  have h2 : μ F U Z ▷ F.obj C ≫ μ F (U ⊗ Z) C =
      (α_ _ _ _).hom ≫ F.obj U ◁ μ F Z C ≫ μ F U (Z ⊗ C) ≫ F.map (α_ U Z C).inv := by
    rw [Functor.LaxMonoidal.associativity_inv, Iso.hom_inv_id_assoc]
  have h4 : ((ρ_ (F.obj U)).inv ≫ F.obj U ◁ c) ▷ F.obj Z ≫ (α_ _ _ _).hom =
      F.obj U ◁ ((λ_ _).inv ≫ c ▷ F.obj Z) := by monoidal
  have h5 : (ρ_ (F.obj U ⊗ F.obj Z)).inv ≫ (F.obj U ⊗ F.obj Z) ◁ c ≫ (α_ _ _ _).hom =
      F.obj U ◁ ((ρ_ _).inv ≫ F.obj Z ◁ c) := by monoidal
  calc
    _ = ((ρ_ (F.obj U)).inv ≫ F.obj U ◁ c) ▷ F.obj Z ≫
        (μ F U C ▷ F.obj Z ≫ μ F (U ⊗ C) Z ≫ F.map (α_ U C Z).hom) ≫
          F.map (U ◁ s) ≫ F.map (α_ U Z C).inv := by
      simp only [tensorPoint, comp_whiskerRight, F.map_comp, Category.assoc]
    _ = (((ρ_ (F.obj U)).inv ≫ F.obj U ◁ c) ▷ F.obj Z ≫ (α_ _ _ _).hom) ≫ F.obj U ◁ μ F C Z ≫
        (μ F U (C ⊗ Z) ≫ F.map (U ◁ s)) ≫ F.map (α_ U Z C).inv := by
      simp only [Functor.LaxMonoidal.associativity, Category.assoc]
    _ = F.obj U ◁ ((λ_ (F.obj Z)).inv ≫ c ▷ F.obj Z ≫ μ F C Z ≫ F.map s) ≫
        μ F U (Z ⊗ C) ≫ F.map (α_ U Z C).inv := by
      rw [h4, ← μ_natural_right]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = F.obj U ◁ ((ρ_ _).inv ≫ F.obj Z ◁ c) ≫ F.obj U ◁ μ F Z C ≫
        μ F U (Z ⊗ C) ≫ F.map (α_ U Z C).inv := by
      rw [hs]
      simp only [tensorPoint, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [← h5, μ_comp_tensorPoint, h2]
      simp only [Category.assoc]

/-- The composite of the insertion of a point and a morphism `V ⊗ C ⟶ U` respects the tensor
product with an object on the left. -/
theorem whiskerLeft_tensorPoint_map (c : 𝟙_ E ⟶ F.obj C) (Z : A) (b : V ⊗ C ⟶ U) :
    μ F Z V ≫ F.tensorPoint (Z ⊗ V) c ≫ F.map ((α_ Z V C).hom ≫ Z ◁ b) =
      F.obj Z ◁ (F.tensorPoint V c ≫ F.map b) ≫ μ F Z U := by
  rw [← reassoc_of% (whiskerLeft_tensorPoint (Z := Z) (U := V) c), ← F.map_comp,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right]

end Lax

variable {F} [F.Monoidal] {V C : A}

variable (F V) in
/-- The insertion of a point is the tensor product with its value on the unit object. -/
theorem tensorPoint_eq (c : 𝟙_ E ⟶ F.obj C) : F.tensorPoint V c =
    F.map (ρ_ V).inv ≫ δ F V (𝟙_ A) ≫ F.obj V ◁ (η F ≫ c) ≫ μ F V C := by
  rw [tensorPoint, ← tensorPoint_ε, tensorPoint]
  simp only [Category.assoc, μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ε_η_assoc]

/-- The insertion of a point into the unit object is the point. -/
theorem tensorPoint_comp_map_leftUnitor (c : 𝟙_ E ⟶ F.obj C) :
    F.tensorPoint (𝟙_ A) c ≫ F.map (λ_ C).hom = η F ≫ c := by
  have h : μ F (𝟙_ A) C ≫ F.map (λ_ C).hom = η F ▷ F.obj C ≫ (λ_ (F.obj C)).hom := by
    rw [Functor.Monoidal.map_leftUnitor, μ_δ_assoc]
  calc
    _ = (ρ_ (F.obj (𝟙_ A))).inv ≫ F.obj (𝟙_ A) ◁ c ≫ η F ▷ F.obj C ≫ (λ_ (F.obj C)).hom := by
      simp only [tensorPoint, Category.assoc, h]
    _ = ((ρ_ (F.obj (𝟙_ A))).inv ≫ η F ▷ 𝟙_ E) ≫ 𝟙_ E ◁ c ≫ (λ_ (F.obj C)).hom := by
      simp only [whisker_exchange_assoc, Category.assoc]
    _ = η F ≫ ((ρ_ (𝟙_ E)).inv ≫ (λ_ (𝟙_ E)).hom) ≫ c := by
      rw [← rightUnitor_inv_naturality, leftUnitor_naturality]
      simp only [Category.assoc]
    _ = η F ≫ c := by monoidal

end TensorPoint

section Extension

variable {A : Type u₀} [Category.{v₀} A] [MonoidalCategory A]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  {C : A} {e : C ⟶ 𝟙_ A} {Δ : C ⟶ C ⊗ C}

/-- A morphism `c : 𝟙 ⟶ F(C)` is a group-like point for the morphisms `e : C ⟶ 𝟙` and
`Δ : C ⟶ C ⊗ C` if it is compatible with them. The conditions are those of `IsComonHom`, but `e` and
`Δ` satisfy no comonoid laws here. -/
structure IsGroupLikePoint (F : A ⥤ E) [F.LaxMonoidal] (e : C ⟶ 𝟙_ A) (Δ : C ⟶ C ⊗ C)
    (c : 𝟙_ E ⟶ F.obj C) : Prop where
  /-- The point is compatible with the morphism `e`. -/
  comp_counit : c ≫ F.map e = ε F
  /-- The point is compatible with the morphism `Δ`. -/
  comp_comul : c ≫ F.map Δ = (λ_ _).inv ≫ (c ⊗ₘ c) ≫ μ F C C

/-- A group-like point `c : 𝟙 ⟶ F(C)` is a central point if the braiding of `C` with each object is
compatible with it. -/
structure IsCentralPoint [BraidedCategory A] (F : A ⥤ E) [F.LaxMonoidal] (e : C ⟶ 𝟙_ A)
    (Δ : C ⟶ C ⊗ C) (c : 𝟙_ E ⟶ F.obj C) : Prop extends F.IsGroupLikePoint e Δ c where
  /-- The braiding exchanges the point with each object. -/
  comp_braiding (Z : A) :
    (λ_ (F.obj Z)).inv ≫ c ▷ F.obj Z ≫ μ F C Z ≫ F.map (β_ C Z).hom = F.tensorPoint Z c

section GroupLike

variable {F : A ⥤ E} [F.LaxMonoidal] {c : 𝟙_ E ⟶ F.obj C} {V U Y : A}

namespace IsGroupLikePoint

variable (h : F.IsGroupLikePoint e Δ c)
include h

/-- With a group-like point, the insertion of `C` followed by the counit has no effect. -/
theorem tensorPoint_map (j : V ⟶ U) :
    F.tensorPoint V c ≫ F.map (V ◁ e ≫ (ρ_ V).hom ≫ j) = F.map j := by
  rw [F.map_comp, F.map_comp, ← Category.assoc, tensorPoint_comp_map_whiskerLeft, h.comp_counit,
    tensorPoint_ε, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

/-- With a group-like point, the composite of two values is the value of the composite that uses the
comultiplication of `C`. -/
theorem tensorPoint_map_comp (b : V ⊗ C ⟶ U) (b' : U ⊗ C ⟶ Y) :
    F.tensorPoint V c ≫ F.map (V ◁ Δ ≫ (α_ V C C).inv ≫ b ▷ C ≫ b') =
      (F.tensorPoint V c ≫ F.map b) ≫ F.tensorPoint U c ≫ F.map b' := by
  calc
    _ = (F.tensorPoint V c ≫ F.map (V ◁ Δ)) ≫ F.map (α_ V C C).inv ≫ F.map (b ▷ C) ≫ F.map b' := by
      simp only [F.map_comp, Category.assoc]
    _ = F.tensorPoint V c ≫ (F.tensorPoint (V ⊗ C) c ≫ F.map (b ▷ C)) ≫ F.map b' := by
      rw [tensorPoint_comp_map_whiskerLeft, h.comp_comul, ← tensorPoint_comp_tensorPoint]
      simp only [Category.assoc, Iso.hom_inv_id_map_assoc]
    _ = _ := by
      rw [tensorPoint_comp_map_whiskerRight]
      simp only [Category.assoc]

end IsGroupLikePoint

/-- With a central point, the value of a morphism `V ⊗ C ⟶ U` respects the tensor product with an
object on the right. -/
theorem IsCentralPoint.tensorPoint_map_whiskerRight [BraidedCategory A]
    (h : F.IsCentralPoint e Δ c) (b : V ⊗ C ⟶ U) (Z : A) :
    μ F V Z ≫ F.tensorPoint (V ⊗ Z) c ≫
        F.map ((α_ V Z C).hom ≫ V ◁ (β_ C Z).inv ≫ (α_ V C Z).inv ≫ b ▷ Z) =
      (F.tensorPoint V c ≫ F.map b) ▷ F.obj Z ≫ μ F U Z := by
  have hb : F.map ((α_ V C Z).hom ≫ V ◁ (β_ C Z).hom ≫ (α_ V Z C).inv) ≫
      F.map ((α_ V Z C).hom ≫ V ◁ (β_ C Z).inv ≫ (α_ V C Z).inv ≫ b ▷ Z) = F.map (b ▷ Z) := by
    rw [← F.map_comp]
    congr 1
    simp
  rw [← reassoc_of% (Functor.tensorPoint_whiskerRight (U := V) c _ (h.comp_braiding Z)), hb,
    comp_whiskerRight, Category.assoc, μ_natural_left]

end GroupLike

/-- The point `d : 𝟙 ⟶ K(C)` represents the morphisms between the values of `K`: each morphism
`K(V) ⟶ K(U)` comes from exactly one morphism `V ⊗ C ⟶ U`. -/
structure IsRepresentingPoint (K : A ⥤ D) [K.LaxMonoidal] (d : 𝟙_ D ⟶ K.obj C) : Prop where
  /-- Each morphism between two values comes from exactly one morphism. -/
  existsUnique {V U : A} (a : K.obj V ⟶ K.obj U) : ∃! b : V ⊗ C ⟶ U, K.tensorPoint V d ≫ K.map b = a

namespace IsRepresentingPoint

section Extend

variable {K : A ⥤ D} [K.LaxMonoidal] {d : 𝟙_ D ⟶ K.obj C} (hr : K.IsRepresentingPoint d)
  {V U Y : A}

/-- The morphism `V ⊗ C ⟶ U` that corresponds to a morphism `K(V) ⟶ K(U)`. -/
noncomputable def lift (a : K.obj V ⟶ K.obj U) : V ⊗ C ⟶ U := (hr.existsUnique a).choose

/-- The lift of `a` gives `a`. -/
@[reassoc (attr := simp)]
theorem tensorPoint_map_lift (a : K.obj V ⟶ K.obj U) :
    K.tensorPoint V d ≫ K.map (hr.lift a) = a := (hr.existsUnique a).choose_spec.1

/-- A morphism `V ⊗ C ⟶ U` that gives `a` is the lift of `a`. -/
theorem lift_eq {a : K.obj V ⟶ K.obj U} {b : V ⊗ C ⟶ U}
    (hb : K.tensorPoint V d ≫ K.map b = a) : hr.lift a = b :=
  ((hr.existsUnique a).choose_spec.2 b hb).symm

/-- The morphism `F(V) ⟶ F(U)` of a morphism `a : K(V) ⟶ K(U)`: insert the point `c` and apply `F`
to the morphism `V ⊗ C ⟶ U` of `a`. If both points are group-like, this extends `F` (`extend_map`,
`extend_comp`). -/
noncomputable def extend (F : A ⥤ E) [F.LaxMonoidal] (c : 𝟙_ E ⟶ F.obj C)
    (a : K.obj V ⟶ K.obj U) : F.obj V ⟶ F.obj U :=
  F.tensorPoint V c ≫ F.map (hr.lift a)

variable {F : A ⥤ E} [F.LaxMonoidal] {c : 𝟙_ E ⟶ F.obj C}

/-- The extension is the insertion of the point `c`, followed by the value of `F` at the lift. -/
theorem extend_def (a : K.obj V ⟶ K.obj U) :
    hr.extend F c a = F.tensorPoint V c ≫ F.map (hr.lift a) := (rfl)

/-- The lift of the morphism that `b` gives is `b`. -/
@[simp]
theorem lift_tensorPoint_map (b : V ⊗ C ⟶ U) : hr.lift (K.tensorPoint V d ≫ K.map b) = b :=
  hr.lift_eq rfl

/-- The extension can be computed with each morphism `V ⊗ C ⟶ U` that gives `a`. -/
theorem extend_tensorPoint_map (b : V ⊗ C ⟶ U) :
    hr.extend F c (K.tensorPoint V d ≫ K.map b) = F.tensorPoint V c ≫ F.map b := by
  rw [extend_def, lift_tensorPoint_map]

section Linear

variable [Preadditive A] [Preadditive D] [Preadditive E] [K.Additive] [F.Additive]

/-- The extension is additive. -/
theorem extend_add (a a' : K.obj V ⟶ K.obj U) :
    hr.extend F c (a + a') = hr.extend F c a + hr.extend F c a' := by
  have h : K.tensorPoint V d ≫ K.map (hr.lift a + hr.lift a') = a + a' := by
    rw [K.map_add, Preadditive.comp_add, hr.tensorPoint_map_lift, hr.tensorPoint_map_lift]
  rw [extend_def, hr.lift_eq h, F.map_add, Preadditive.comp_add, extend_def, extend_def]

variable (R : Type*) [Semiring R] [CategoryTheory.Linear R A] [CategoryTheory.Linear R D]
  [CategoryTheory.Linear R E] [K.Linear R] [F.Linear R]

omit [K.Additive] [F.Additive] in
/-- The extension respects the scalar multiplication. -/
theorem extend_smul (r : R) (a : K.obj V ⟶ K.obj U) :
    hr.extend F c (r • a) = r • hr.extend F c a := by
  have h : K.tensorPoint V d ≫ K.map (r • hr.lift a) = r • a := by
    rw [K.map_smul, CategoryTheory.Linear.comp_smul, hr.tensorPoint_map_lift]
  rw [extend_def, hr.lift_eq h, F.map_smul, CategoryTheory.Linear.comp_smul, extend_def]

variable (F c V U) in
/-- The extension, as a linear map on the morphisms `K(V) ⟶ K(U)`. -/
noncomputable def extendLinearMap : (K.obj V ⟶ K.obj U) →ₗ[R] (F.obj V ⟶ F.obj U) where
  toFun := hr.extend F c
  map_add' := hr.extend_add
  map_smul' := hr.extend_smul R

/-- The linear map `extendLinearMap` is the extension. -/
theorem extendLinearMap_apply (a : K.obj V ⟶ K.obj U) :
    hr.extendLinearMap V U F c R a = hr.extend F c a := (rfl)

end Linear

variable (hd : K.IsGroupLikePoint e Δ d) (hc : F.IsGroupLikePoint e Δ c)
include hd hc

/-- The extension agrees with `F` on the values of `K`. -/
theorem extend_map (j : V ⟶ U) : hr.extend F c (K.map j) = F.map j := by
  rw [extend_def, hr.lift_eq (hd.tensorPoint_map j), hc.tensorPoint_map]

/-- The extension respects the identity morphisms. -/
theorem extend_id (V : A) : hr.extend F c (𝟙 (K.obj V)) = 𝟙 (F.obj V) := by
  rw [← K.map_id, hr.extend_map hd hc, F.map_id]

/-- The extension respects composition. -/
theorem extend_comp (a : K.obj V ⟶ K.obj U) (a' : K.obj U ⟶ K.obj Y) :
    hr.extend F c (a ≫ a') = hr.extend F c a ≫ hr.extend F c a' := by
  have h := hd.tensorPoint_map_comp (hr.lift a) (hr.lift a')
  rw [hr.tensorPoint_map_lift, hr.tensorPoint_map_lift] at h
  rw [extend_def, hr.lift_eq h, hc.tensorPoint_map_comp, extend_def, extend_def]

end Extend

section Strong

variable {K : A ⥤ D} [K.Monoidal] {d : 𝟙_ D ⟶ K.obj C} (hr : K.IsRepresentingPoint d)
  {F : A ⥤ E} {c : 𝟙_ E ⟶ F.obj C} {V U : A}

/-- The extension sends the point `d` to the point `c`. -/
theorem extend_point [F.Monoidal] : hr.extend F c (η K ≫ d) = η F ≫ c := by
  rw [← tensorPoint_comp_map_leftUnitor, extend_tensorPoint_map, tensorPoint_comp_map_leftUnitor]

include hr in
/-- A representing point represents the functor `U ↦ (𝟙 ⟶ K(U))`: each morphism `𝟙 ⟶ K(U)` comes
from exactly one morphism `C ⟶ U`. -/
theorem bijective_comp_map (U : A) : Function.Bijective fun f : C ⟶ U ↦ d ≫ K.map f := by
  have h (f : C ⟶ U) :
      K.tensorPoint (𝟙_ A) d ≫ K.map ((λ_ C).hom ≫ f) = η K ≫ d ≫ K.map f := by
    rw [K.map_comp, ← Category.assoc, tensorPoint_comp_map_leftUnitor, Category.assoc]
  refine ⟨fun f f' hf ↦ ?_, fun a ↦ ⟨(λ_ C).inv ≫ hr.lift (η K ≫ a), ?_⟩⟩
  · rw [← cancel_epi (λ_ C).hom, ← hr.lift_eq (h f), ← hr.lift_eq (h f')]
    exact congrArg (fun a ↦ hr.lift (η K ≫ a)) hf
  · rw [← cancel_epi (η K), ← h, Iso.hom_inv_id_assoc, hr.tensorPoint_map_lift]

/-- The extension respects the tensor product with an object on the left. -/
theorem extend_whiskerLeft [F.LaxMonoidal] (Z : A) (a : K.obj V ⟶ K.obj U) :
    μ F Z V ≫ hr.extend F c (δ K Z V ≫ K.obj Z ◁ a ≫ μ K Z U) =
      F.obj Z ◁ hr.extend F c a ≫ μ F Z U := by
  have h := whiskerLeft_tensorPoint_map d Z (hr.lift a)
  rw [hr.tensorPoint_map_lift] at h
  rw [← h, δ_μ_assoc, extend_tensorPoint_map, whiskerLeft_tensorPoint_map, extend_def]

/-- **Uniqueness of the extension.** A family of maps on the morphisms `K(V) ⟶ K(U)` that respects
composition and the tensor product with an object on the left, agrees with `F` on the values of `K`
and sends the point `d` to the point `c`, is the extension. -/
theorem eq_extend [F.Monoidal] (S : ∀ {V U : A}, (K.obj V ⟶ K.obj U) → (F.obj V ⟶ F.obj U))
    (hcomp : ∀ {V U Y : A} (a : K.obj V ⟶ K.obj U) (a' : K.obj U ⟶ K.obj Y),
      S (a ≫ a') = S a ≫ S a')
    (hmap : ∀ {V U : A} (j : V ⟶ U), S (K.map j) = F.map j)
    (hleft : ∀ (Z : A) {V U : A} (a : K.obj V ⟶ K.obj U),
      μ F Z V ≫ S (δ K Z V ≫ K.obj Z ◁ a ≫ μ K Z U) = F.obj Z ◁ S a ≫ μ F Z U)
    (hpoint : S (η K ≫ d) = η F ≫ c) (a : K.obj V ⟶ K.obj U) : S a = hr.extend F c a := by
  have h1 : S (δ K V (𝟙_ A) ≫ K.obj V ◁ (η K ≫ d) ≫ μ K V C) =
      δ F V (𝟙_ A) ≫ F.obj V ◁ (η F ≫ c) ≫ μ F V C := by
    rw [← cancel_epi (μ F V (𝟙_ A)), hleft, hpoint, μ_δ_assoc]
  conv_lhs => rw [← hr.tensorPoint_map_lift a]
  rw [hcomp, hmap, tensorPoint_eq K V d, hcomp, hmap, h1, extend_def, tensorPoint_eq F V c]

/-- The extension respects the tensor product with an object on the right. -/
theorem extend_whiskerRight [BraidedCategory A] [F.LaxMonoidal] (hd : K.IsCentralPoint e Δ d)
    (hc : F.IsCentralPoint e Δ c) (a : K.obj V ⟶ K.obj U) (Z : A) :
    μ F V Z ≫ hr.extend F c (δ K V Z ≫ a ▷ K.obj Z ≫ μ K U Z) =
      hr.extend F c a ▷ F.obj Z ≫ μ F U Z := by
  have h := hd.tensorPoint_map_whiskerRight (hr.lift a) Z
  rw [hr.tensorPoint_map_lift] at h
  rw [← h, δ_μ_assoc, extend_tensorPoint_map, hc.tensorPoint_map_whiskerRight, extend_def]

/-- For central points, extension preserves the tensor product of two morphisms. -/
@[reassoc]
theorem extend_tensorHom [BraidedCategory A] [F.LaxMonoidal]
    (hd : K.IsCentralPoint e Δ d) (hc : F.IsCentralPoint e Δ c) {W Z : A}
    (a : K.obj V ⟶ K.obj U) (b : K.obj W ⟶ K.obj Z) :
    μ F V W ≫ hr.extend F c (δ K V W ≫ (a ⊗ₘ b) ≫ μ K U Z) =
      (hr.extend F c a ⊗ₘ hr.extend F c b) ≫ μ F U Z := by
  have he : δ K V W ≫ (a ⊗ₘ b) ≫ μ K U Z =
      (δ K V W ≫ a ▷ _ ≫ μ K U W) ≫ (δ K U W ≫ _ ◁ b ≫ μ K U Z) := by
    simp only [tensorHom_def, Category.assoc, μ_δ_assoc]
  rw [he, hr.extend_comp hd.toIsGroupLikePoint hc.toIsGroupLikePoint, ← Category.assoc,
    hr.extend_whiskerRight hd hc]
  rw [Category.assoc, hr.extend_whiskerLeft, tensorHom_def, Category.assoc]

/-- For group-like points, extension preserves tensor products of maps from the unit. -/
theorem extend_fromUnit_tensor [F.LaxMonoidal]
    (hd : K.IsGroupLikePoint e Δ d) (hc : F.IsGroupLikePoint e Δ c) {W : A}
    (a : 𝟙_ _ ⟶ K.obj V) (b : 𝟙_ _ ⟶ K.obj W) :
    ε F ≫ hr.extend F c (η K ≫ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ K V W) =
      (λ_ _).inv ≫ ((ε F ≫ hr.extend F c (η K ≫ a)) ⊗ₘ
        (ε F ≫ hr.extend F c (η K ≫ b))) ≫ μ F V W := by
  have he : η K ≫ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ K V W =
      (η K ≫ a) ≫ K.map (ρ_ V).inv ≫ (δ K V _ ≫ K.obj V ◁ (η K ≫ b) ≫ μ K V W) := by
    rw [← right_unitality_inv, tensorHom_def, unitors_inv_equal]
    rw [Category.assoc (_ ▷ _), ← rightUnitor_inv_naturality_assoc]
    simp only [Category.assoc, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_ε_η_assoc]
  rw [he, hr.extend_comp hd hc, hr.extend_comp hd hc, hr.extend_map hd hc]
  rw [← right_unitality_inv, Category.assoc, Category.assoc, hr.extend_whiskerLeft]
  rw [tensorHom_def, unitors_inv_equal]
  rw [Category.assoc (_ ▷ _), ← rightUnitor_inv_naturality_assoc]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- For group-like points and monoidal functors, extension preserves tensor products of maps
to the unit. -/
theorem extend_toUnit_tensor [F.Monoidal]
    (hd : K.IsGroupLikePoint e Δ d) (hc : F.IsGroupLikePoint e Δ c) {W : A}
    (a : K.obj V ⟶ 𝟙_ _) (b : K.obj W ⟶ 𝟙_ _) :
    hr.extend F c (δ K V W ≫ (a ⊗ₘ b) ≫ (λ_ _).hom ≫ ε K) ≫ η F =
      δ F V W ≫ ((hr.extend F c (a ≫ ε K) ≫ η F) ⊗ₘ
        (hr.extend F c (b ≫ ε K) ≫ η F)) ≫ (λ_ _).hom := by
  have he : δ K V W ≫ (a ⊗ₘ b) ≫ (λ_ _).hom ≫ ε K =
      (δ K V W ≫ K.obj V ◁ (b ≫ ε K) ≫ μ K V _) ≫ K.map (ρ_ V).hom ≫ (a ≫ ε K) := by
    rw [← right_unitality_hom, tensorHom_def', unitors_equal, Category.assoc (_ ◁ _),
      rightUnitor_naturality_assoc]
    simp only [Category.assoc, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_ε_η_assoc]
  rw [he, hr.extend_comp hd hc, hr.extend_comp hd hc, hr.extend_map hd hc]
  rw [← right_unitality_hom, tensorHom_def', unitors_equal, Category.assoc (_ ◁ _),
    rightUnitor_naturality]
  rw [← cancel_epi (μ F V W), μ_δ_assoc]
  simp only [Category.assoc]
  rw [← Category.assoc, hr.extend_whiskerLeft, Category.assoc, μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Strong

end IsRepresentingPoint

end Extension

attribute [reassoc] tensorPoint_comp_map_whiskerLeft tensorPoint_comp_map_whiskerRight
  tensorPoint_comp_map_leftUnitor whiskerLeft_tensorPoint IsGroupLikePoint.comp_counit
  IsGroupLikePoint.comp_comul IsCentralPoint.comp_braiding IsRepresentingPoint.extend_comp

attribute [simp] tensorPoint_ε IsRepresentingPoint.extend_tensorPoint_map
  IsRepresentingPoint.extendLinearMap_apply

end CategoryTheory.Functor
