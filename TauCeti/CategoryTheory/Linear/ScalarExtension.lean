/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Extension of scalars for linear categories

Let `k` be a commutative semiring, `E` a commutative `k`-algebra and `C` a `k`-linear category.
The category `ScalarExtension k E C` has the objects of `C`, and its morphisms
`X ⟶ Y` are the elements of `E ⊗[k] (X ⟶ Y)`. Composition on pure tensors is
`(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. The category is `E`-linear, and also `k`-linear.
The functor `ScalarExtension.incl k E C : C ⥤ ScalarExtension k E C` is the identity on objects
and sends `f` to `1 ⊗ f`. It is additive and `k`-linear.

This is the categorical analogue of extension of scalars of a module along `k → E`.

## Main results

* `TauCeti.ScalarExtension`: the objects of the scalar extension of a linear category.
* `TauCeti.ScalarExtension.tmul`: the pure tensor `a ⊗ f` as a morphism.
* `TauCeti.ScalarExtension.tmul_comp_tmul`: pure tensors compose by multiplying the scalars.
* `TauCeti.ScalarExtension.id_eq`: the identity is `1 ⊗ 𝟙 X`.
* `TauCeti.ScalarExtension.homEquiv`: morphisms are the elements of `E ⊗[k] (X ⟶ Y)`.
* `TauCeti.ScalarExtension.incl`: the functor `f ↦ 1 ⊗ f`, with `incl_map`, and the instances
  `Functor.Additive` and `Functor.Linear k` for it.
* The instances `Category`, `Preadditive`, `Linear E` and `Linear k` on `ScalarExtension k E C`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section X.0.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe u w c v

namespace TauCeti

/-- The objects of the scalar extension of a category `C` from `k` to `E`: the objects of `C`.
The scalars `k` and `E` only enter through the morphisms. -/
structure ScalarExtension (k : Type u) (E : Type w) (C : Type c) where
  /-- The object of `C` underlying an object of the scalar extension. -/
  obj : C

namespace ScalarExtension

section Category

variable {k : Type u} [CommSemiring k] {E : Type w} [CommRing E] [Algebra k E]
  {C : Type c} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Composition in `ScalarExtension k E C` as an `E`-bilinear map. -/
def compₗ (X Y Z : C) :
    E ⊗[k] (X ⟶ Y) →ₗ[E] E ⊗[k] (Y ⟶ Z) →ₗ[E] E ⊗[k] (X ⟶ Z) :=
  LinearMap.liftBaseChange E ((LinearMap.baseChangeHom k E _ _).comp (Linear.comp X Y Z))

/-- The bilinear composition `compₗ` multiplies the scalars of pure tensors. -/
@[simp] theorem compₗ_tmul {X Y Z : C} (a b : E) (f : X ⟶ Y) (g : Y ⟶ Z) :
    compₗ (k := k) X Y Z (a ⊗ₜ[k] f) (b ⊗ₜ[k] g) = (a * b) ⊗ₜ[k] (f ≫ g) := by
  rw [compₗ, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul']
  rfl

/-- The scalar extension of a linear category is a category, with identities `1 ⊗ 𝟙 X` and
composition `compₗ`. -/
instance : Category.{max w v} (ScalarExtension k E C) where
  Hom X Y := E ⊗[k] (X.obj ⟶ Y.obj)
  id X := (1 : E) ⊗ₜ[k] 𝟙 X.obj
  comp {X Y Z} a b := compₗ (k := k) X.obj Y.obj Z.obj a b
  id_comp := by
    intro X Y a
    induction a using TensorProduct.inductionOn with
    | tmul f φ => simp
    | add a b ha hb => simp [ha, hb]
  comp_id := by
    intro X Y a
    induction a using TensorProduct.inductionOn with
    | tmul f φ => simp
    | add a b ha hb => simp [ha, hb]
  assoc := by
    intro X Y Z W a b c
    induction a using TensorProduct.inductionOn with
    | add a a' ha ha' => simp [ha, ha']
    | tmul f φ =>
      induction b using TensorProduct.inductionOn with
      | add b b' hb hb' => simp [hb, hb']
      | tmul g ψ =>
        induction c using TensorProduct.inductionOn with
        | add c c' hc hc' => simp only [map_add, hc, hc']
        | tmul h χ => simp [mul_assoc]

/-- Morphisms in the scalar extension are composed by `compₗ`. -/
theorem comp_def {X Y Z : ScalarExtension k E C} (a : X ⟶ Y) (b : Y ⟶ Z) :
    a ≫ b = compₗ (k := k) X.obj Y.obj Z.obj a b := rfl

/-- The scalar extension of a linear category is preadditive: the morphisms add as tensors. -/
instance : Preadditive (ScalarExtension k E C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (E ⊗[k] (X.obj ⟶ Y.obj)))
  add_comp X Y Z a b c := by simp only [comp_def, map_add, LinearMap.add_apply]
  comp_add X Y Z a b c := by simp only [comp_def, map_add]

/-- The scalar extension of a linear category is `E`-linear. -/
instance : Linear E (ScalarExtension k E C) where
  homModule X Y := inferInstanceAs (Module E (E ⊗[k] (X.obj ⟶ Y.obj)))
  smul_comp X Y Z r a b := by simp only [comp_def, map_smul, LinearMap.smul_apply]
  comp_smul X Y Z a r b := by simp only [comp_def, map_smul]

/-- The scalar extension of a `k`-linear category is `k`-linear. -/
instance : Linear k (ScalarExtension k E C) where
  homModule X Y := inferInstanceAs (Module k (E ⊗[k] (X.obj ⟶ Y.obj)))
  smul_comp X Y Z r a b := by
    simp only [comp_def, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  comp_smul X Y Z a r b := by simp only [comp_def, LinearMap.map_smul_of_tower]

variable (k) in
/-- The pure tensor `a ⊗ f`, as a morphism of the scalar extension. -/
def tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (⟨X⟩ : ScalarExtension k E C) ⟶ ⟨Y⟩ :=
  a ⊗ₜ[k] f

/-- The morphisms of the scalar extension are the elements of `E ⊗[k] (X ⟶ Y)`. -/
def homEquiv (X Y : ScalarExtension k E C) : (X ⟶ Y) ≃ₗ[E] E ⊗[k] (X.obj ⟶ Y.obj) :=
  LinearEquiv.refl E _

@[simp]
theorem homEquiv_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    homEquiv (k := k) ⟨X⟩ ⟨Y⟩ (tmul k a f) = a ⊗ₜ[k] f :=
  (rfl)

@[simp]
theorem homEquiv_symm_tmul {X Y : C} (a : E) (f : X ⟶ Y) :
    (homEquiv (k := k) ⟨X⟩ ⟨Y⟩).symm (a ⊗ₜ[k] f) = tmul k a f :=
  (rfl)

/-- Pure tensors compose by multiplying the scalars and composing the morphisms. -/
@[simp]
theorem tmul_comp_tmul {X Y Z : C} (a b : E) (f : X ⟶ Y) (g : Y ⟶ Z) :
    tmul k a f ≫ tmul k b g = tmul k (a * b) (f ≫ g) :=
  compₗ_tmul a b f g

/-- The identity of `⟨X⟩` is the pure tensor `1 ⊗ 𝟙 X`. -/
theorem id_eq (X : C) : 𝟙 (⟨X⟩ : ScalarExtension k E C) = tmul k 1 (𝟙 X) :=
  (rfl)

@[simp]
theorem tmul_zero {X Y : C} (a : E) : tmul k a (0 : X ⟶ Y) = 0 :=
  TensorProduct.tmul_zero _ _

@[simp]
theorem zero_tmul {X Y : C} (f : X ⟶ Y) : tmul k (0 : E) f = 0 :=
  TensorProduct.zero_tmul _ _

theorem tmul_add {X Y : C} (a : E) (f g : X ⟶ Y) :
    tmul k a (f + g) = tmul k a f + tmul k a g :=
  TensorProduct.tmul_add _ _ _

theorem add_tmul {X Y : C} (a b : E) (f : X ⟶ Y) :
    tmul k (a + b) f = tmul k a f + tmul k b f :=
  TensorProduct.add_tmul _ _ _

/-- A scalar of `k` moves between the two factors of a pure tensor. -/
theorem tmul_smul {X Y : C} (r : k) (a : E) (f : X ⟶ Y) :
    tmul k a (r • f) = r • tmul k a f :=
  TensorProduct.tmul_smul _ _ _

/-- The `E`-action on a pure tensor multiplies the scalar. -/
theorem smul_tmul {X Y : C} (r a : E) (f : X ⟶ Y) :
    r • tmul k a f = tmul k (r * a) f :=
  TensorProduct.smul_tmul' _ _ _

variable (k E C) in
/-- The functor from `C` to its scalar extension, which is the identity on objects and sends
`f` to `1 ⊗ f`. -/
@[expose]
def incl : C ⥤ ScalarExtension k E C where
  obj X := ⟨X⟩
  map f := tmul k 1 f
  map_id X := (id_eq X).symm
  map_comp f g := by rw [tmul_comp_tmul, mul_one]

@[simp]
theorem incl_obj (X : C) : (incl k E C).obj X = ⟨X⟩ :=
  (rfl)

@[simp]
theorem incl_map {X Y : C} (f : X ⟶ Y) : (incl k E C).map f = tmul k (1 : E) f :=
  (rfl)

instance : (incl k E C).Additive where
  map_add := tmul_add _ _ _

instance : (incl k E C).Linear k where
  map_smul f r := tmul_smul r 1 f

end Category

end ScalarExtension

end TauCeti
