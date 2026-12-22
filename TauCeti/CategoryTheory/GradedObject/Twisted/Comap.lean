/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Comap
public import TauCeti.CategoryTheory.GradedObject.Twisted.Basic
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence

/-!
# Pulling back cocycle-twisted graded objects along an isomorphism of gradings

Let `e : I ≃+ J` be an isomorphism of additive monoids and `c` a twisting cocycle on `J`. Pulling
back the grading, `X ↦ X ∘ e`, is a strong monoidal equivalence from graded objects twisted by `c`
to graded objects twisted by the pulled back cocycle `c.comap e`, whose value at `(i₁, i₂, i₃)` is
`c.ω (e i₁) (e i₂) (e i₃)`. Combined with a change of cocycle
(`TauCeti.GradedObject.TwistingCocycle.Gauge.equivalence`), this transports a twisted graded
category along a group isomorphism and a two-cochain trivializing the difference of the cocycles.

The tensorator identifies the summand `X (e i) ⊗ Y (e j)` of the pulled back tensor product in
degree `i + j` with the summand of bidegree `(e i, e j)` of `X ⊗ Y` in degree `e (i + j)`
(`CategoryTheory.GradedObject.Monoidal.comapTensorObjIso`). The twisted associators then agree
summand by summand, because `c.comap e` evaluates `c` at the images.

## Main definitions

* `TauCeti.GradedObject.TwistingCocycle.comap`: the pullback of a twisting cocycle along an
  additive monoid homomorphism;
* `TauCeti.GradedObject.TwistingCocycle.Gauge.comap`: the pullback of a change of cocycle;
* `TauCeti.TwistedGradedObject.comap`: pulling back the grading of twisted graded objects, with
  its strong monoidal structure `TauCeti.TwistedGradedObject.comapMonoidal`;
* `TauCeti.TwistedGradedObject.comapEquivalence`: the resulting monoidal equivalence.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.3 and §2.6
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Category
open CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal

namespace TauCeti

namespace GradedObject.TwistingCocycle

variable {I J R : Type*} [AddMonoid I] [AddMonoid J] [Monoid R]

/-- The pullback of a twisting cocycle along an additive monoid homomorphism. -/
def comap (c : TwistingCocycle J R) (f : I →+ J) : TwistingCocycle I R where
  ω i₁ i₂ i₃ := c.ω (f i₁) (f i₂) (f i₃)
  cocycle i₁ i₂ i₃ i₄ := by
    simpa only [map_add] using c.cocycle (f i₁) (f i₂) (f i₃) (f i₄)
  ω_zero i₁ i₃ := by simp

/-- The pulled back cocycle evaluates the original cocycle at the images. -/
@[simp]
lemma comap_ω (c : TwistingCocycle J R) (f : I →+ J) (i₁ i₂ i₃ : I) :
    (c.comap f).ω i₁ i₂ i₃ = c.ω (f i₁) (f i₂) (f i₃) :=
  (rfl)

/-- The pullback of a change of cocycle along an additive monoid homomorphism. -/
def Gauge.comap {R : Type*} [CommMonoid R] {c d : TwistingCocycle J R} (g : Gauge c d)
    (f : I →+ J) : Gauge (c.comap f) (d.comap f) where
  u i j := g.u (f i) (f j)
  u_zero_left := by simp
  u_zero_right := by simp
  coherence i j k := by simpa using g.coherence (f i) (f j) (f k)

/-- The pulled back gauge evaluates the original two-cochain at the images. -/
@[simp]
lemma Gauge.comap_u {R : Type*} [CommMonoid R] {c d : TwistingCocycle J R} (g : Gauge c d)
    (f : I →+ J) (i j : I) : (g.comap f).u i j = g.u (f i) (f j) :=
  (rfl)

end GradedObject.TwistingCocycle

end TauCeti

namespace TauCeti.TwistedGradedObject

universe w

variable {I J : Type w} {R : Type*} [AddMonoid I] [AddMonoid J] [CommSemiring R]
  (c : GradedObject.TwistingCocycle J R) (e : I ≃+ J) (C : Type*) [Category* C]

/-- Pulling back the grading of cocycle-twisted graded objects along an additive isomorphism
`e : I ≃+ J`, from the twist by `c` to the twist by the pulled back cocycle `c.comap e`. -/
-- Expose the carrier so that the tensorators on graded objects have the required types.
@[expose]
def comap : TwistedGradedObject c C ⥤ TwistedGradedObject (c.comap e.toAddMonoidHom) C :=
  GradedObject.comap C e

variable {c e C}

/-- Pulling back the grading reads the component of degree `e i` in degree `i`. -/
@[simp]
lemma comap_obj_apply (X : TwistedGradedObject c C) (i : I) : (comap c e C).obj X i = X (e i) :=
  (rfl)

/-- Pulling back the grading reads the component of degree `e i` of a morphism in degree `i`. -/
@[simp]
lemma comap_map_apply {X Y : TwistedGradedObject c C} (f : X ⟶ Y) (i : I) :
    (comap c e C).map f i = f (e i) :=
  (rfl)

variable (c e C)

/-- Pulling back the grading along an additive isomorphism is an equivalence of twisted graded
categories; its inverse pulls back along the inverse isomorphism. -/
-- Expose the pulled back carrier, so that full subcategories of both twists are related by it.
@[expose]
def comapEquivalence :
    TwistedGradedObject c C ≌ TwistedGradedObject (c.comap e.toAddMonoidHom) C :=
  GradedObject.comapEquiv C e.toEquiv.symm

/-- The functor of `comapEquivalence` pulls back the grading. -/
@[simp]
lemma comapEquivalence_functor : (comapEquivalence c e C).functor = comap c e C :=
  (rfl)

/-- The inverse of `comapEquivalence` pulls back the grading along the inverse isomorphism. -/
@[simp]
lemma comapEquivalence_inverse :
    (comapEquivalence c e C).inverse = GradedObject.comap C e.symm :=
  (rfl)

variable [MonoidalCategory C] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C] [HasInitial C]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [DecidableEq I] [DecidableEq J]
  [∀ (X Y : GradedObject I C), HasTensor X Y]
  [∀ (X Y Z : GradedObject I C), HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject I C), HasGoodTensorTensor₂₃ X Y Z]
  [∀ (W X Y Z : GradedObject I C), HasTensor₄ObjExt W X Y Z]
  [∀ (X Y : GradedObject J C), HasTensor X Y]
  [∀ (X Y Z : GradedObject J C), HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject J C), HasGoodTensorTensor₂₃ X Y Z]
  [∀ (W X Y Z : GradedObject J C), HasTensor₄ObjExt W X Y Z]

/-- Pulling back the grading along an additive isomorphism is strong monoidal, from the twist by
`c` to the twist by `c.comap e`: the tensorator identifies the summand `X (e i) ⊗ Y (e j)` of
both sides, and the twisted associators agree because `c.comap e` evaluates `c` at the images. -/
instance comapMonoidal : (comap c e C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
  εIso := comapTensorUnitIso e
  μIso (X Y : GradedObject J C) := comapTensorObjIso e X Y
  μIso_hom_natural_left {X Y : GradedObject J C} (f : X ⟶ Y) (Z : GradedObject J C) := by
    -- Unwrap the monoidal type synonyms before comparing their degreewise maps.
    change Monoidal.tensorHom ((GradedObject.comap C e).map f) (𝟙 _) ≫
        (comapTensorObjIso e Y Z).hom =
      (comapTensorObjIso e X Z).hom ≫ (GradedObject.comap C e).map (Monoidal.tensorHom f (𝟙 Z))
    ext n : 1
    refine tensorObj_ext _ _ fun i j h ↦ ?_
    simp [ι_tensorHom]
  μIso_hom_natural_right {X Y : GradedObject J C} (Z : GradedObject J C) (f : X ⟶ Y) := by
    -- Unwrap the monoidal type synonyms before comparing their degreewise maps.
    change Monoidal.tensorHom (𝟙 _) ((GradedObject.comap C e).map f) ≫
        (comapTensorObjIso e Z Y).hom =
      (comapTensorObjIso e Z X).hom ≫ (GradedObject.comap C e).map (Monoidal.tensorHom (𝟙 Z) f)
    ext n : 1
    refine tensorObj_ext _ _ fun i j h ↦ ?_
    simp [ι_tensorHom]
  associativity (X Y Z : GradedObject J C) := by
    -- Unwrap the pulled back functor and the two monoidal type synonyms, so coproduct
    -- extensionality applies in the underlying graded category.
    change Monoidal.tensorHom (comapTensorObjIso e X Y).hom (𝟙 _) ≫
        (comapTensorObjIso e (Monoidal.tensorObj X Y) Z).hom ≫
        (GradedObject.comap C e).map (twistedAssociator c.ω X Y Z).hom =
      (twistedAssociator (c.comap e.toAddMonoidHom).ω _ _ _).hom ≫
        Monoidal.tensorHom (𝟙 ((GradedObject.comap C e).obj X)) (comapTensorObjIso e Y Z).hom ≫
        (comapTensorObjIso e X (Monoidal.tensorObj Y Z)).hom
    ext n : 1
    refine tensorObj₃'_ext _ _ fun i j k h ↦ ?_
    simp only [categoryOfGradedObjects_comp, ιTensorObj₃'_comapTensorObjIso_hom_assoc,
      Pi.comap_map, ιTensorObj₃'_twistedAssociator_hom, ιTensorObj₃'_twistedAssociator_hom_assoc,
      Linear.smul_comp, assoc, ιTensorObj₃_comapTensorObjIso_hom,
      GradedObject.TwistingCocycle.comap_ω, AddEquiv.coe_toAddMonoidHom]
    -- The pulled back objects `(comap C e).obj X` are `X ∘ e` by definition.
    rfl
  left_unitality (X : GradedObject J C) := comap_leftUnitor_hom e X
  right_unitality (X : GradedObject J C) := comap_rightUnitor_hom e X }

variable {c e C}

/-- The unit comparison of the pullback of the grading is `comapTensorUnitIso`. -/
@[simp]
lemma comap_ε :
    Functor.LaxMonoidal.ε (comap c e C) = (comapTensorUnitIso (C := C) e).hom :=
  (rfl)

/-- The tensorator of the pullback of the grading identifies the summand `X (e i) ⊗ Y (e j)` of
the pulled back tensor product with the summand of bidegree `(e i, e j)` of `X ⊗ Y`. -/
@[reassoc (attr := simp)]
lemma ι_comap_μ (X Y : GradedObject J C) (i j n : I) (h : i + j = n) :
    ιTensorObj ((GradedObject.comap C e).obj X) ((GradedObject.comap C e).obj Y) i j n h ≫
        Functor.LaxMonoidal.μ (comap c e C) X Y n =
      ιTensorObj X Y (e i) (e j) (e n) (by rw [← h, map_add]) :=
  ι_comapTensorObjIso_hom e X Y i j n h

/-- The functor of `comapEquivalence` is strong monoidal by `comapMonoidal`. -/
instance : (comapEquivalence c e C).functor.Monoidal :=
  inferInstanceAs (comap c e C).Monoidal

/-- The inverse of `comapEquivalence` is strong monoidal, as the inverse of a monoidal
equivalence. -/
instance : (comapEquivalence c e C).inverse.Monoidal :=
  (comapEquivalence c e C).inverseMonoidal

/-- `comapEquivalence` is a monoidal equivalence. -/
instance : (comapEquivalence c e C).IsMonoidal :=
  inferInstance

end TauCeti.TwistedGradedObject
