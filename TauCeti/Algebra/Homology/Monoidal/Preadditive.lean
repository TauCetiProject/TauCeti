/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Homological complexes form a monoidal preadditive category

For a monoidal preadditive category `C` in which the tensor product is additive in each variable,
the whiskerings of homological complexes are additive: the monoidal category of homological
complexes is `CategoryTheory.MonoidalPreadditive`. Both additivity laws are checked on the
homogeneous summands `X.X p ⊗ Y.X q` of the tensor product, where they are the additivity of the
tensor product of `C` in each variable; the zero laws are `HomologicalComplex.whiskerLeft_zero`
and `HomologicalComplex.zero_whiskerRight`.

With this instance the general lemmas of `TauCeti.CategoryTheory.Monoidal.Preadditive` apply to
complexes: whiskering commutes with negatives, differences and natural and integer multiples of
morphisms (`CategoryTheory.zsmul_whiskerRight`, `CategoryTheory.whiskerLeft_zsmul`, ...). Signs
such as `(-1)^n • f`, with `n.negOnePow` a unit of `ℤ`, reduce to these through `Units.smul_def`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

-- Mathlib's monoidal structure assumes that tensoring preserves the empty colimit; here this
-- follows from the zero object and the additivity of the tensor product, as in
-- `TauCeti/Algebra/Homology/Monoidal/Basic.lean`.
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- **Homological complexes form a monoidal preadditive category**: whiskering on either side is
additive, because on each homogeneous summand `X.X p ⊗ Y.X q` of the tensor product it is
whiskering in `C`, which is additive. -/
instance monoidalPreadditive : MonoidalPreadditive (HomologicalComplex C c) where
  whiskerLeft_zero {X _ _} := whiskerLeft_zero X
  zero_whiskerRight {Z _ _} := zero_whiskerRight Z
  whiskerLeft_add {X Y _} f g := by
    ext j
    refine mapBifunctor.hom_ext fun p q h ↦ ?_
    -- Left whiskering in `C` is the action of the additive functor `(curriedTensor C).obj _`.
    have hC : X.X p ◁ (f.f q + g.f q) = X.X p ◁ f.f q + X.X p ◁ g.f q :=
      ((curriedTensor C).obj (X.X p)).map_add
    -- `mapBifunctor.hom_ext` states the summand inclusions as `ιMapBifunctor`, of which
    -- `ιTensorObj` is the abbreviation for the tensor product of complexes.
    change ιTensorObj X Y p q j h ≫ _ = ιTensorObj X Y p q j h ≫ _
    simp only [Preadditive.comp_add, ι_whiskerLeft, add_f_apply, hC, Preadditive.add_comp]
  add_whiskerRight {Z X _} f g := by
    ext j
    refine mapBifunctor.hom_ext fun p q h ↦ ?_
    -- Right whiskering in `C` is the action of the additive functor `curriedTensor C`.
    have hC : (f.f p + g.f p) ▷ Z.X q = f.f p ▷ Z.X q + g.f p ▷ Z.X q :=
      congrArg (fun φ ↦ NatTrans.app φ (Z.X q))
        ((curriedTensor C).map_add (f := f.f p) (g := g.f p))
    -- As above, the summand inclusions are `ιTensorObj`.
    change ιTensorObj X Z p q j h ≫ _ = ιTensorObj X Z p q j h ≫ _
    simp only [Preadditive.comp_add, ι_whiskerRight, add_f_apply, hC, Preadditive.add_comp]

end HomologicalComplex
