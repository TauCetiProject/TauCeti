/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Integer multiples and the whiskerings of homological complexes

Homological complexes carry no `CategoryTheory.MonoidalPreadditive` instance, so the lemmas of
`TauCeti.CategoryTheory.Monoidal.Preadditive` moving integer multiples through the whiskerings do
not apply to them. This file proves the two that sign calculations with complexes need: whiskering
on either side commutes with integer multiples of morphisms
(`HomologicalComplex.zsmul_whiskerRight`, `HomologicalComplex.whiskerLeft_zsmul`). Both are checked
on the homogeneous summands `X.X p ⊗ Y.X q` of the tensor product, where they are the additivity
of the tensor product of `C` in each variable. Signs such as `(-1)^n • f`, with `n.negOnePow` a
unit of `ℤ`, reduce to these through `Units.smul_def`.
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

/-- Right whiskering of homological complexes commutes with integer multiples. -/
@[simp]
lemma zsmul_whiskerRight (n : ℤ) {X Y : HomologicalComplex C c} (f : X ⟶ Y)
    (Z : HomologicalComplex C c) : (n • f) ▷ Z = n • (f ▷ Z) := by
  ext j
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  -- Right whiskering in `C` is the action of the additive functor `curriedTensor C` on morphisms.
  have hC : (n • f.f p) ▷ Z.X q = n • (f.f p ▷ Z.X q) :=
    congrArg (fun φ ↦ NatTrans.app φ (Z.X q)) ((curriedTensor C).map_zsmul (f := f.f p) (r := n))
  -- `mapBifunctor.hom_ext` states the summand inclusions as `ιMapBifunctor`, of which
  -- `ιTensorObj` is the abbreviation for the tensor product of complexes.
  change ιTensorObj X Z p q j h ≫ _ = ιTensorObj X Z p q j h ≫ _
  rw [ι_whiskerRight, zsmul_f_apply, zsmul_f_apply, Preadditive.comp_zsmul, ι_whiskerRight, hC,
    Preadditive.zsmul_comp]

/-- Left whiskering of homological complexes commutes with integer multiples. -/
@[simp]
lemma whiskerLeft_zsmul (n : ℤ) (X : HomologicalComplex C c) {Y Z : HomologicalComplex C c}
    (g : Y ⟶ Z) : X ◁ (n • g) = n • (X ◁ g) := by
  ext j
  refine mapBifunctor.hom_ext fun p q h ↦ ?_
  have hC : X.X p ◁ (n • g.f q) = n • (X.X p ◁ g.f q) :=
    ((curriedTensor C).obj (X.X p)).map_zsmul
  -- As above, the summand inclusions are `ιTensorObj`.
  change ιTensorObj X Y p q j h ≫ _ = ιTensorObj X Y p q j h ≫ _
  rw [ι_whiskerLeft, zsmul_f_apply, zsmul_f_apply, Preadditive.comp_zsmul, ι_whiskerLeft, hC,
    Preadditive.zsmul_comp]

end HomologicalComplex
