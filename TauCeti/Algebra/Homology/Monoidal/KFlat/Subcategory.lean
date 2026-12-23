/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The monoidal subcategory of K-flat complexes

K-flat complexes contain the tensor unit and are closed under tensor products.
In a braided category the tensor of two quasi-isomorphisms between K-flat
complexes is again a quasi-isomorphism.
-/

public section

open CategoryTheory

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ W X Y Z : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

namespace CochainComplex

/-- K-flat complexes form a monoidal full subcategory. -/
instance kFlat_isMonoidal : (CochainComplex.kFlat C).IsMonoidal where
  prop_unit := (kFlat_iff _).2 inferInstance
  prop_tensor P R hP hR := by
    rw [kFlat_iff] at hP hR ⊢
    infer_instance

namespace KFlat

variable [BraidedCategory C]

/-- K-flat whiskering preserves quasi-isomorphisms in both variables. -/
instance quasiIso_isMonoidal : (quasiIso C).IsMonoidal :=
  .mk' _ fun f g hf hg ↦ by
    rw [quasiIso_iff] at hf hg ⊢
    exact quasiIso_tensorHom_of_isKFlat_right_left f.hom g.hom

end KFlat

end CochainComplex
