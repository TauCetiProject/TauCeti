/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Tensor products and hom equivalences in monoidal linear categories

In an `R`-linear monoidal category whose whiskerings are `R`-linear (Mathlib's
`CategoryTheory.MonoidalLinear`), the tensor product of morphisms commutes with scalar
multiplication in each variable.  Mathlib records this only for the whiskerings; these are the
statements needed to see that a tensor product of morphisms is `R`-bilinear.

The file also records how the hom equivalence of a fully faithful linear monoidal functor,
composed with its tensorator, acts on morphisms out of `X ⊗ Y`. The hom equivalence is supplied
by `TauCeti.CategoryTheory.Linear.FullyFaithful`; the composite sends `f` to `μ F X Y ≫ F.map f`.
-/

public section

namespace CategoryTheory

open MonoidalCategory

section

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Tensoring morphisms commutes with scalar multiplication in the first variable. -/
@[simp]
lemma smul_tensorHom {W X Y Z : C} (r : R) (f : W ⟶ X) (g : Y ⟶ Z) :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- Tensoring morphisms commutes with scalar multiplication in the second variable. -/
@[simp]
lemma tensorHom_smul {W X Y Z : C} (r : R) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- Tensoring a scalar endomorphism of the unit with a morphism detects exactly
whether that scalar annihilates the morphism. -/
lemma smul_id_tensorUnit_tensorHom_eq_zero_iff {X Y : C} (r : R) (f : X ⟶ Y) :
    (r • 𝟙 (𝟙_ C)) ⊗ₘ f = 0 ↔ r • f = 0 := by
  rw [smul_tensorHom, ← tensorHom_smul, id_tensorHom]
  constructor
  · intro h
    apply (cancel_epi (λ_ X).hom).mp
    rw [← leftUnitor_naturality, h, Limits.zero_comp, Limits.comp_zero]
  · intro h
    simp [h]

end

variable {R : Type*} [CommSemiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Tensor product of morphisms as a bilinear map. -/
def MonoidalCategory.tensorHomLinear {W X Y Z : C} :
    (W ⟶ X) →ₗ[R] (Y ⟶ Z) →ₗ[R] (W ⊗ Y ⟶ X ⊗ Z) :=
  LinearMap.mk₂ R (fun f g ↦ f ⊗ₘ g)
    MonoidalPreadditive.add_tensor smul_tensorHom MonoidalPreadditive.tensor_add tensorHom_smul

/-- The bilinear tensor product acts by tensoring the two morphisms. -/
@[simp]
theorem MonoidalCategory.tensorHomLinear_apply {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    tensorHomLinear (R := R) f g = f ⊗ₘ g :=
  (rfl)

end CategoryTheory

namespace CategoryTheory.Functor

noncomputable section

open MonoidalCategory

variable {R : Type*} [CommSemiring R]
  {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear R C] [MonoidalCategory C]
  {D : Type*} [Category* D] [Preadditive D] [CategoryTheory.Linear R D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Monoidal]

/-- The composite hom equivalence applies the actual tensorator to the image morphism. -/
theorem homLinearEquiv_trans_homCongr_μIso_apply (X Y Z : C) (f : X ⊗ Y ⟶ Z) :
    ((F.homLinearEquiv R _ _).trans
      (CategoryTheory.Linear.homCongr R (Functor.Monoidal.μIso F X Y).symm (Iso.refl _))) f =
      Functor.LaxMonoidal.μ F X Y ≫ F.map f := by
  simp only [LinearEquiv.trans_apply, Functor.homLinearEquiv_apply,
    CategoryTheory.Linear.homCongr_apply,
    Iso.symm_inv, Functor.Monoidal.μIso_hom, Iso.refl_hom, Category.comp_id]

end

end CategoryTheory.Functor
