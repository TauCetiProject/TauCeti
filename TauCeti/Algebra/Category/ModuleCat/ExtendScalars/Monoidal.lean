/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Counit

/-!
# Monoidality of the unitor and compositor of extension of scalars

Extension of scalars is a monoidal functor. Its unitor `extendScalarsId'` and compositor
`extendScalarsComp'` are compatible with the comonoidal structure maps `δ`, that is, they are
monoidal natural isomorphisms.

## Main declarations

* `ModuleCat.δ_extendScalarsId'_hom_app`: the unitor is monoidal.
* `ModuleCat.δ_extendScalarsComp'_hom_app`: the compositor is monoidal.
* `ModuleCat.δ_braiding`: extension of scalars is compatible with the braiding.
-/

public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal TensorProduct

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The unitor of extension of scalars is compatible with the comonoidal structure: `δ` followed
by the tensor product of the unitors is the unitor of the tensor product. -/
theorem δ_extendScalarsId'_hom_app {f : R →+* R} (hf : f = RingHom.id R) (M N : ModuleCat.{u} R) :
    δ (extendScalars.{u, u, u} f) M N ≫
        ((extendScalarsId' hf).hom.app M ⊗ₘ (extendScalarsId' hf).hom.app N) =
      (extendScalarsId' hf).hom.app (M ⊗ N) := by
  subst hf
  simp only [extendScalarsId'_rfl]
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    erw [ConcreteCategory.comp_apply, extendScalars_δ_tmul, MonoidalCategory.tensorHom_tmul,
      extendScalarsId_hom_app_one_tmul,
      extendScalarsId_hom_app_one_tmul, extendScalarsId_hom_app_one_tmul]
  | add t t' ht ht' =>
    erw [TensorProduct.tmul_add, map_add, map_add, ht, ht']

/-- Extension of scalars is compatible with the braiding: `δ` commutes with the symmetry of the
tensor product. -/
@[reassoc]
theorem δ_braiding {S : Type u} [CommRing S] (f : R →+* S) (M N : ModuleCat.{u} R) :
    δ (extendScalars.{u, u, u} f) M N ≫ (β_ _ _).hom =
      (extendScalars f).map (β_ M N).hom ≫ δ (extendScalars f) N M := by
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    rfl
  | add t t' ht ht' =>
    erw [TensorProduct.tmul_add, map_add, map_add, ht, ht']

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] (f₁₂ : R₁ →+* R₂)
  (f₂₃ : R₂ →+* R₃) (f₁₃ : R₁ →+* R₃) (h : f₁₃ = f₂₃.comp f₁₂)

/-- The compositor of extension of scalars is compatible with the comonoidal structure. -/
theorem δ_extendScalarsComp'_hom_app (M N : ModuleCat.{u} R₁) :
    δ (extendScalars.{u, u, u} f₁₃) M N ≫
        ((extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app M ⊗ₘ
          (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app N) =
      (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app (M ⊗ N) ≫
        (extendScalars f₂₃).map (δ (extendScalars f₁₂) M N) ≫
          δ (extendScalars f₂₃) ((extendScalars f₁₂).obj M) ((extendScalars f₁₂).obj N) := by
  subst h
  simp only [extendScalarsComp'_rfl]
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    erw [ConcreteCategory.comp_apply, extendScalars_δ_tmul, MonoidalCategory.tensorHom_tmul]
    erw [extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M m,
      extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ N n]
    conv_rhs => erw [ConcreteCategory.comp_apply,
      extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ (M ⊗ N) (m ⊗ₜ n)]
    conv_rhs => erw [ConcreteCategory.comp_apply,
      ExtendScalars.map_tmul f₂₃ (δ (extendScalars f₁₂) M N) (1 : R₃) ((1 : R₂) ⊗ₜ (m ⊗ₜ n)),
      extendScalars_δ_tmul f₁₂ M N m n]
    exact (extendScalars_δ_tmul f₂₃ ((extendScalars f₁₂).obj M) ((extendScalars f₁₂).obj N)
      ((1 : R₂) ⊗ₜ m : (extendScalars f₁₂).obj M) ((1 : R₂) ⊗ₜ n : (extendScalars f₁₂).obj N)).symm
  | add t t' ht ht' =>
    erw [TensorProduct.tmul_add, map_add, map_add, ht, ht']

end ModuleCat
