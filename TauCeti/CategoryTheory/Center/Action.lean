/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.CategoryTheory.Center.Linear

/-!
# Action of the centre on the images of morphisms

Let `T : R ⥤ (C ⥤ C)` be a `k`-linear functor and let `Θ : E →ₐ[k] CatCenter C` be an algebra
homomorphism to the centre of `C`. For objects `V W` of `R`, the morphism `φ : V ⟶ W` and the
element `f : E` give the morphism `T φ ≫ (T W ◁ Θ f)` from `T V` to `T W`.
This file extends this assignment to a `k`-linear map on `E ⊗[k] (V ⟶ W)` and proves that it is
compatible with composition and with the unit of the lax monoidal structure of `T`. It is also
compatible with tensor products of morphisms whenever `Θ f` commutes with `T Y`.

## Main results

* `CategoryTheory.Functor.catCenterAct`: the `k`-linear map
  `E ⊗[k] (V ⟶ W) →ₗ[k] (T.obj V ⟶ T.obj W)`.
* `CategoryTheory.Functor.catCenterAct_tmul`: its value on a pure tensor.
* `CategoryTheory.Functor.catCenterAct_one_tmul`: the element `1 : E` acts as `T.map`.
* `CategoryTheory.Functor.catCenterAct_comp`: compatibility with composition.
* `CategoryTheory.Functor.ε_comp_catCenterAct_tensorUnit`: compatibility with the lax unit `ε`.
* `CategoryTheory.Functor.catCenterAct_tensorUnit`: the same, as a conjugation by the unit
  isomorphism of a monoidal functor.
* `CategoryTheory.Functor.catCenterAct_tensorHom`: compatibility with tensor products of
  morphisms, when `Θ f` commutes with `T Y`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Chapter X, introduction.
-/

public section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

universe u r v w c d

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] {R : Type r} [Category.{v} R] [Preadditive R]
  [CategoryTheory.Linear k R]
  {E : Type w} [Semiring E] [Algebra k E]
  {C : Type c} [Category.{d} C] [Preadditive C] [CategoryTheory.Linear k C]
  (T : R ⥤ (C ⥤ C)) [T.Additive] [T.Linear k] (Θ : E →ₐ[k] CatCenter C)

/-- The `k`-linear map `E ⊗[k] (V ⟶ W) → (T V ⟶ T W)` sending `f ⊗ φ` to the composite of
`T φ` with the whiskering of `Θ f` by `T W`. -/
noncomputable def catCenterAct (V W : R) : E ⊗[k] (V ⟶ W) →ₗ[k] (T.obj V ⟶ T.obj W) :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun f φ => T.map φ ≫ Functor.whiskerLeft (T.obj W) (Θ f).asHom)
    (by
      intro f g φ
      rw [_root_.map_add, ← Preadditive.comp_add]
      congr 1)
    (by
      intro a f φ
      rw [_root_.map_smul, ← CategoryTheory.Linear.comp_smul]
      congr 1)
    (by intro f φ ψ; rw [T.map_add, Preadditive.add_comp])
    (by intro a f φ; rw [T.map_smul, CategoryTheory.Linear.smul_comp])

variable {V W X : R}

/-- The value of `catCenterAct` on a pure tensor. -/
@[simp]
theorem catCenterAct_tmul (f : E) (φ : V ⟶ W) :
    T.catCenterAct Θ V W (f ⊗ₜ[k] φ) =
      T.map φ ≫ Functor.whiskerLeft (T.obj W) (Θ f).asHom := by
  simp only [catCenterAct, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- The coefficient `1 : E` recovers the functor `T` on morphisms. -/
theorem catCenterAct_one_tmul (φ : V ⟶ W) :
    T.catCenterAct Θ V W ((1 : E) ⊗ₜ[k] φ) = T.map φ := by
  rw [catCenterAct_tmul, map_one, End.one_asHom]
  ext Y
  simp

/-- The coefficients multiply under composition. -/
theorem catCenterAct_comp (f g : E) (φ : V ⟶ W) (ψ : W ⟶ X) :
    T.catCenterAct Θ V W (f ⊗ₜ[k] φ) ≫ T.catCenterAct Θ W X (g ⊗ₜ[k] ψ) =
      T.catCenterAct Θ V X ((f * g) ⊗ₜ[k] (φ ≫ ψ)) := by
  rw [catCenterAct_tmul, catCenterAct_tmul, catCenterAct_tmul, map_mul, T.map_comp]
  ext Y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, CatCenter.mul_app]
  congr 1
  exact (CatCenter.naturality_assoc (Θ f) ((T.map ψ).app Y) _).symm

/-- The action on the identity of the tensor unit is intertwined with `Θ f` by the lax unit `ε`
of `T`. -/
theorem ε_comp_catCenterAct_tensorUnit [MonoidalCategory R] [T.LaxMonoidal] (f : E) :
    ε T ≫ T.catCenterAct Θ (𝟙_ R) (𝟙_ R) (f ⊗ₜ[k] 𝟙 (𝟙_ R)) = (Θ f).asHom ≫ ε T := by
  rw [catCenterAct_tmul, T.map_id, Category.id_comp]
  ext Y
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app]
  exact CatCenter.naturality (Θ f) ((ε T).app Y)

/-- On the tensor unit, the action is the conjugate of `Θ f` by the unit isomorphism of `T`. -/
theorem catCenterAct_tensorUnit [MonoidalCategory R] [T.Monoidal] (f : E) :
    T.catCenterAct Θ (𝟙_ R) (𝟙_ R) (f ⊗ₜ[k] 𝟙 (𝟙_ R)) =
      (εIso T).inv ≫ (Θ f).asHom ≫ (εIso T).hom := by
  have h := ε_comp_catCenterAct_tensorUnit T Θ f
  rw [← Functor.Monoidal.εIso_hom] at h
  exact (Iso.eq_inv_comp _).2 h

/-- The action is compatible with the tensor product of morphisms, when `Θ f` commutes with
`T Y`. -/
theorem catCenterAct_tensorHom [MonoidalCategory R] [T.LaxMonoidal] {Y : R} (f g : E)
    (φ : V ⟶ W) (ψ : X ⟶ Y)
    (hf : ∀ Z : C, (T.obj Y).map ((Θ f).app Z) = (Θ f).app ((T.obj Y).obj Z)) :
    (T.catCenterAct Θ V W (f ⊗ₜ[k] φ) ⊗ₘ T.catCenterAct Θ X Y (g ⊗ₜ[k] ψ)) ≫ μ T W Y =
      μ T V X ≫ T.catCenterAct Θ (V ⊗ X) (W ⊗ Y) ((f * g) ⊗ₜ[k] (φ ⊗ₘ ψ)) := by
  -- The coefficients act after `T φ` and `T ψ`, and they pass `μ` together.
  have h : (Functor.whiskerLeft (T.obj W) (Θ f).asHom ⊗ₘ
      Functor.whiskerLeft (T.obj Y) (Θ g).asHom) ≫ μ T W Y =
        μ T W Y ≫ Functor.whiskerLeft (T.obj (W ⊗ Y)) (Θ (f * g)).asHom := by
    ext M
    have hμ := (CatCenter.naturality (Θ f * Θ g) ((μ T W Y).app M)).symm
    rw [CatCenter.mul_app _ _ ((T.obj W ⊗ T.obj Y).obj M), CatCenter.mul_app'] at hμ
    simpa [MonoidalCategory.tensorHom_def, hf] using hμ
  simp only [catCenterAct_tmul, ← tensorHom_comp_tensorHom, Category.assoc, h, μ_natural_assoc]

end CategoryTheory.Functor
