/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# The balanced tensor product as a bifunctor on module categories

For an algebra `A` over a commutative ring `R`, the balanced tensor product `M ⊗_A N` of a right
`A`-module `M` and a left `A`-module `N` is an `R`-module, functorial in both factors. This file
packages it as the bifunctor `TauCeti.BalancedTensorProduct.functor R A`, from
`ModuleCat Aᵐᵒᵖ` and `ModuleCat A` to `ModuleCat R`, additive in each variable.

A module in `ModuleCat A` carries no `R`-module structure of its own. The factors are made
`R`-modules through `algebraMap R A` (`TauCeti.BalancedTensorProduct.moduleLeft`) and
`algebraMap R Aᵐᵒᵖ` (`TauCeti.BalancedTensorProduct.moduleRight`), so that the `R`-action on
`M ⊗_A N` is the action of `R` through `A` on either factor.

Deriving this bifunctor in the left-module variable gives `Tor` over `A`
(C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2, p. 58).
-/

public section

open CategoryTheory MulOpposite

universe v u t

namespace TauCeti.BalancedTensorProduct

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

/-- A right `A`-module is an `R`-module through `algebraMap R Aᵐᵒᵖ`. -/
@[instance_reducible]
def moduleRight (M : ModuleCat.{v} Aᵐᵒᵖ) : Module R M :=
  Module.compHom M (algebraMap R Aᵐᵒᵖ)

/-- A left `A`-module is an `R`-module through `algebraMap R A`. -/
@[instance_reducible]
def moduleLeft (N : ModuleCat.{v} A) : Module R N :=
  Module.compHom N (algebraMap R A)

theorem moduleRight_smul (M : ModuleCat.{v} Aᵐᵒᵖ) (r : R) (m : M) :
    letI := moduleRight R M
    r • m = algebraMap R Aᵐᵒᵖ r • m :=
  (rfl)

theorem moduleLeft_smul (N : ModuleCat.{v} A) (r : R) (n : N) :
    letI := moduleLeft R N
    r • n = algebraMap R A r • n :=
  (rfl)

theorem isScalarTower_moduleRight (M : ModuleCat.{v} Aᵐᵒᵖ) :
    letI := moduleRight R M
    IsScalarTower R Aᵐᵒᵖ M :=
  letI := moduleRight R M
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

theorem isScalarTower_moduleLeft (N : ModuleCat.{v} A) :
    letI := moduleLeft R N
    IsScalarTower R A N :=
  letI := moduleLeft R N
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The balanced tensor product `M ⊗_A N` of modules in `ModuleCat`, as an object of
`ModuleCat R`. -/
abbrev tensorObj (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) : ModuleCat.{v} R :=
  letI := moduleRight R M
  letI := moduleLeft R N
  ModuleCat.of R (BalancedTensorProduct R A M N)

/-- The balanced tensor product `f ⊗_A g` of a map of right modules and a map of left modules,
as a morphism of `ModuleCat R`. -/
def tensorHom {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A} (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj R M N ⟶ tensorObj R M' N' :=
  letI := moduleRight R M
  letI := moduleRight R M'
  letI := moduleLeft R N
  letI := moduleLeft R N'
  haveI := isScalarTower_moduleRight R M
  haveI := isScalarTower_moduleRight R M'
  haveI := isScalarTower_moduleLeft R N
  haveI := isScalarTower_moduleLeft R N'
  ModuleCat.ofHom (map (f.hom.restrictScalars R) (g.hom.restrictScalars R)
    (fun a m ↦ f.hom.map_smul (op a) m) (fun a n ↦ g.hom.map_smul a n))

@[simp]
theorem tensorHom_tmul {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A} (f : M ⟶ M')
    (g : N ⟶ N') (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleRight R M'
    letI := moduleLeft R N
    letI := moduleLeft R N'
    tensorHom R f g (tmul R A m n) = tmul R A (f m) (g n) :=
  letI := moduleRight R M
  letI := moduleRight R M'
  letI := moduleLeft R N
  letI := moduleLeft R N'
  map_tmul _ _ (fun a m ↦ f.hom.map_smul (op a) m) (fun a n ↦ g.hom.map_smul a n) m n

/-- The underlying group homomorphism of `f ⊗_A g` sends `m ⊗ n` to `f m ⊗ g n`. -/
theorem forget₂_map_tensorHom_tmul {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A}
    (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleRight R M'
    letI := moduleLeft R N
    letI := moduleLeft R N'
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (tensorHom R f g) (tmul R A m n) =
      tmul R A (f m) (g n) := by
  rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply]
  exact tensorHom_tmul R f g m n

/-- Morphisms out of a balanced tensor product in `ModuleCat R` agree if they agree on pure
tensors. -/
@[ext]
theorem tensorObj_hom_ext {M : ModuleCat.{v} Aᵐᵒᵖ} {N : ModuleCat.{v} A} {P : ModuleCat.{v} R}
    {φ ψ : tensorObj R M N ⟶ P} :
    letI := moduleRight R M
    letI := moduleLeft R N
    (∀ (m : M) (n : N), φ (tmul R A m n) = ψ (tmul R A m n)) → φ = ψ :=
  letI := moduleRight R M
  letI := moduleLeft R N
  fun h ↦ ModuleCat.hom_ext (hom_ext h)

@[simp]
theorem tensorHom_id (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    tensorHom R (𝟙 M) (𝟙 N) = 𝟙 (tensorObj R M N) :=
  tensorObj_hom_ext R fun m n ↦ by
    rw [tensorHom_tmul, ModuleCat.id_apply, ModuleCat.id_apply, ModuleCat.id_apply]

@[reassoc, simp]
theorem tensorHom_comp {M M' M'' : ModuleCat.{v} Aᵐᵒᵖ} {N N' N'' : ModuleCat.{v} A}
    (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    tensorHom R (f ≫ f') (g ≫ g') = tensorHom R f g ≫ tensorHom R f' g' :=
  tensorObj_hom_ext R fun m n ↦ by
    rw [ModuleCat.comp_apply, tensorHom_tmul, tensorHom_tmul, tensorHom_tmul,
      ModuleCat.comp_apply, ModuleCat.comp_apply]

theorem tensorHom_add_left {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A}
    (f₁ f₂ : M ⟶ M') (g : N ⟶ N') :
    tensorHom R (f₁ + f₂) g = tensorHom R f₁ g + tensorHom R f₂ g :=
  letI := moduleRight R M'
  letI := moduleLeft R N'
  tensorObj_hom_ext R fun m n ↦ by
    rw [tensorHom_tmul]
    simp only [ModuleCat.hom_add, LinearMap.add_apply, add_tmul]
    rw [tensorHom_tmul, tensorHom_tmul]

theorem tensorHom_add_right {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A}
    (f : M ⟶ M') (g₁ g₂ : N ⟶ N') :
    tensorHom R f (g₁ + g₂) = tensorHom R f g₁ + tensorHom R f g₂ :=
  letI := moduleRight R M'
  letI := moduleLeft R N'
  tensorObj_hom_ext R fun m n ↦ by
    rw [tensorHom_tmul]
    simp only [ModuleCat.hom_add, LinearMap.add_apply, tmul_add]
    rw [tensorHom_tmul, tensorHom_tmul]

/-- Group homomorphisms out of the underlying abelian group of a balanced tensor product agree if
they agree on pure tensors. -/
theorem forget₂_tensorObj_hom_ext {M : ModuleCat.{v} Aᵐᵒᵖ} {N : ModuleCat.{v} A}
    {X : AddCommGrpCat.{v}}
    {φ ψ : (forget₂ (ModuleCat.{v} R) AddCommGrpCat).obj (tensorObj R M N) ⟶ X} :
    letI := moduleRight R M
    letI := moduleLeft R N
    (∀ (m : M) (n : N), φ (tmul R A m n) = ψ (tmul R A m n)) → φ = ψ := by
  let := moduleRight R M
  let := moduleLeft R N
  intro h
  ext z
  induction z using induction_on with
  | ht m n => exact h m n
  | ha x y hx hy => rw [map_add, map_add, hx, hy]

variable (A) in
/-- The balanced tensor product `M ⊗_A N` as a bifunctor
`ModuleCat Aᵐᵒᵖ ⥤ ModuleCat A ⥤ ModuleCat R`. -/
-- Exposed so that its values compute to `tensorObj` and `tensorHom`.
@[expose]
def functor : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModuleCat.{v} A ⥤ ModuleCat.{v} R where
  obj M :=
    { obj N := tensorObj R M N
      map g := tensorHom R (𝟙 M) g
      map_id N := tensorHom_id R M N
      map_comp g g' := by rw [← tensorHom_comp, Category.id_comp] }
  map f :=
    { app N := tensorHom R f (𝟙 N)
      naturality _ _ g := by
        dsimp only
        rw [← tensorHom_comp, ← tensorHom_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id M := by
    ext N : 2
    exact tensorHom_id R M N
  map_comp f f' := by
    ext N : 2
    dsimp only [NatTrans.comp_app]
    rw [← tensorHom_comp, Category.id_comp]

@[simp]
theorem functor_obj_obj (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functor R A).obj M).obj N = tensorObj R M N :=
  (rfl)

@[simp]
theorem functor_obj_map (M : ModuleCat.{v} Aᵐᵒᵖ) {N N' : ModuleCat.{v} A} (g : N ⟶ N') :
    ((functor R A).obj M).map g = tensorHom R (𝟙 M) g :=
  (rfl)

@[simp]
theorem functor_map_app {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M') (N : ModuleCat.{v} A) :
    ((functor R A).map f).app N = tensorHom R f (𝟙 N) :=
  (rfl)

/-- The balanced tensor product with a fixed right module is additive in the left module. -/
instance (M : ModuleCat.{v} Aᵐᵒᵖ) : ((functor R A).obj M).Additive where
  map_add {N N' g₁ g₂} := tensorHom_add_right (N := N) (N' := N') R (𝟙 M) g₁ g₂

open scoped ModuleCat.Algebra in
/-- The balanced tensor product with a fixed right module is `R`-linear in the left module, for
the `R`-linear structure of `ModuleCat A` given by the `R`-algebra structure of `A`. -/
instance (M : ModuleCat.{v} Aᵐᵒᵖ) : ((functor R A).obj M).Linear R where
  map_smul {N N'} g r := by
    refine tensorObj_hom_ext R fun m n ↦ ?_
    -- Both sides are `r • (m ⊗ g n)`: under `ModuleCat.Algebra`, `r • g` sends `n` to `r • g n`,
    -- and `tmul_smul` moves `r` out of the balanced tensor product.
    exact ((tensorHom_tmul R (𝟙 M) (r • g) m n).trans (tmul_smul R A r (𝟙 M m) (g n))).trans
      (congrArg (r • ·) (tensorHom_tmul R (𝟙 M) g m n).symm)

/-- The balanced tensor product is additive in the right module. -/
instance : (functor.{v} R A).Additive where
  map_add {M M' f₁ f₂} := by
    ext N : 2
    exact tensorHom_add_left (M := M) (M' := M') R f₁ f₂ (𝟙 N)

/-- The balanced tensor product with a fixed left module is additive in the right module. -/
instance (N : ModuleCat.{v} A) : ((functor R A).flip.obj N).Additive where
  map_add {M M' f₁ f₂} := tensorHom_add_left (M := M) (M' := M') R f₁ f₂ (𝟙 N)

end TauCeti.BalancedTensorProduct
