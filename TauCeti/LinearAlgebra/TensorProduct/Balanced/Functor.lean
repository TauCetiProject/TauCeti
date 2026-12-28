/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.Linear.FunctorCategory
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.ChangeBase
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# The balanced tensor product as a bifunctor on module categories

For an algebra `A` over a commutative ring `R`, the balanced tensor product `M ⊗_A N` of a right
`A`-module `M` and a left `A`-module `N` is an `R`-module, functorial in both factors. This file
packages it as the bifunctor `TauCeti.BalancedTensorProduct.functor R A`, from
`ModuleCat Aᵐᵒᵖ` and `ModuleCat A` to `ModuleCat R`, additive in each variable.

A module in `ModuleCat A` carries no `R`-module structure of its own. The factors are made
`R`-modules through `algebraMap R A` (`TauCeti.BalancedTensorProduct.moduleLeft`) and
`algebraMap R Aᵐᵒᵖ` (`TauCeti.BalancedTensorProduct.moduleRight`), so that the `R`-action on
`M ⊗_A N` is the action of `R` through `A` on either factor. If the factors have compatible
`R`-module structures of their own, the result is the same
(`TauCeti.BalancedTensorProduct.tensorObjIsoOfLinearEquiv`). Forgetting this `R`-action, the
underlying abelian group of `M ⊗_A N` is the balanced tensor product formed over `ℤ`
(`TauCeti.BalancedTensorProduct.tensorObjForgetIntIso`). Consequently, any bifunctor to abelian
groups whose values are identified with these `ℤ`-forms, naturally in both modules, is the
abelian-group-valued balanced tensor product bifunctor
(`TauCeti.BalancedTensorProduct.functorForgetIsoOfIntIso`). More generally, for a map `R → R'` of
commutative rings over which `A` is an algebra compatibly, restricting the scalars of the bifunctor
formed over `R'` gives the bifunctor formed over `R`
(`TauCeti.BalancedTensorProduct.functorRestrictScalarsIso`).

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

section LinearEquiv

variable {X : ModuleCat.{v} Aᵐᵒᵖ} {Y : ModuleCat.{v} A} {M N : Type v}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- An equivalence of right `A`-modules is `R`-linear for
`TauCeti.BalancedTensorProduct.moduleRight` and a compatible `R`-module structure. -/
private def moduleRightEquiv (e : X ≃ₗ[Aᵐᵒᵖ] M) :
    letI := moduleRight R X
    X ≃ₗ[R] M :=
  letI := moduleRight R X
  haveI := isScalarTower_moduleRight R X
  e.restrictScalars R

/-- An equivalence of left `A`-modules is `R`-linear for
`TauCeti.BalancedTensorProduct.moduleLeft` and a compatible `R`-module structure. -/
private def moduleLeftEquiv (e : Y ≃ₗ[A] N) :
    letI := moduleLeft R Y
    Y ≃ₗ[R] N :=
  letI := moduleLeft R Y
  haveI := isScalarTower_moduleLeft R Y
  e.restrictScalars R

/-- For modules `M` and `N` with compatible `R`-module structures of their own, equivalences of
`A`-modules `X ≃ M` and `Y ≃ N` identify the balanced tensor product of the objects `X` and `Y`
with the one of `M` and `N`, formed with the given `R`-module structures. -/
noncomputable def tensorObjIsoOfLinearEquiv (e : X ≃ₗ[Aᵐᵒᵖ] M) (e' : Y ≃ₗ[A] N) :
    tensorObj R X Y ≅ ModuleCat.of R (BalancedTensorProduct R A M N) :=
  letI := moduleRight R X
  letI := moduleLeft R Y
  (congr (moduleRightEquiv R e) (moduleLeftEquiv R e') (fun a m ↦ e.map_smul (op a) m)
    fun a n ↦ e'.map_smul a n).toModuleIso

@[simp]
theorem tensorObjIsoOfLinearEquiv_hom_tmul (e : X ≃ₗ[Aᵐᵒᵖ] M) (e' : Y ≃ₗ[A] N) (x : X) (y : Y) :
    letI := moduleRight R X
    letI := moduleLeft R Y
    (tensorObjIsoOfLinearEquiv R e e').hom (tmul R A x y) = tmul R A (e x) (e' y) :=
  letI := moduleRight R X
  letI := moduleLeft R Y
  congr_tmul (moduleRightEquiv R e) (moduleLeftEquiv R e') (fun a m ↦ e.map_smul (op a) m)
    (fun a n ↦ e'.map_smul a n) x y

@[simp]
theorem tensorObjIsoOfLinearEquiv_inv_tmul (e : X ≃ₗ[Aᵐᵒᵖ] M) (e' : Y ≃ₗ[A] N) (m : M) (n : N) :
    letI := moduleRight R X
    letI := moduleLeft R Y
    (tensorObjIsoOfLinearEquiv R e e').inv (tmul R A m n) = tmul R A (e.symm m) (e'.symm n) :=
  letI := moduleRight R X
  letI := moduleLeft R Y
  congr_symm_tmul (moduleRightEquiv R e) (moduleLeftEquiv R e') (fun a m ↦ e.map_smul (op a) m)
    (fun a n ↦ e'.map_smul a n) m n

/-- The identification `tensorObjIsoOfLinearEquiv` is natural in both modules: if `g` and `h`
correspond to the linear maps `f` and `f'`, then `g ⊗_A h` corresponds to `f ⊗_A f'`. -/
@[reassoc]
theorem tensorObjIsoOfLinearEquiv_hom_naturality {X' : ModuleCat.{v} Aᵐᵒᵖ} {Y' : ModuleCat.{v} A}
    {M' N' : Type v} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M']
    [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']
    (e₁ : X ≃ₗ[Aᵐᵒᵖ] M) (e₁' : Y ≃ₗ[A] N) (e₂ : X' ≃ₗ[Aᵐᵒᵖ] M') (e₂' : Y' ≃ₗ[A] N')
    {g : X ⟶ X'} {h : Y ⟶ Y'} {f : M →ₗ[Aᵐᵒᵖ] M'} {f' : N →ₗ[A] N'}
    (hg : ∀ x, e₂ (g x) = f (e₁ x)) (hh : ∀ y, e₂' (h y) = f' (e₁' y)) :
    tensorHom R g h ≫ (tensorObjIsoOfLinearEquiv R e₂ e₂').hom =
      (tensorObjIsoOfLinearEquiv R e₁ e₁').hom ≫ ModuleCat.ofHom
        (map (f.restrictScalars R) (f'.restrictScalars R) (fun a m ↦ f.map_smul (op a) m)
          (fun a n ↦ f'.map_smul a n)) :=
  tensorObj_hom_ext R fun x y ↦ by
    let := moduleRight R X
    let := moduleRight R X'
    let := moduleLeft R Y
    let := moduleLeft R Y'
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, tensorHom_tmul,
      tensorObjIsoOfLinearEquiv_hom_tmul, tensorObjIsoOfLinearEquiv_hom_tmul, hg, hh]
    exact (map_tmul (f.restrictScalars R) (f'.restrictScalars R) _ _ (e₁ x) (e₁' y)).symm

end LinearEquiv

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

/-- The underlying abelian group of `M ⊗_A N` formed over `R` is the one formed over `ℤ`. -/
noncomputable def tensorObjForgetIntIso (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (tensorObj R M N) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ A M N) :=
  letI := moduleRight R M
  letI := moduleLeft R N
  haveI := isScalarTower_moduleRight R M
  haveI := isScalarTower_moduleLeft R N
  ((changeBaseLinearEquiv ℤ R (A := A) (M := M) (N := N)).toAddEquiv.trans
    (RestrictScalars.addEquiv ℤ R _)).symm.toAddCommGrpIso

-- Apply the pure-tensor rule before `simp` rewrites the forgetful functor in its left-hand side.
/-- The comparison `tensorObjForgetIntIso` preserves pure tensors. -/
@[simp↓]
theorem tensorObjForgetIntIso_hom_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (m : M)
    (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    (tensorObjForgetIntIso R M N).hom (tmul R A m n) = tmul ℤ A m n := by
  let := moduleRight R M
  let := moduleLeft R N
  have := isScalarTower_moduleRight R M
  have := isScalarTower_moduleLeft R N
  simp [tensorObjForgetIntIso]

/-- The inverse comparison `tensorObjForgetIntIso` preserves pure tensors. -/
@[simp↓]
theorem tensorObjForgetIntIso_inv_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (m : M)
    (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    (tensorObjForgetIntIso R M N).inv (tmul ℤ A m n) = tmul R A m n := by
  let := moduleRight R M
  let := moduleLeft R N
  exact (congrArg (tensorObjForgetIntIso R M N).inv
    (tensorObjForgetIntIso_hom_tmul R M N m n)).symm.trans
      ((tensorObjForgetIntIso R M N).hom_inv_id_apply _)

/-- The comparison `tensorObjForgetIntIso` is natural in both modules: it carries `f ⊗_A g` formed
over `R` to `f ⊗_A g` formed over `ℤ`. -/
@[reassoc]
theorem tensorObjForgetIntIso_hom_naturality {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A}
    (f : M ⟶ M') (g : N ⟶ N') :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (tensorHom R f g) ≫
        (tensorObjForgetIntIso R M' N').hom =
      (tensorObjForgetIntIso R M N).hom ≫ AddCommGrpCat.ofHom
        (map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
          (fun a m ↦ f.hom.map_smul (op a) m) (fun a n ↦ g.hom.map_smul a n)).toAddMonoidHom := by
  refine forget₂_tensorObj_hom_ext R fun m n ↦ ?_
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, forget₂_map_tensorHom_tmul,
    tensorObjForgetIntIso_hom_tmul, tensorObjForgetIntIso_hom_tmul]
  exact (map_tmul (A := A) (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ) _ _ m n).symm

/-- The map `f ⊗_A g` formed over `R` is a monomorphism exactly when the one formed over `ℤ` is
injective. -/
theorem mono_tensorHom_iff {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A} (f : M ⟶ M')
    (g : N ⟶ N') : Mono (tensorHom R f g) ↔ Function.Injective
      (map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
        (fun a m ↦ f.hom.map_smul (op a) m) (fun a n ↦ g.hom.map_smul a n)) := by
  rw [← (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mono_map_iff_mono,
    ← mono_comp_iff_of_mono _ (tensorObjForgetIntIso R M' N').hom,
    tensorObjForgetIntIso_hom_naturality, mono_comp_iff_of_isIso, AddCommGrpCat.mono_iff_injective]
  -- The function underlying `AddCommGrpCat.ofHom f.toAddMonoidHom` is that of `f`.
  exact Iff.rfl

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

/-- The balanced tensor product is additive in the right module. -/
instance : (functor.{v} R A).Additive where
  map_add {M M' f₁ f₂} := by
    ext N : 2
    exact tensorHom_add_left (M := M) (M' := M') R f₁ f₂ (𝟙 N)

/-- The balanced tensor product with a fixed left module is additive in the right module. -/
instance (N : ModuleCat.{v} A) : ((functor R A).flip.obj N).Additive where
  map_add {M M' f₁ f₂} := tensorHom_add_left (M := M) (M' := M') R f₁ f₂ (𝟙 N)

section Linear

open scoped ModuleCat.Algebra

/-- The balanced tensor product with a fixed right module is `R`-linear in the left module, for
the `R`-linear structure `ModuleCat.Algebra.instLinear` of `ModuleCat A`, where `R` acts through
`algebraMap R A`. -/
instance (M : ModuleCat.{v} Aᵐᵒᵖ) : ((functor R A).obj M).Linear R where
  map_smul {N N'} g r := tensorObj_hom_ext R fun m n ↦ by
    let := moduleRight R M
    let := moduleLeft R N'
    -- Multiplying by `r` in `N'` is the action of `algebraMap R A r`, which is how `moduleLeft`
    -- lets `R` act on `N'`.
    exact (tensorHom_tmul R (𝟙 M) (r • g) m n).trans ((tmul_smul R A r m (g n)).trans
      (congrArg (r • ·) (tensorHom_tmul R (𝟙 M) g m n).symm))

/-- The balanced tensor product is `R`-linear in the right module, for the `R`-linear structure
`ModuleCat.Algebra.instLinear` of `ModuleCat Aᵐᵒᵖ`, where `R` acts through `algebraMap R Aᵐᵒᵖ`. -/
instance : (functor.{v} R A).Linear R where
  map_smul {M M'} f r := by
    ext N : 2
    refine tensorObj_hom_ext R fun m n ↦ ?_
    let := moduleRight R M'
    let := moduleLeft R N
    -- Multiplying by `r` in `M'` is the action of `algebraMap R Aᵐᵒᵖ r`, which is how
    -- `moduleRight` lets `R` act on `M'`.
    exact (tensorHom_tmul R (r • f) (𝟙 N) m n).trans ((smul_tmul R A r (f m) n).trans
      (congrArg (r • ·) (tensorHom_tmul R f (𝟙 N) m n).symm))

/-- The balanced tensor product with a fixed left module is `R`-linear in the right module, for the
`R`-linear structure `ModuleCat.Algebra.instLinear` of `ModuleCat Aᵐᵒᵖ`: it is `functor R A`, which
is `R`-linear, followed by evaluation at `N`. -/
instance (N : ModuleCat.{v} A) : ((functor R A).flip.obj N).Linear R := by
  rw [← comp_evaluation]
  infer_instance

end Linear

section OfIntIso

variable {R} (G : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModuleCat.{v} A ⥤ AddCommGrpCat.{v})
  (φ : ∀ M N, (G.obj M).obj N ≅ AddCommGrpCat.of (BalancedTensorProduct ℤ A M N))
  (hφ : ∀ {M M' : ModuleCat.{v} Aᵐᵒᵖ} {N N' : ModuleCat.{v} A} (f : M ⟶ M') (g : N ⟶ N'),
    (G.map f).app N ≫ (G.obj M').map g ≫ (φ M' N').hom = (φ M N).hom ≫ AddCommGrpCat.ofHom
      (map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
        (fun a m ↦ f.hom.map_smul (op a) m) (fun a n ↦ g.hom.map_smul a n)).toAddMonoidHom)

include hφ

/-- The comparisons `tensorObjForgetIntIso R M N ≪≫ (φ M N).symm` are natural in both modules. -/
private theorem forgetIntIso_trans_symm_hom_naturality {M M' : ModuleCat.{v} Aᵐᵒᵖ}
    {N N' : ModuleCat.{v} A} (f : M ⟶ M') (g : N ⟶ N') :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (tensorHom R f g) ≫
        (tensorObjForgetIntIso R M' N' ≪≫ (φ M' N').symm).hom =
      (tensorObjForgetIntIso R M N ≪≫ (φ M N).symm).hom ≫ (G.map f).app N ≫ (G.obj M').map g := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    tensorObjForgetIntIso_hom_naturality_assoc, Category.assoc, cancel_epi, Iso.comp_inv_eq]
  simp only [Category.assoc, hφ, Iso.inv_hom_id_assoc]

variable (R)

/-- A bifunctor `G` to abelian groups whose values are identified with the balanced tensor
products formed over `ℤ`, naturally in both modules, is the abelian-group-valued balanced tensor
product bifunctor formed over `R`: its components are
`tensorObjForgetIntIso R M N ≪≫ (φ M N).symm`. -/
noncomputable def functorForgetIsoOfIntIso :
    functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅ G :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun N ↦ tensorObjForgetIntIso R M N ≪≫ (φ M N).symm)
      fun g ↦ by
        have h := forgetIntIso_trans_symm_hom_naturality (R := R) G φ hφ (𝟙 M) g
        rw [G.map_id, NatTrans.id_app, Category.id_comp] at h
        simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
          functor_obj_map]
        -- `h` is the goal up to `functor_obj_obj`, which holds by definition.
        exact h)
    fun f ↦ by
      ext N : 2
      have h := forgetIntIso_trans_symm_hom_naturality (R := R) G φ hφ f (𝟙 N)
      rw [(G.obj _).map_id, Category.comp_id] at h
      simp only [NatTrans.comp_app, Functor.comp_map, Functor.whiskeringRight_obj_map,
        Functor.whiskerRight_app, functor_map_app]
      -- `h` is the goal up to `functor_obj_obj`, which holds by definition.
      exact h

@[simp]
theorem functorForgetIsoOfIntIso_hom_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorForgetIsoOfIntIso R G φ hφ).hom.app M).app N =
      (tensorObjForgetIntIso R M N).hom ≫ (φ M N).inv :=
  (rfl)

@[simp]
theorem functorForgetIsoOfIntIso_inv_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorForgetIsoOfIntIso R G φ hφ).inv.app M).app N =
      (φ M N).hom ≫ (tensorObjForgetIntIso R M N).inv :=
  (rfl)

end OfIntIso

section ChangeBase

variable (R' : Type*) [CommRing R'] [Algebra R R'] [Algebra R' A] [IsScalarTower R R' A]

/-- On a right `A`-module, the action of `R` through `A` factors through the action of `R'`. -/
theorem isScalarTower_moduleRight_moduleRight (M : ModuleCat.{v} Aᵐᵒᵖ) :
    letI := moduleRight R M
    letI := moduleRight R' M
    IsScalarTower R R' M :=
  letI := moduleRight R M
  letI := moduleRight R' M
  IsScalarTower.of_algebraMap_smul fun r m ↦ by
    rw [moduleRight_smul, moduleRight_smul, ← IsScalarTower.algebraMap_apply]

/-- On a left `A`-module, the action of `R` through `A` factors through the action of `R'`. -/
theorem isScalarTower_moduleLeft_moduleLeft (N : ModuleCat.{v} A) :
    letI := moduleLeft R N
    letI := moduleLeft R' N
    IsScalarTower R R' N :=
  letI := moduleLeft R N
  letI := moduleLeft R' N
  IsScalarTower.of_algebraMap_smul fun r n ↦ by
    rw [moduleLeft_smul, moduleLeft_smul, ← IsScalarTower.algebraMap_apply]

/-- Changing the ground ring along `R → R'`: restricting the scalars of `M ⊗_A N` formed over `R'`
gives `M ⊗_A N` formed over `R`. The isomorphism sends a pure tensor to the pure tensor of the same
factors. -/
noncomputable def tensorObjRestrictScalarsIso (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    (ModuleCat.restrictScalars.{v} (algebraMap R R')).obj (tensorObj R' M N) ≅
      tensorObj R M N :=
  letI := moduleRight R M
  letI := moduleRight R' M
  letI := moduleLeft R N
  letI := moduleLeft R' N
  haveI := isScalarTower_moduleRight_moduleRight R R' M
  haveI := isScalarTower_moduleLeft_moduleLeft R R' N
  haveI := isScalarTower_moduleRight R' M
  haveI := isScalarTower_moduleLeft R' N
  (algebraMap R R').restrictScalarsIsoOfAddEquiv
    ((RestrictScalars.addEquiv R R' _).symm.trans (changeBaseLinearEquiv R R').symm.toAddEquiv)
    fun r z ↦ by
      rw [AddEquiv.trans_apply, RestrictScalars.addEquiv_symm_map_algebraMap_smul]
      exact (changeBaseLinearEquiv R R').symm.map_smul r _

/-- The ground-ring comparison `tensorObjRestrictScalarsIso` preserves pure tensors. -/
@[simp↓]
theorem tensorObjRestrictScalarsIso_hom_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleRight R' M
    letI := moduleLeft R N
    letI := moduleLeft R' N
    (tensorObjRestrictScalarsIso R R' M N).hom (tmul R' A m n) = tmul R A m n := by
  let := moduleRight R M
  let := moduleRight R' M
  let := moduleLeft R N
  let := moduleLeft R' N
  have := isScalarTower_moduleRight_moduleRight R R' M
  have := isScalarTower_moduleLeft_moduleLeft R R' N
  have := isScalarTower_moduleRight R' M
  have := isScalarTower_moduleLeft R' N
  refine (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _).trans ?_
  simp

/-- The inverse ground-ring comparison `tensorObjRestrictScalarsIso` preserves pure tensors. -/
@[simp↓]
theorem tensorObjRestrictScalarsIso_inv_tmul (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleRight R' M
    letI := moduleLeft R N
    letI := moduleLeft R' N
    (tensorObjRestrictScalarsIso R R' M N).inv (tmul R A m n) = tmul R' A m n := by
  rw [← tensorObjRestrictScalarsIso_hom_tmul R R' M N m n]
  exact (tensorObjRestrictScalarsIso R R' M N).hom_inv_id_apply _

/-- The ground-ring comparison `tensorObjRestrictScalarsIso` is natural in both modules. -/
@[reassoc]
theorem tensorObjRestrictScalarsIso_hom_naturality {M M' : ModuleCat.{v} Aᵐᵒᵖ}
    {N N' : ModuleCat.{v} A} (f : M ⟶ M') (g : N ⟶ N') :
    (ModuleCat.restrictScalars.{v} (algebraMap R R')).map (tensorHom R' f g) ≫
        (tensorObjRestrictScalarsIso R R' M' N').hom =
      (tensorObjRestrictScalarsIso R R' M N).hom ≫ tensorHom R f g := by
  rw [← cancel_epi (tensorObjRestrictScalarsIso R R' M N).inv, Iso.inv_hom_id_assoc]
  refine tensorObj_hom_ext R fun m n ↦ ?_
  let := moduleRight R M
  let := moduleRight R' M
  let := moduleLeft R N
  let := moduleLeft R' N
  let := moduleRight R M'
  let := moduleRight R' M'
  let := moduleLeft R N'
  let := moduleLeft R' N'
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
    tensorObjRestrictScalarsIso_inv_tmul,
    tensorHom_tmul, tensorObjRestrictScalarsIso_hom_tmul, tensorHom_tmul]

/-- **Change of the ground ring.** For a map `R → R'` of commutative rings and an `R'`-algebra `A`
that is an `R`-algebra compatibly, restricting the scalars of the balanced tensor product
bifunctor formed over `R'` gives the one formed over `R`. -/
noncomputable def functorRestrictScalarsIso :
    functor.{v} R' A ⋙
        (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{v} (algebraMap R R')) ≅
      functor.{v} R A :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun N ↦ tensorObjRestrictScalarsIso R R' M N)
      fun g ↦ tensorObjRestrictScalarsIso_hom_naturality R R' (𝟙 M) g)
    fun f ↦ by
      ext N : 2
      exact tensorObjRestrictScalarsIso_hom_naturality R R' f (𝟙 N)

@[simp]
theorem functorRestrictScalarsIso_hom_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso R R').hom.app M).app N =
      (tensorObjRestrictScalarsIso R R' M N).hom :=
  (rfl)

@[simp]
theorem functorRestrictScalarsIso_inv_app_app (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((functorRestrictScalarsIso R R').inv.app M).app N =
      (tensorObjRestrictScalarsIso R R' M N).inv :=
  (rfl)

end ChangeBase

end TauCeti.BalancedTensorProduct
