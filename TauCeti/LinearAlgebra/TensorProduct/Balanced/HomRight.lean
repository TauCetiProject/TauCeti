/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor

/-!
# The right module `Hom_R(N, E)`

Let `A` be an algebra over a commutative ring `R` and `N` a left `A`-module, an `R`-module through
`algebraMap R A` (`TauCeti.BalancedTensorProduct.moduleLeft`). For an `R`-module `E`, the `R`-linear
maps `N →ₗ[R] E` (`TauCeti.BalancedTensorProduct.homRightObjAddEquiv`) form a right `A`-module,
on which `a` acts by precomposition with `a • -`:
`(f · a)(n) = f(a n)` (`TauCeti.BalancedTensorProduct.homRight_obj_smul_apply`). With
postcomposition on morphisms this is the functor
`TauCeti.BalancedTensorProduct.homRight R A N : ModuleCat R ⥤ ModuleCat Aᵐᵒᵖ`, `E ↦ Hom_R(N, E)`.
It is the coefficient module in the duality between `Tor` and `Ext` over `A`
(`TauCeti.balancedTorExtDualityLinearEquiv`). Over the one-object category `SingleObj Aᵐᵒᵖ`, it
corresponds to the dual of the module corresponding to `N`
(`TauCeti.BalancedTensorProduct.homRightSingleObjIso`).

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. II, §5,
  and Ch. VI, §5, p. 119, for the right module `Hom_Γ(B, C)` of a `(Λ, Γ)`-bimodule `B`.
-/

public section

noncomputable section

open CategoryTheory Opposite MulOpposite

universe v u t

namespace TauCeti.BalancedTensorProduct

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

variable (A) in
/-- For a left `A`-module `N` on which `R` acts compatibly and an `R`-module `E`, precomposition
with the action of `A` makes `Hom_R(N, E)` a right `A`-module: `(op a • f) n = f (a • n)`. -/
@[instance_reducible]
def homRightModule (N : Type*) [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (E : Type*) [AddCommGroup E] [Module R E] : Module Aᵐᵒᵖ (N →ₗ[R] E) :=
  inferInstanceAs (Module (DomMulAct A) (N →ₗ[R] E))

variable (A) in
/-- In `Hom_R(N, E)`, the scalar `a : Aᵐᵒᵖ` acts by precomposition with `a.unop • -`. -/
theorem homRightModule_smul_apply (N : Type*) [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] (E : Type*) [AddCommGroup E] [Module R E] (a : Aᵐᵒᵖ) (f : N →ₗ[R] E)
    (n : N) :
    letI := homRightModule R A N E
    (a • f : N →ₗ[R] E) n = f (a.unop • n) :=
  (rfl)

attribute [local instance] moduleLeft isScalarTower_moduleLeft homRightModule

variable (A) in
/-- **`Hom_R(N, -)`.** For a left `A`-module `N`, the functor from `R`-modules to right
`A`-modules sending `E` to `Hom_R(N, E)`, on which `A` acts by precomposition
(`homRightModule`), and a linear map to postcomposition with it. -/
def homRight (N : ModuleCat.{v} A) : ModuleCat.{v} R ⥤ ModuleCat.{v} Aᵐᵒᵖ where
  obj E := ModuleCat.of Aᵐᵒᵖ (N →ₗ[R] E)
  map g := ModuleCat.ofHom
    { toFun f := g.hom ∘ₗ f
      map_add' f f' := LinearMap.comp_add f f' g.hom
      map_smul' a f := LinearMap.ext fun n ↦
        (congrArg g.hom (homRightModule_smul_apply R A N _ a f n)).trans
          (homRightModule_smul_apply R A N _ a (g.hom ∘ₗ f) n).symm }
  map_id _ := (rfl)
  map_comp _ _ := (rfl)

/-- The elements of `Hom_R(N, E)` are the `R`-linear maps `N →ₗ[R] E`, compatibly with
addition. -/
def homRightObjAddEquiv (N : ModuleCat.{v} A) (E : ModuleCat.{v} R) :
    (homRight R A N).obj E ≃+ (N →ₗ[R] E) :=
  AddEquiv.refl _

/-- An element of `Hom_R(N, E)` is a function from `N` to `E`, through `homRightObjAddEquiv`. -/
instance (N : ModuleCat.{v} A) (E : ModuleCat.{v} R) :
    CoeFun ((homRight R A N).obj E) fun _ ↦ N → E where
  coe f := homRightObjAddEquiv R N E f

/-- Two elements of `Hom_R(N, E)` agree if they agree at every element of `N`. -/
@[ext]
theorem homRight_obj_ext {N : ModuleCat.{v} A} {E : ModuleCat.{v} R}
    {f g : (homRight R A N).obj E} (h : ∀ n, f n = g n) : f = g :=
  (homRightObjAddEquiv R N E).injective (LinearMap.ext h)

/-- In `Hom_R(N, E)`, the scalar `a : Aᵐᵒᵖ` acts by precomposition with `a.unop • -`. -/
@[simp]
theorem homRight_obj_smul_apply (N : ModuleCat.{v} A) (E : ModuleCat.{v} R) (a : Aᵐᵒᵖ)
    (f : (homRight R A N).obj E) (n : N) : (a • f) n = f (a.unop • n) :=
  (rfl)

/-- Addition in `Hom_R(N, E)` is pointwise. Not `@[simp]`: `map_add` and `LinearMap.add_apply`
already reduce `(f + g) n`, the coercion being through `homRightObjAddEquiv`. -/
theorem homRight_obj_add_apply (N : ModuleCat.{v} A) (E : ModuleCat.{v} R)
    (f g : (homRight R A N).obj E) (n : N) : (f + g) n = f n + g n :=
  (rfl)

/-- `Hom_R(N, -)` acts on maps by postcomposition. -/
@[simp]
theorem homRight_map_hom_apply_apply (N : ModuleCat.{v} A) {E E' : ModuleCat.{v} R} (g : E ⟶ E')
    (f : (homRight R A N).obj E) (n : N) : ((homRight R A N).map g).hom f n = g.hom (f n) :=
  (rfl)

end TauCeti.BalancedTensorProduct
