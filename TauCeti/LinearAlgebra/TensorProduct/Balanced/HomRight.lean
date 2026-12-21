/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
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
(`TauCeti.balancedTorExtDualityLinearEquiv`).

Over the one-object category `SingleObj Aᵐᵒᵖ`, the right module `Hom_R(N, E)` corresponds to the
dual `ModCat.dual R E` of the module corresponding to `N`, whose value is `Hom_R(N, E)` with
precomposition on morphisms (`TauCeti.BalancedTensorProduct.homRightSingleObjIso`). For `R = ℤ`
and `E = ℚ ⧸ ℤ`, composed with the identification of `Hom_ℤ(N, ℚ ⧸ ℤ)` with the character module
`N⁺`, this recovers `ModuleCat.dualSingleObjIso`.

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

section SingleObj

variable {R} (N : ModuleCat.{v} A) (E : ModuleCat.{v} R)

/-- On the values of the module over `SingleObj Aᵐᵒᵖ` corresponding to `N`, the scalar action of
`R` induced by the source is that of `algebraMap R A`. -/
private theorem moduleObj_smul (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (r : R) (n : N) :
    HSMul.hSMul (β := ((moduleCatEquivModCat A).functor.obj N).moduleObj R X) r n = r • n := by
  -- The scalar `r • 𝟙` of `SingleObj Aᵐᵒᵖ` is `op (algebraMap R A r)`, which acts on `N` as
  -- `algebraMap R A r`, by definition the action of `r` through `moduleLeft`.
  refine (AdditiveFunctor.moduleObj_smul R ((moduleCatEquivModCat A).functor.obj N) X r n).trans ?_
  rw [moduleCatEquivModCat_functor_obj_obj_map]
  exact smul_one_smul A r n

/-- `R`-linear maps out of the value of the module over `SingleObj Aᵐᵒᵖ` corresponding to `N` are
`R`-linear maps out of `N`. -/
private def moduleObjHomAddEquiv (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) :
    (((moduleCatEquivModCat A).functor.obj N).moduleObj R X ⟶ E) ≃+ (N →ₗ[R] E) where
  toFun φ :=
    { toFun n := φ.hom n
      map_add' := φ.hom.map_add
      map_smul' r n := (congrArg φ.hom (moduleObj_smul N X r n).symm).trans (φ.hom.map_smul r n) }
  invFun f :=
    letI := AdditiveFunctor.valueModule R ((moduleCatEquivModCat A).functor.obj N) X
    ModuleCat.ofHom
    { toFun n := f n
      map_add' := f.map_add
      map_smul' r n := (congrArg f (moduleObj_smul N X r n)).trans (f.map_smul r n) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- At each object of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, the value of the dual of the module corresponding to
`N` with respect to `E` is `Hom_R(N, E)`. -/
private def dualSingleObjAddEquiv (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) :
    ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X ≃+
      (homRight R A N).obj E :=
  (ModCat.dualValueIso R E _ X).addCommGroupIsoToAddEquiv.trans (moduleObjHomAddEquiv N E X.unop)

private theorem dualSingleObjAddEquiv_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X)
    (n : N) : dualSingleObjAddEquiv N E X g n = (ModCat.dualValueIso R E _ X).hom g n :=
  (rfl)

/-- A morphism `f` of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, that is a scalar `a : Aᵐᵒᵖ`, acts on the dual by
precomposing the corresponding linear maps with `a.unop • -`. -/
private theorem dualSingleObjAddEquiv_map {X Y : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (g : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X)
    (n : N) :
    dualSingleObjAddEquiv N E Y (((ModCat.dual R E).obj (op _)).obj.map f g) n =
      dualSingleObjAddEquiv N E X g (unop f.unop.unop • n) := by
  rw [dualSingleObjAddEquiv_apply, dualSingleObjAddEquiv_apply]
  -- As in `ModuleCat.dualSingleObjIso`, the carriers of `AdditiveFunctor.moduleObj` and of `N`
  -- agree only up to unfolding, so the steps are chained by unification instead of rewriting.
  exact (ConcreteCategory.congr_hom (ModCat.dual_obj_map_apply R E _ f g) n).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg _ (ConcreteCategory.congr_hom
        (moduleCatEquivModCat_functor_obj_obj_map A N f.unop) n)

/-- **The dual over `SingleObj Aᵐᵒᵖ` is `Hom_R(N, E)`.** Over the one-object category
`SingleObj Aᵐᵒᵖ`, the dual with respect to an `R`-module `E` of the module corresponding to a left
`A`-module `N` is the right module corresponding to `Hom_R(N, E)`. -/
def homRightSingleObjIso :
    (ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N)) ≅
      (moduleCatMulOppositeEquivModCatOp A).functor.obj ((homRight R A N).obj E) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun X ↦ (dualSingleObjAddEquiv N E X).toAddCommGrpIso) fun {X _} f ↦ by
      ext g
      refine homRight_obj_ext R fun n ↦ ?_
      rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      exact (dualSingleObjAddEquiv_map N E f g n).trans
        (homRight_obj_smul_apply R N E _ (dualSingleObjAddEquiv N E X g) n).symm)

/-- The component of `homRightSingleObjIso N E` at `X` sends `g` to the linear map
`(ModCat.dualValueIso R E _ X).hom g`, read as a map out of `N`. -/
@[simp]
theorem homRightSingleObjIso_hom_hom_app_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat A).functor.obj N))).obj.obj X)
    (n : N) :
    homRightObjAddEquiv R N E ((homRightSingleObjIso N E).hom.hom.app X g) n =
      (ModCat.dualValueIso R E _ X).hom g n :=
  (rfl)

/-- The component of the inverse of `homRightSingleObjIso N E` at `X` sends `f : Hom_R(N, E)` to
the element of the dual whose linear map `(ModCat.dualValueIso R E _ X).hom` is `f`. -/
@[simp]
theorem dualValueIso_hom_homRightSingleObjIso_inv_hom_app_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (f : (homRight R A N).obj E) (n : N) :
    (ModCat.dualValueIso R E _ X).hom ((homRightSingleObjIso N E).inv.hom.app X f) n = f n :=
  congrArg (DFunLike.coe (F := N →ₗ[R] E) · n) ((dualSingleObjAddEquiv N E X).apply_symm_apply f)

end SingleObj

end TauCeti.BalancedTensorProduct
