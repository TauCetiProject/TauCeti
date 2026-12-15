/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.LinearAlgebra.Dual.RightAction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj

import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual

/-!
# The tensor–Hom adjunction for the balanced tensor product

Let `A` be an algebra over a commutative ring `R` and `N` a left `A`-module. The `R`-linear maps
`N →ₗ[R] E` into an `R`-module `E` form a right `A`-module, on which `op a` acts by precomposition
with `a • -` (`TauCeti.BalancedTensorProduct.homRightModule`). This gives the functor
`Hom_R(N, -) : ModuleCat R ⥤ ModuleCat Aᵐᵒᵖ` (`TauCeti.BalancedTensorProduct.homRight`), and it is
right adjoint to the balanced tensor product `- ⊗_A N : ModuleCat Aᵐᵒᵖ ⥤ ModuleCat R`
(`TauCeti.BalancedTensorProduct.homRightAdjunction`): an `R`-linear map `h : M ⊗_A N → E`
corresponds to the right `A`-linear map `m ↦ (n ↦ h (m ⊗ n))`.

The adjunction is the one-object case of the tensor–dual adjunction for modules over a linear
category. For the one-object category `SingleObj Aᵐᵒᵖ`, under which left and right `A`-modules
are the contravariant and covariant additive functors
(`TauCeti.moduleCatEquivModCat`, `TauCeti.moduleCatMulOppositeEquivModCatOp`), the pointwise dual
`ModCat.dual R E` of the left module `N` is the right module `Hom_R(N, E)`
(`TauCeti.BalancedTensorProduct.dualIsoHomRight`). The balanced tensor product is the `R`-linear
coend tensor product (`TauCeti.BalancedTensorProduct.functorLinearIso`), and maps out of the coend
tensor product into `E` are maps into the dual (`TauCeti.ModCat.linearTensorDualHomEquiv`).

At `R = ℤ` and `E = ℚ ⧸ ℤ`, `Hom_R(N, E)` is the character module of `N` with its right
`A`-action, the module through which Lambek's criterion tests flatness (compare
`ModuleCat.dualSingleObjIso`).

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. II,
  Proposition 5.2', p. 28, for the natural isomorphism `Hom_Λ(A, Hom_Γ(B, C)) ≅ Hom_Γ(A ⊗_Λ B, C)`
  sending `φ` to `a ⊗ b ↦ (φ a) b`.
* B. Stenström, *Purity in functor categories*, J. Algebra 8 (1968), 352–361, Theorem 1, p. 355,
  for the tensor–Hom adjunction over a preadditive category.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe v u t

namespace TauCeti.BalancedTensorProduct

section HomRightModule

variable (R : Type t) [CommSemiring R] (A : Type u) [Semiring A]
  (N : Type*) [AddCommMonoid N] [Module A N] [Module R N] [SMulCommClass A R N]
  (X : Type*) [AddCommMonoid X] [Module R X]

/-- The right `A`-module structure on `Hom_R(N, X)` for a left `A`-module `N`: `op a` acts by
precomposition with `a • -` (`TauCeti.linearMapOpAction`). It is not an instance, since over a
commutative ring `R = A` it would compete with the action of `R` on the values. -/
@[instance_reducible]
def homRightModule : Module Aᵐᵒᵖ (N →ₗ[R] X) :=
  Module.compHom (N →ₗ[R] X) (linearMapOpAction R N X)

/-- The right action of `op a` on `Hom_R(N, X)` precomposes with `a • -`. -/
@[simp]
theorem homRightModule_smul_apply (a : Aᵐᵒᵖ) (f : N →ₗ[R] X) (n : N) :
    letI := homRightModule R A N X
    (a • f) n = f (a.unop • n) :=
  linearMapOpAction_apply_apply R N X a f n

end HomRightModule

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

variable (A) in
/-- The functor `Hom_R(N, -) : ModuleCat R ⥤ ModuleCat Aᵐᵒᵖ` for a left `A`-module `N`, with the
right `A`-action `homRightModule` and with `R` acting on `N` through `algebraMap R A`. It is right
adjoint to the balanced tensor product `- ⊗_A N` (`homRightAdjunction`). -/
-- Exposed so that its values are modules of linear maps, whose elements apply to `N`.
@[expose]
def homRight (N : ModuleCat.{v} A) : ModuleCat.{v} R ⥤ ModuleCat.{v} Aᵐᵒᵖ :=
  letI := moduleLeft R N
  haveI := isScalarTower_moduleLeft R N
  { obj E :=
      letI := homRightModule R A N E
      ModuleCat.of Aᵐᵒᵖ (N →ₗ[R] E)
    map {E E'} g :=
      letI := homRightModule R A N E
      letI := homRightModule R A N E'
      ModuleCat.ofHom
        { toFun f := g.hom ∘ₗ f
          map_add' f f' := LinearMap.comp_add f f' g.hom
          map_smul' a f := LinearMap.ext fun n ↦ by
            simp only [RingHom.id_apply, LinearMap.comp_apply, homRightModule_smul_apply] }
    map_id _ := (rfl)
    map_comp _ _ := (rfl) }

/-- On `Hom_R(N, E)`, the element `op a` of `Aᵐᵒᵖ` acts by precomposition with `a • -`. -/
@[simp]
theorem homRight_obj_smul (N : ModuleCat.{v} A) (E : ModuleCat.{v} R) (a : Aᵐᵒᵖ)
    (f : (homRight R A N).obj E) (n : N) :
    letI := moduleLeft R N
    DFunLike.coe (F := N →ₗ[R] E) (a • f) n = DFunLike.coe (F := N →ₗ[R] E) f (a.unop • n) :=
  letI := moduleLeft R N
  haveI := isScalarTower_moduleLeft R N
  homRightModule_smul_apply R A N E a f n

/-- `Hom_R(N, -)` acts on a map `g : E ⟶ E'` by postcomposition. -/
@[simp]
theorem homRight_map_hom_apply (N : ModuleCat.{v} A) {E E' : ModuleCat.{v} R} (g : E ⟶ E')
    (f : (homRight R A N).obj E) (n : N) :
    letI := moduleLeft R N
    DFunLike.coe (F := N →ₗ[R] E') (((homRight R A N).map g).hom f) n =
      g.hom (DFunLike.coe (F := N →ₗ[R] E) f n) :=
  (rfl)

section Dual

variable (N : ModuleCat.{v} A) (E : ModuleCat.{v} R)

/-- The value of the left module over `SingleObj Aᵐᵒᵖ` given by `N`, with its induced action of
`R`, is `N` with `R` acting through `algebraMap R A`. -/
private def moduleObjLinearEquiv (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) :
    letI := moduleLeft R N
    ((moduleCatEquivModCat.{v} A).functor.obj N).moduleObj R X ≃ₗ[R] N :=
  letI := moduleLeft R N
  { toFun n := n
    invFun n := n
    map_add' _ _ := (rfl)
    map_smul' r n :=
      ((AdditiveFunctor.moduleObj_smul R _ X r n).trans
        (moduleCatEquivModCat_functor_obj_obj_map_smul_id_apply A N X r n)).trans
          (moduleLeft_smul R N r n).symm
    left_inv _ := (rfl)
    right_inv _ := (rfl) }

/-- Maps out of the value at `X` of the left module over `SingleObj Aᵐᵒᵖ` given by `N` are the
elements of `Hom_R(N, E)`. -/
private def dualValueAddEquiv (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) :
    (((moduleCatEquivModCat.{v} A).functor.obj N).moduleObj R X.unop ⟶ E) ≃+
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj ((homRight R A N).obj E)).obj.obj X :=
  letI := moduleLeft R N
  let e : (((moduleCatEquivModCat.{v} A).functor.obj N).moduleObj R X.unop →ₗ[R] E) ≃ₗ[R]
      (N →ₗ[R] E) :=
    (moduleObjLinearEquiv R N X.unop).arrowCongr (LinearEquiv.refl R E)
  ModuleCat.homAddEquiv.trans e.toAddEquiv

/-- **The pointwise dual of a left module over `SingleObj Aᵐᵒᵖ` is the right module of linear
maps.** For a left `A`-module `N` and an `R`-module `E`, the dual `ModCat.dual R E` of the left
module over `SingleObj Aᵐᵒᵖ` given by `N` is the right module over `SingleObj Aᵐᵒᵖ` given by
`Hom_R(N, E)`. -/
def dualIsoHomRight :
    (ModCat.dual R E).obj (op ((moduleCatEquivModCat.{v} A).functor.obj N)) ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj ((homRight R A N).obj E) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun X ↦ ModCat.dualValueIso R E _ X ≪≫ (dualValueAddEquiv R N E X).toAddCommGrpIso)
    fun {X Y} f ↦ by
      ext φ
      let := moduleLeft R N
      refine LinearMap.ext fun n ↦ ?_
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply, Iso.trans_hom]
      rw [ModCat.dual_obj_map_apply, moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      -- Both sides evaluate `(dualValueIso R E _ X).hom φ` at `a • n`, where `a` is the element
      -- of `A` underlying `f`.
      have := isScalarTower_moduleLeft R N
      exact (congrArg ((ModCat.dualValueIso R E _ X).hom φ)
        (ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A N f.unop) n)).trans
          (homRightModule_smul_apply R A N E f.unop.unop
            (dualValueAddEquiv R N E X ((ModCat.dualValueIso R E _ X).hom φ)) n).symm)

/-- The comparison `dualIsoHomRight` sends an element of a value of the dual to the corresponding
linear map out of `N`. -/
@[simp]
theorem dualIsoHomRight_hom_app_apply (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (φ : ((ModCat.dual R E).obj (op ((moduleCatEquivModCat.{v} A).functor.obj N))).obj.obj X)
    (n : N) :
    letI := moduleLeft R N
    DFunLike.coe (F := N →ₗ[R] E) ((dualIsoHomRight R N E).hom.hom.app X φ) n =
      (ModCat.dualValueIso R E _ X).hom φ n :=
  (rfl)

end Dual

section Adjunction

variable [Small.{v} A] (N : ModuleCat.{v} A)

/-- The bijection of the tensor–Hom adjunction, obtained from the tensor–dual adjunction over
`SingleObj Aᵐᵒᵖ`. -/
private def homEquiv (M : ModuleCat.{v} Aᵐᵒᵖ) (E : ModuleCat.{v} R) :
    (((functor R A).obj M).obj N ⟶ E) ≃ (M ⟶ (homRight R A N).obj E) :=
  (((functorLinearIso R A).app M).app N).homFromEquiv.trans <|
    (ModCat.linearTensorDualHomEquiv R E).trans <|
      (dualIsoHomRight R N E).homToEquiv.trans
        (moduleCatMulOppositeEquivModCatOp.{v} A).fullyFaithfulFunctor.homEquiv.symm

private theorem homEquiv_apply_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (E : ModuleCat.{v} R)
    (h : ((functor R A).obj M).obj N ⟶ E) (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    DFunLike.coe (F := N →ₗ[R] E) ((homEquiv R N M E h).hom m) n = h.hom (tmul R A m n) := by
  let F' := (moduleCatMulOppositeEquivModCatOp.{v} A).functor
  let X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ := op (op (SingleObj.star Aᵐᵒᵖ))
  -- `F'` is the identity on underlying maps, and it sends `homEquiv h` to the map into the dual
  -- given by the tensor–dual adjunction, followed by `dualIsoHomRight`.
  have hmap : (homEquiv R N M E h).hom m = (F'.map (homEquiv R N M E h)).hom.app X m := (rfl)
  rw [hmap, homEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
    Iso.homToEquiv_apply, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  refine (ModCat.linearTensorDualHomEquiv_apply R E
    ((((functorLinearIso R A).app M).app N).homFromEquiv h) (SingleObj.star Aᵐᵒᵖ) m n).trans ?_
  exact congrArg h.hom ((functorLinearIso_inv_app_app_apply R M N (ModCat.tmul _ m n)).trans
    ((ConcreteCategory.congr_hom (functorForgetIso_inv_app_app R M N) _).trans
      (tensorObjForgetIso_inv_tmul R M N m n)))

variable (A) in
/-- **The tensor–Hom adjunction for the balanced tensor product.** For an `R`-algebra `A` and a
left `A`-module `N`, the balanced tensor product `- ⊗_A N : ModuleCat Aᵐᵒᵖ ⥤ ModuleCat R` is
left adjoint to `Hom_R(N, -) : ModuleCat R ⥤ ModuleCat Aᵐᵒᵖ`. It is the one-object case of the
tensor–dual adjunction `ModCat.linearTensorDualHomEquiv` over `SingleObj Aᵐᵒᵖ`, and its bijection
sends `h : M ⊗_A N → E` to `m ↦ (n ↦ h (m ⊗ n))` (`homRightAdjunction_homEquiv_apply_hom_apply`). -/
def homRightAdjunction : (functor R A).flip.obj N ⊣ homRight R A N :=
  Adjunction.mkOfHomEquiv
    { homEquiv M E := homEquiv R N M E
      homEquiv_naturality_left_symm {M M' E} f h := by
        obtain ⟨h, rfl⟩ := (homEquiv R N M' E).surjective h
        rw [Equiv.symm_apply_eq]
        ext m
        let := moduleRight R M
        let := moduleRight R M'
        let := moduleLeft R N
        refine LinearMap.ext fun n ↦ ?_
        refine (homEquiv_apply_apply R N M' E h (f.hom m) n).trans ?_
        refine Eq.trans ?_ (homEquiv_apply_apply R N M E _ m n).symm
        rw [Equiv.symm_apply_apply]
        exact congrArg h.hom (tensorHom_tmul R f (𝟙 N) m n).symm
      homEquiv_naturality_right {M E E'} h g := by
        ext m
        let := moduleRight R M
        let := moduleLeft R N
        refine LinearMap.ext fun n ↦ ?_
        exact (homEquiv_apply_apply R N M E' (h ≫ g) m n).trans
          (congrArg g.hom (homEquiv_apply_apply R N M E h m n).symm) }

/-- The bijection of `homRightAdjunction` sends `h : M ⊗_A N → E` to `m ↦ (n ↦ h (m ⊗ n))`. -/
@[simp↓]
theorem homRightAdjunction_homEquiv_apply_hom_apply (M : ModuleCat.{v} Aᵐᵒᵖ)
    (E : ModuleCat.{v} R) (h : ((functor R A).obj M).obj N ⟶ E) (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    DFunLike.coe (F := N →ₗ[R] E) (((homRightAdjunction R A N).homEquiv M E h).hom m) n =
      h.hom (tmul R A m n) := by
  rw [homRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact homEquiv_apply_apply R N M E h m n

/-- The inverse bijection of `homRightAdjunction` sends `f : M → Hom_R(N, E)` to the map
`m ⊗ n ↦ f m n` out of `M ⊗_A N`. -/
@[simp↓]
theorem homRightAdjunction_homEquiv_symm_apply_hom_tmul (M : ModuleCat.{v} Aᵐᵒᵖ)
    (E : ModuleCat.{v} R) (f : M ⟶ (homRight R A N).obj E) (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    (((homRightAdjunction R A N).homEquiv M E).symm f).hom (tmul R A m n) =
      DFunLike.coe (F := N →ₗ[R] E) (f.hom m) n := by
  obtain ⟨h, rfl⟩ := ((homRightAdjunction R A N).homEquiv M E).surjective f
  rw [Equiv.symm_apply_apply, homRightAdjunction_homEquiv_apply_hom_apply]

/-- The counit of `homRightAdjunction` is evaluation: it sends `f ⊗ n` to `f n`. -/
@[simp↓]
theorem homRightAdjunction_counit_app_hom_tmul (E : ModuleCat.{v} R)
    (f : (homRight R A N).obj E) (n : N) :
    letI := moduleRight R ((homRight R A N).obj E)
    letI := moduleLeft R N
    ((homRightAdjunction R A N).counit.app E).hom (tmul R A f n) =
      DFunLike.coe (F := N →ₗ[R] E) f n := by
  rw [← Adjunction.homEquiv_symm_id]
  exact homRightAdjunction_homEquiv_symm_apply_hom_tmul R N _ E (𝟙 _) f n

/-- The unit of `homRightAdjunction` is coevaluation: it sends `m` to `n ↦ m ⊗ n`. -/
@[simp↓]
theorem homRightAdjunction_unit_app_hom_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (m : M) (n : N) :
    letI := moduleRight R M
    letI := moduleLeft R N
    DFunLike.coe (F := N →ₗ[R] ((functor R A).obj M).obj N)
      (((homRightAdjunction R A N).unit.app M).hom m) n = tmul R A m n := by
  rw [← Adjunction.homEquiv_id]
  exact homRightAdjunction_homEquiv_apply_hom_apply R N M _ (𝟙 _) m n

end Adjunction

end TauCeti.BalancedTensorProduct
