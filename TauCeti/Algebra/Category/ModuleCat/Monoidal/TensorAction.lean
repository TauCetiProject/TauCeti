/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.TensorRight

/-!
# Modules over a commutative ring act on modules over an algebra

Let `A` be a commutative ring and `B` a possibly noncommutative `A`-algebra. A `B`-module `X` is an
`A`-module through `A → B`, and for an `A`-module `M` the tensor product `X ⊗[A] M` is a `B`-module
through the factor `X`. This file records that `M ⊙ₗ X = X ⊗[A] M` is a left action of the monoidal
category of `A`-modules on the category of `B`-modules, and compares it with change of rings. Each
comparison is a natural isomorphism, computed on pure tensors by its `_hom_app_tmul` and
`_inv_app_tmul` lemmas.

* Change of `B`: extension of scalars along a homomorphism `f : B →ₐ[A] C` satisfies
  `C ⊗_B (X ⊗[A] M) ≅ (C ⊗_B X) ⊗[A] M`, and restriction of scalars along `f` satisfies
  `Y|_B ⊗[A] M ≅ (Y ⊗[A] M)|_B`.
* Projection isomorphisms: a right `A`-module `X` satisfies `(X ⊗_A B)|_A ≅ X ⊗[A] B`, and
  `((X ⊗_A B) ⊗[B] Q)|_A ≅ X ⊗[A] Q` for commutative `B` and a `B`-module `Q`.
* Change of `A`: for commutative rings `A → A'`, an `A'`-algebra `B` and an `A`-module `M`,
  `X ⊗[A'] (A' ⊗_A M) ≅ X ⊗[A] M`.

## Main definitions

* `ModuleCat.tensorLeftAction A B`: the left action of `ModuleCat A` on `ModuleCat B`. It is not an
  instance, because for `B = A` the monoidal category `ModuleCat A` also acts on itself by its
  tensor product, with the two factors in the other order.
* `ModuleCat.restrictScalarsTensorRightEquiv`: `Y|_B ⊗[A] M ≃ₗ[B] (Y ⊗[A] M)|_B`.
* `ModuleCat.actionLeftCompBalancedExtensionIso` and `ModuleCat.restrictScalarsCompActionLeftIso`:
  the action of `M` commutes with extension and with restriction of scalars along `B →ₐ[A] C`.
* `ModuleCat.balancedExtensionCompRestrictScalarsIso`: extending the scalars of right `A`-modules
  to `B` and restricting them back is the action of the `A`-module `B`.
* `ModuleCat.balancedExtensionCompActionLeftCompRestrictScalarsIso`: for commutative `B`, inserting
  the action of a `B`-module `Q` in between gives the action of `Q` as an `A`-module.
* `ModuleCat.actionLeftBalancedExtensionIso`: the extension `A' ⊗_A M` acts as `M` does.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorProduct TauCeti

universe u v v' w

namespace ModuleCat

variable {A : Type u} [CommRing A] {B : Type v} [Ring B] [Algebra A B]

attribute [local instance] moduleOfAlgebra isScalarTower_moduleOfAlgebra

section Ext

variable {X Y : ModuleCat.{u} B} {M N P : ModuleCat.{u} A}

/-- Morphisms out of `X ⊗[A] M` agree if they agree on pure tensors. -/
private theorem tensor_hom_ext {f g : of B (X ⊗[A] M) ⟶ Y}
    (h : ∀ x m, f.hom (x ⊗ₜ m) = g.hom (x ⊗ₜ m)) : f = g :=
  hom_ext (AlgebraTensorModule.ext h)

private theorem tensor_hom_ext₂ {f g : of B (X ⊗[A] (M ⊗ N : ModuleCat.{u} A)) ⟶ Y}
    (h : ∀ x m n, f.hom (x ⊗ₜ (m ⊗ₜ n)) = g.hom (x ⊗ₜ (m ⊗ₜ n))) : f = g :=
  hom_ext <| AlgebraTensorModule.curry_injective <| LinearMap.ext fun x ↦ TensorProduct.ext' (h x)

private theorem tensor_hom_ext₃ {f g : of B (X ⊗[A] ((M ⊗ N) ⊗ P : ModuleCat.{u} A)) ⟶ Y}
    (h : ∀ x m n p, f.hom (x ⊗ₜ ((m ⊗ₜ n) ⊗ₜ p)) = g.hom (x ⊗ₜ ((m ⊗ₜ n) ⊗ₜ p))) : f = g :=
  hom_ext <| AlgebraTensorModule.curry_injective <| LinearMap.ext fun x ↦
    TensorProduct.ext_threefold (h x)

end Ext

variable (A B)

/-- **`A`-modules act on modules over an `A`-algebra `B`.** The monoidal category of `A`-modules
acts on the category of `B`-modules by `M ⊙ₗ X = X ⊗[A] M`, with `B` acting on the factor `X`. The
associator sends `x ⊗ (m ⊗ n)` to `(x ⊗ n) ⊗ m`. -/
-- The coherence laws are checked on pure tensors. The naturality laws and the pentagon hold there
-- by computation; the two triangle laws are the balancing relation `(a • x) ⊗ m = x ⊗ (a • m)`.
noncomputable abbrev tensorLeftAction :
    MonoidalLeftAction (ModuleCat.{u} A) (ModuleCat.{u} B) where
  actionObj M X := of B (X ⊗[A] M)
  actionHomLeft f X := ofHom (AlgebraTensorModule.lTensor B X f.hom)
  actionHomRight M _ _ g := ofHom (AlgebraTensorModule.rTensor A M g.hom)
  actionAssocIso M N X := LinearEquiv.toModuleIso <|
    (AlgebraTensorModule.congr (.refl B X) (TensorProduct.comm A M N)).trans
      (AlgebraTensorModule.assoc A A B X N M).symm
  actionUnitIso X := (AlgebraTensorModule.rid A B X).toModuleIso
  actionHom_comp _ _ _ _ := by exact tensor_hom_ext fun _ _ ↦ by simp
  actionAssocIso_hom_naturality _ _ _ := by exact tensor_hom_ext₂ fun _ _ _ ↦ rfl
  actionUnitIso_hom_naturality _ := by exact tensor_hom_ext fun _ _ ↦ by simp
  whiskerLeft_actionHomLeft _ _ _ _ _ := by exact tensor_hom_ext₂ fun _ _ _ ↦ rfl
  whiskerRight_actionHomLeft _ _ _ := by exact tensor_hom_ext₂ fun _ _ _ ↦ rfl
  associator_actionHom _ _ _ _ := by exact tensor_hom_ext₃ fun _ _ _ _ ↦ rfl
  leftUnitor_actionHom _ _ := by
    exact tensor_hom_ext₂ fun x a m ↦ (TensorProduct.smul_tmul a x m).symm
  rightUnitor_actionHom _ _ := by
    exact tensor_hom_ext₂ fun x m a ↦ TensorProduct.tmul_smul a x m

section Action

/-! ### The action on pure tensors -/

attribute [local instance] tensorLeftAction

variable {A B}

/-- A morphism `f` of `A`-modules acts on `X ⊗[A] M` as `X ⊗ f`. -/
theorem tensorLeftAction_actionHomLeft_hom {M N : ModuleCat.{u} A} (f : M ⟶ N)
    (X : ModuleCat.{u} B) :
    (f ⊵ₗ X).hom = AlgebraTensorModule.lTensor B X f.hom :=
  rfl

/-- An `A`-module `M` acts on a morphism `g` of `B`-modules as `g ⊗ M`. -/
theorem tensorLeftAction_actionHomRight_hom (M : ModuleCat.{u} A) {X Y : ModuleCat.{u} B}
    (g : X ⟶ Y) :
    (M ⊴ₗ g).hom = AlgebraTensorModule.rTensor A M g.hom :=
  rfl

/-- A morphism `f` of `A`-modules acts on `X ⊗[A] M` by `x ⊗ m ↦ x ⊗ f m`. -/
@[simp]
theorem tensorLeftAction_actionHomLeft_tmul {M N : ModuleCat.{u} A} (f : M ⟶ N)
    (X : ModuleCat.{u} B) (x : X)
    (m : M) : (f ⊵ₗ X).hom (x ⊗ₜ[A] m) = x ⊗ₜ[A] f.hom m :=
  congr($(tensorLeftAction_actionHomLeft_hom f X) (x ⊗ₜ[A] m))

/-- An `A`-module `M` acts on a morphism `g` of `B`-modules by `x ⊗ m ↦ g x ⊗ m`. -/
@[simp]
theorem tensorLeftAction_actionHomRight_tmul (M : ModuleCat.{u} A) {X Y : ModuleCat.{u} B}
    (g : X ⟶ Y) (x : X)
    (m : M) : (M ⊴ₗ g).hom (x ⊗ₜ[A] m) = g.hom x ⊗ₜ[A] m :=
  congr($(tensorLeftAction_actionHomRight_hom M g) (x ⊗ₜ[A] m))

@[simp]
theorem tensorLeftAction_actionAssocIso_hom_tmul (M N : ModuleCat.{u} A) (X : ModuleCat.{u} B)
    (x : X) (m : M)
    (n : N) : (αₗ M N X).hom.hom (x ⊗ₜ[A] (m ⊗ₜ[A] n)) = (x ⊗ₜ[A] n) ⊗ₜ[A] m :=
  rfl

@[simp]
theorem tensorLeftAction_actionAssocIso_inv_tmul (M N : ModuleCat.{u} A) (X : ModuleCat.{u} B)
    (x : X) (m : M)
    (n : N) : (αₗ M N X).inv.hom ((x ⊗ₜ[A] n) ⊗ₜ[A] m) = x ⊗ₜ[A] (m ⊗ₜ[A] n) :=
  rfl

@[simp]
theorem tensorLeftAction_actionUnitIso_hom_tmul (X : ModuleCat.{u} B) (x : X) (a : A) :
    (λₗ[ModuleCat.{u} A] X).hom.hom (x ⊗ₜ[A] a) = a • x :=
  AlgebraTensorModule.rid_tmul (R := A) (A := B) a x

@[simp]
theorem tensorLeftAction_actionUnitIso_inv_apply (X : ModuleCat.{u} B) (x : X) :
    (λₗ[ModuleCat.{u} A] X).inv.hom x = x ⊗ₜ[A] (1 : A) :=
  rfl

-- In the two instances below, the action and the sum of morphisms are computed on pure tensors by
-- definition, so additivity is that of `⊗ₜ` in each factor.
/-- The action of an `A`-module on morphisms of `B`-modules is additive. -/
instance (M : ModuleCat.{u} A) : (actionLeft (ModuleCat.{u} B) M).Additive where
  map_add {_ _ f g} := hom_ext <| AlgebraTensorModule.ext fun x m ↦
    TensorProduct.add_tmul (f.hom x) (g.hom x) m

/-- The action of morphisms of `A`-modules on a `B`-module is additive. -/
instance (X : ModuleCat.{u} B) : (actionRight (ModuleCat.{u} A) X).Additive where
  map_add {_ _ f g} := hom_ext <| AlgebraTensorModule.ext fun x m ↦
    TensorProduct.tmul_add x (f.hom m) (g.hom m)

end Action

section RestrictScalars

variable {A B} {C : Type v'} [Ring C] [Algebra A C] (f : B →ₐ[A] C) (Y : ModuleCat.{w} C)
  (M : Type*) [AddCommGroup M] [Module A M]

/-- **Restriction of scalars commutes with tensoring.** For a homomorphism `f : B →ₐ[A] C` of
`A`-algebras and a `C`-module `Y`, the restriction of `Y ⊗[A] M` to `B` is `Y|_B ⊗[A] M`, by the
identity on pure tensors. The two sides carry `A`-actions on `Y` through `A → B → C` and through
`A → C`, which agree because `f` is `A`-linear. -/
noncomputable def restrictScalarsTensorRightEquiv :
    (restrictScalars (f : B →+* C)).obj Y ⊗[A] M ≃ₗ[B]
      (restrictScalars (f : B →+* C)).obj (of C (Y ⊗[A] M)) :=
  let e : (restrictScalars (f : B →+* C)).obj Y ≃ₗ[A] Y :=
    { AddEquiv.refl Y with
      map_smul' := fun a y ↦ by
        -- Both actions of `a` are actions of scalars of `C`, by definition.
        change f (algebraMap A B a) • (y : Y) = algebraMap A C a • (y : Y)
        rw [f.commutes] }
  have he (b : B) (y : (restrictScalars (f : B →+* C)).obj Y) : e (b • y) = f b • e y :=
    restrictScalars.smul_def (f : B →+* C) b y
  { TensorProduct.congr e (.refl A M) with
    map_smul' := fun b t ↦ by
      -- The underlying function is that of `TensorProduct.congr`, and `b` acts on the restricted
      -- module `(Y ⊗[A] M)|_B` as `f b`.
      change TensorProduct.congr e (.refl A M) (b • t) =
        f b • TensorProduct.congr e (.refl A M) t
      induction t using TensorProduct.inductionOn with
      | tmul y m =>
        rw [TensorProduct.smul_tmul', TensorProduct.congr_tmul, TensorProduct.congr_tmul,
          TensorProduct.smul_tmul', he]
      | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add] }

@[simp]
theorem restrictScalarsTensorRightEquiv_tmul (y : (restrictScalars (f : B →+* C)).obj Y) (m : M) :
    restrictScalarsTensorRightEquiv f Y M (y ⊗ₜ[A] m) = (show Y from y) ⊗ₜ[A] m := by
  -- The equivalence is `TensorProduct.congr` of the identity maps of `Y` and `M`.
  rfl

@[simp]
theorem restrictScalarsTensorRightEquiv_symm_tmul (y : Y) (m : M) :
    (restrictScalarsTensorRightEquiv f Y M).symm (y ⊗ₜ[A] m) =
      (show (restrictScalars (f : B →+* C)).obj Y from y) ⊗ₜ[A] m := by
  exact (LinearEquiv.symm_apply_eq _).2 (restrictScalarsTensorRightEquiv_tmul f Y M y m).symm

/-- `ModuleCat.restrictScalarsTensorRightEquiv` is natural in the `C`-module. -/
theorem restrictScalarsTensorRightEquiv_rTensor {Y Y' : ModuleCat.{w} C} (g : Y →ₗ[C] Y')
    (t : (restrictScalars (f : B →+* C)).obj Y ⊗[A] M) :
    restrictScalarsTensorRightEquiv f Y' M (AlgebraTensorModule.rTensor A M
        ((restrictScalars (f : B →+* C)).map (ofHom g)).hom t) =
      AlgebraTensorModule.rTensor A M g (restrictScalarsTensorRightEquiv f Y M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul y m =>
    rw [AlgebraTensorModule.rTensor_tmul, restrictScalarsTensorRightEquiv_tmul,
      restrictScalarsTensorRightEquiv_tmul, restrictScalars.map_apply,
      AlgebraTensorModule.rTensor_tmul, ConcreteCategory.hom_ofHom]
  | add s t hs ht =>
    rw [map_add, map_add, hs, ht, map_add]
    -- The sum on the right-hand side is formed in the restricted module `(Y ⊗[A] M)|_B`. Its
    -- addition is that of `Y ⊗[A] M` by definition, which `rw [map_add]` does not see.
    exact (map_add (AlgebraTensorModule.rTensor A M g) _ _).symm

end RestrictScalars

/-! ### Natural isomorphisms

The component lemmas are not `@[simp]`: their left-hand sides mention composite functors, which
`simp` unfolds.

Each naturality proof applies the naturality of the underlying equivalence. A module `M` acts on a
morphism `g` as `AlgebraTensorModule.rTensor A M g.hom`
(`ModuleCat.tensorLeftAction_actionHomRight_hom`), and a composite of morphisms is a composite of
maps. Both hold by definition and are used by unfolding:
the sources and targets of the components are values of composite functors only up to unfolding, so
`rw` and `simp` do not apply these equations. -/

variable {A}

attribute [local instance] tensorLeftAction

section Algebra

variable {B C : Type u} [Ring B] [Ring C] [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
  (M : ModuleCat.{u} A)

attribute [local instance] BalancedExtension.moduleBase

/-- Extension of scalars along a homomorphism of `A`-algebras commutes with the action of an
`A`-module: `C ⊗_B (X ⊗[A] M) ≅ (C ⊗_B X) ⊗[A] M`, naturally in `X`. -/
noncomputable def actionLeftCompBalancedExtensionIso :
    actionLeft (ModuleCat.{u} B) M ⋙ BalancedExtension.functor.{u, u, u} (f : B →+* C) ≅
      BalancedExtension.functor.{u, u, u} (f : B →+* C) ⋙ actionLeft (ModuleCat.{u} C) M :=
  NatIso.ofComponents (fun X ↦ (BalancedExtension.tensorRightEquiv f X M).toModuleIso)
    fun g ↦
      -- `M` acts on `g` as `rTensor A M g.hom` by definition; see the remark above.
      hom_ext <| LinearMap.ext <| BalancedExtension.tensorRightEquiv_map_rTensor f M g.hom

theorem actionLeftCompBalancedExtensionIso_hom_app_tmul (X : ModuleCat.{u} B) (c : C) (x : X)
    (m : M) : ((actionLeftCompBalancedExtensionIso f M).hom.app X).hom
      (BalancedExtension.tmul (f : B →+* C) c (x ⊗ₜ[A] m)) =
        BalancedExtension.tmul (f : B →+* C) c x ⊗ₜ[A] m :=
  BalancedExtension.tensorRightEquiv_tmul f X M c x m

theorem actionLeftCompBalancedExtensionIso_inv_app_tmul (X : ModuleCat.{u} B) (c : C) (x : X)
    (m : M) : ((actionLeftCompBalancedExtensionIso f M).inv.app X).hom
      (BalancedExtension.tmul (f : B →+* C) c x ⊗ₜ[A] m) =
        BalancedExtension.tmul (f : B →+* C) c (x ⊗ₜ[A] m) :=
  BalancedExtension.tensorRightEquiv_symm_tmul f X M c x m

/-- Restriction of scalars along a homomorphism of `A`-algebras commutes with the action of an
`A`-module: `Y|_B ⊗[A] M ≅ (Y ⊗[A] M)|_B`, naturally in `Y`. -/
noncomputable def restrictScalarsCompActionLeftIso :
    restrictScalars.{u} (f : B →+* C) ⋙ actionLeft (ModuleCat.{u} B) M ≅
      actionLeft (ModuleCat.{u} C) M ⋙ restrictScalars.{u} (f : B →+* C) :=
  NatIso.ofComponents (fun Y ↦ (restrictScalarsTensorRightEquiv f Y M).toModuleIso)
    fun {Y Y'} (g : Y ⟶ Y') ↦
      -- `M` acts on `g` as `rTensor A M g.hom` by definition; see the remark above.
      hom_ext <| LinearMap.ext <| restrictScalarsTensorRightEquiv_rTensor f M g.hom

theorem restrictScalarsCompActionLeftIso_hom_app_tmul (Y : ModuleCat.{u} C) (y : Y) (m : M) :
    ((restrictScalarsCompActionLeftIso f M).hom.app Y).hom
      ((show (restrictScalars (f : B →+* C)).obj Y from y) ⊗ₜ[A] m) = y ⊗ₜ[A] m :=
  restrictScalarsTensorRightEquiv_tmul f Y M y m

theorem restrictScalarsCompActionLeftIso_inv_app_tmul (Y : ModuleCat.{u} C) (y : Y) (m : M) :
    ((restrictScalarsCompActionLeftIso f M).inv.app Y).hom (y ⊗ₜ[A] m) =
      (show (restrictScalars (f : B →+* C)).obj Y from y) ⊗ₜ[A] m :=
  restrictScalarsTensorRightEquiv_symm_tmul f Y M y m

end Algebra

section Projection

variable (A) (B : Type u) [Ring B] [Algebra A B]

/-- **Extending and then restricting scalars tensors with the algebra.** For an algebra `B` over a
commutative ring `A` and a right `A`-module `X`, the right `A`-module underlying `X ⊗_A B` is the
action `X ⊗[A] B` of the `A`-module `B` on `X`, naturally in `X`. -/
noncomputable def balancedExtensionCompRestrictScalarsIso :
    BalancedExtension.functor.{u, u, u} (RingHom.op (algebraMap A B)) ⋙
        restrictScalars.{u} (RingHom.op (algebraMap A B)) ≅
      actionLeft (ModuleCat.{u} Aᵐᵒᵖ) (of A B) :=
  NatIso.ofComponents (fun X ↦ (RingHom.op (algebraMap A B)).restrictScalarsIsoOfAddEquiv
      (BalancedExtension.opAlgebraMapTensorProductEquiv A B X)
      (BalancedExtension.opAlgebraMapTensorProductEquiv_smul A B))
    fun g ↦ by
      ext t
      -- `B` acts on `g` as `rTensor A B g.hom` by definition; see the remark above.
      refine (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _).trans <|
        (BalancedExtension.opAlgebraMapTensorProductEquiv_map A B g.hom t).trans ?_
      refine congrArg (AlgebraTensorModule.rTensor A B g.hom) (Eq.symm ?_)
      exact RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ t

theorem balancedExtensionCompRestrictScalarsIso_hom_app_tmul (X : ModuleCat.{u} Aᵐᵒᵖ) (b : Bᵐᵒᵖ)
    (x : X) : ((balancedExtensionCompRestrictScalarsIso A B).hom.app X).hom
      (BalancedExtension.tmul (RingHom.op (algebraMap A B)) b x) = x ⊗ₜ[A] b.unop :=
  (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _).trans
    (BalancedExtension.opAlgebraMapTensorProductEquiv_tmul A B X b x)

theorem balancedExtensionCompRestrictScalarsIso_inv_app_tmul (X : ModuleCat.{u} Aᵐᵒᵖ) (x : X)
    (b : B) : ((balancedExtensionCompRestrictScalarsIso A B).inv.app X).hom (x ⊗ₜ[A] b) =
      BalancedExtension.tmul (RingHom.op (algebraMap A B)) (MulOpposite.op b) x :=
  (RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ _).trans
    (BalancedExtension.opAlgebraMapTensorProductEquiv_symm_tmul A B X x b)

end Projection

section ProjectionComm

variable (B : Type u) [CommRing B] [Algebra A B] (Q : ModuleCat.{u} B)

attribute [local instance] BalancedExtension.moduleBase

/-- **The projection isomorphism.** For a commutative algebra `B` over a commutative ring `A`, a
`B`-module `Q` and a right `A`-module `X`, the right `A`-module underlying `(X ⊗_A B) ⊗[B] Q` is
`X ⊗[A] Q`, naturally in `X`. -/
noncomputable def balancedExtensionCompActionLeftCompRestrictScalarsIso :
    BalancedExtension.functor.{u, u, u} (RingHom.op (algebraMap A B)) ⋙
        actionLeft (ModuleCat.{u} Bᵐᵒᵖ) Q ⋙ restrictScalars.{u} (RingHom.op (algebraMap A B)) ≅
      actionLeft (ModuleCat.{u} Aᵐᵒᵖ) ((restrictScalars.{u} (algebraMap A B)).obj Q) :=
  letI := moduleOfAlgebra A Q
  NatIso.ofComponents (fun X ↦ (RingHom.op (algebraMap A B)).restrictScalarsIsoOfAddEquiv
      (BalancedExtension.opAlgebraMapTensorCancelEquiv A B X Q)
      (BalancedExtension.opAlgebraMapTensorCancelEquiv_smul A B Q))
    fun g ↦ by
      ext t
      -- `Q` acts on `g` as `rTensor A Q g.hom` by definition; see the remark above.
      refine (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _).trans <|
        (BalancedExtension.opAlgebraMapTensorCancelEquiv_rTensor_map A B Q g.hom t).trans ?_
      refine congrArg (AlgebraTensorModule.rTensor A Q g.hom) (Eq.symm ?_)
      exact RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ t

theorem balancedExtensionCompActionLeftCompRestrictScalarsIso_hom_app_tmul
    (X : ModuleCat.{u} Aᵐᵒᵖ) (b : Bᵐᵒᵖ) (x : X) (q : Q) :
    ((balancedExtensionCompActionLeftCompRestrictScalarsIso B Q).hom.app X).hom
      (BalancedExtension.tmul (RingHom.op (algebraMap A B)) b x ⊗ₜ[B] q) =
        x ⊗ₜ[A] (show (restrictScalars (algebraMap A B)).obj Q from b.unop • q) :=
  letI := moduleOfAlgebra A Q
  (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _).trans
    (BalancedExtension.opAlgebraMapTensorCancelEquiv_tmul A B X Q b x q)

theorem balancedExtensionCompActionLeftCompRestrictScalarsIso_inv_app_tmul
    (X : ModuleCat.{u} Aᵐᵒᵖ) (x : X) (q : Q) :
    ((balancedExtensionCompActionLeftCompRestrictScalarsIso B Q).inv.app X).hom
      (x ⊗ₜ[A] (show (restrictScalars (algebraMap A B)).obj Q from q)) =
        BalancedExtension.tmul (RingHom.op (algebraMap A B)) 1 x ⊗ₜ[B] q :=
  letI := moduleOfAlgebra A Q
  (RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ _).trans
    (BalancedExtension.opAlgebraMapTensorCancelEquiv_symm_tmul A B X Q x q)

end ProjectionComm

section BaseChange

variable {A' : Type u} [CommRing A'] [Algebra A A'] (B : Type u) [Ring B] [Algebra A B]
  [Algebra A' B] [IsScalarTower A A' B] (M : ModuleCat.{u} A)

/-- Acting by the extension of scalars `A' ⊗_A M` through `A' → B` is acting by `M` through
`A → B`: `X ⊗[A'] (A' ⊗_A M) ≅ X ⊗[A] M`, naturally in `X`. -/
noncomputable def actionLeftBalancedExtensionIso :
    actionLeft (ModuleCat.{u} B) ((BalancedExtension.functor.{u, u, u} (algebraMap A A')).obj M) ≅
      actionLeft (ModuleCat.{u} B) M :=
  have (X : ModuleCat.{u} B) : IsScalarTower A A' X := IsScalarTower.to₁₂₄ A A' B X
  NatIso.ofComponents (fun X ↦ (BalancedExtension.tensorCancelEquiv A' B X M).toModuleIso)
    fun g ↦
      -- `M` and `A' ⊗_A M` act on `g` as `rTensor` by definition; see the remark above.
      hom_ext <| LinearMap.ext <| BalancedExtension.tensorCancelEquiv_rTensor A' B M g.hom

theorem actionLeftBalancedExtensionIso_hom_app_tmul (X : ModuleCat.{u} B) (x : X) (a : A')
    (m : M) : ((actionLeftBalancedExtensionIso B M).hom.app X).hom
      (x ⊗ₜ[A'] BalancedExtension.tmul (algebraMap A A') a m) = (a • x) ⊗ₜ[A] m :=
  have : IsScalarTower A A' X := IsScalarTower.to₁₂₄ A A' B X
  BalancedExtension.tensorCancelEquiv_tmul A' B X M x a m

theorem actionLeftBalancedExtensionIso_inv_app_tmul (X : ModuleCat.{u} B) (x : X) (m : M) :
    ((actionLeftBalancedExtensionIso B M).inv.app X).hom (x ⊗ₜ[A] m) =
      x ⊗ₜ[A'] BalancedExtension.tmul (algebraMap A A') 1 m :=
  have : IsScalarTower A A' X := IsScalarTower.to₁₂₄ A A' B X
  BalancedExtension.tensorCancelEquiv_symm_tmul A' B X M x m

end BaseChange

end ModuleCat
