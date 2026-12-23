/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.TensorRight

/-!
# Modules over a commutative ring act on modules over an algebra

Let `A` be a commutative ring and `B` a possibly noncommutative `A`-algebra. A `B`-module `X` is an
`A`-module through `A → B`, and for an `A`-module `M` the tensor product `X ⊗[A] M` is a `B`-module
through the factor `X`. This file records that `M ⊙ₗ X = X ⊗[A] M` is a left action of the monoidal
category of `A`-modules on the category of `B`-modules, and compares it with change of the ring `B`:

* extension of scalars along a homomorphism `f : B →ₐ[A] C` satisfies
  `C ⊗_B (X ⊗[A] M) ≃ (C ⊗_B X) ⊗[A] M`;
* restriction of scalars along `f` satisfies `(Y ⊗[A] M)|_B ≃ Y|_B ⊗[A] M`.

## Main definitions

* `ModuleCat.tensorLeftAction A B`: the left action of `ModuleCat A` on `ModuleCat B`. It is not an
  instance, because for `B = A` the monoidal category `ModuleCat A` also acts on itself by its
  tensor product, with the two factors in the other order.
* `ModuleCat.restrictScalarsTensorEquiv`: `Y|_B ⊗[A] M ≃ₗ[B] (Y ⊗[A] M)|_B`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorProduct TauCeti

universe u v w

namespace ModuleCat

variable (A : Type u) [CommRing A] (B : Type v) [Ring B] [Algebra A B]

/-- A module over an `A`-algebra `B`, as an `A`-module. A local instance in the files that tensor
`B`-modules with `A`-modules. -/
noncomputable abbrev moduleOfAlgebra (X : ModuleCat.{w} B) : Module A X :=
  Module.restrictScalars A B X

attribute [local instance] moduleOfAlgebra

theorem isScalarTower_moduleOfAlgebra (X : ModuleCat.{w} B) : IsScalarTower A B X :=
  IsScalarTower.restrictScalars A B X

attribute [local instance] isScalarTower_moduleOfAlgebra

variable {A B}

section Ext

variable {X Y : ModuleCat.{u} B} {M N P : ModuleCat.{u} A}

/-- Morphisms out of `X ⊗[A] M` agree if they agree on pure tensors. -/
private theorem tensor_hom_ext {f g : of B (X ⊗[A] M) ⟶ Y}
    (h : ∀ x m, f.hom (x ⊗ₜ m) = g.hom (x ⊗ₜ m)) : f = g :=
  hom_ext (AlgebraTensorModule.ext h)

private theorem tensor_hom_ext₂ {f g : of B (X ⊗[A] (M ⊗ N : ModuleCat.{u} A)) ⟶ Y}
    (h : ∀ x m n, f.hom (x ⊗ₜ (m ⊗ₜ n)) = g.hom (x ⊗ₜ (m ⊗ₜ n))) : f = g := by
  refine tensor_hom_ext fun x t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul m n => exact h x m n
  | add s t hs ht => simp only [tmul_add, map_add, hs, ht]

private theorem tensor_hom_ext₃ {f g : of B (X ⊗[A] ((M ⊗ N) ⊗ P : ModuleCat.{u} A)) ⟶ Y}
    (h : ∀ x m n p, f.hom (x ⊗ₜ ((m ⊗ₜ n) ⊗ₜ p)) = g.hom (x ⊗ₜ ((m ⊗ₜ n) ⊗ₜ p))) : f = g := by
  refine tensor_hom_ext₂ fun x t p ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul m n => exact h x m n p
  | add s t hs ht => simp only [tmul_add, add_tmul, map_add, hs, ht]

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

section RestrictScalars

variable {A B} {C : Type v} [Ring C] [Algebra A C] (f : B →ₐ[A] C) (Y : ModuleCat.{w} C)
  (M : Type*) [AddCommGroup M] [Module A M]

/-- **Restriction of scalars commutes with tensoring.** For a homomorphism `f : B →ₐ[A] C` of
`A`-algebras and a `C`-module `Y`, the restriction of `Y ⊗[A] M` to `B` is `Y|_B ⊗[A] M`, by the
identity on pure tensors. The two sides carry `A`-actions on `Y` through `A → B → C` and through
`A → C`, which agree because `f` is `A`-linear. -/
noncomputable def restrictScalarsTensorEquiv :
    (restrictScalars (f : B →+* C)).obj Y ⊗[A] M ≃ₗ[B]
      (restrictScalars (f : B →+* C)).obj (of C (Y ⊗[A] M)) :=
  let e : (restrictScalars (f : B →+* C)).obj Y ≃ₗ[A] Y :=
    { AddEquiv.refl Y with
      map_smul' := fun a y ↦ by
        -- Both actions of `a` are actions of scalars of `C`, by definition.
        change f (algebraMap A B a) • (y : Y) = algebraMap A C a • (y : Y)
        rw [f.commutes] }
  { TensorProduct.congr e (.refl A M) with
    map_smul' := fun b t ↦ by
      change TensorProduct.congr e (.refl A M) (b • t) =
        f b • TensorProduct.congr e (.refl A M) t
      induction t using TensorProduct.inductionOn with
      | tmul y m => rfl
      | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add] }

@[simp]
theorem restrictScalarsTensorEquiv_tmul (y : Y) (m : M) :
    restrictScalarsTensorEquiv f Y M
      ((show (restrictScalars (f : B →+* C)).obj Y from y) ⊗ₜ[A] m) = y ⊗ₜ[A] m := by
  rfl

/-- `ModuleCat.restrictScalarsTensorEquiv` is natural in the `C`-module. -/
theorem restrictScalarsTensorEquiv_rTensor {Y Y' : ModuleCat.{w} C} (g : Y →ₗ[C] Y')
    (t : (restrictScalars (f : B →+* C)).obj Y ⊗[A] M) :
    restrictScalarsTensorEquiv f Y' M (AlgebraTensorModule.rTensor A M
        ((restrictScalars (f : B →+* C)).map (ofHom g)).hom t) =
      AlgebraTensorModule.rTensor A M g (restrictScalarsTensorEquiv f Y M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul y m => rfl
  | add s t hs ht =>
    rw [map_add, map_add, hs, ht]
    exact ((congrArg _ (map_add _ s t)).trans (map_add _ _ _)).symm

end RestrictScalars

/-! ### Natural isomorphisms -/

variable {A}

attribute [local instance] tensorLeftAction

section Algebra

variable {B C : Type u} [Ring B] [Ring C] [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
  (M : ModuleCat.{u} A)

/-- Extension of scalars along a homomorphism of `A`-algebras commutes with the action of an
`A`-module: `C ⊗_B (X ⊗[A] M) ≅ (C ⊗_B X) ⊗[A] M`, naturally in `X`. -/
noncomputable def actionLeftCompBalancedExtensionIso :
    actionLeft (ModuleCat.{u} B) M ⋙ BalancedExtension.functor.{u, u, u} (f : B →+* C) ≅
      BalancedExtension.functor.{u, u, u} (f : B →+* C) ⋙ actionLeft (ModuleCat.{u} C) M :=
  NatIso.ofComponents (fun X ↦ (BalancedExtension.tensorRightEquiv f X M).toModuleIso)
    fun g ↦ hom_ext <| LinearMap.ext <| BalancedExtension.tensorRightEquiv_map_rTensor f M g.hom

/-- Restriction of scalars along a homomorphism of `A`-algebras commutes with the action of an
`A`-module: `Y|_B ⊗[A] M ≅ (Y ⊗[A] M)|_B`, naturally in `Y`. -/
noncomputable def restrictScalarsCompActionLeftIso :
    restrictScalars.{u} (f : B →+* C) ⋙ actionLeft (ModuleCat.{u} B) M ≅
      actionLeft (ModuleCat.{u} C) M ⋙ restrictScalars.{u} (f : B →+* C) :=
  NatIso.ofComponents (fun Y ↦ (restrictScalarsTensorEquiv f Y M).toModuleIso)
    fun {Y Y'} (g : Y ⟶ Y') ↦ hom_ext <| LinearMap.ext <|
      restrictScalarsTensorEquiv_rTensor f M g.hom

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
  NatIso.ofComponents (fun X ↦ LinearEquiv.toModuleIso <|
      AddEquiv.toLinearEquiv (M := (restrictScalars (RingHom.op (algebraMap A B))).obj
          (of Bᵐᵒᵖ (BalancedExtension (RingHom.op (algebraMap A B)) X)))
        (BalancedExtension.opAlgebraMapCommEquiv A B X)
        (BalancedExtension.opAlgebraMapCommEquiv_smul A B))
    fun g ↦ hom_ext <| LinearMap.ext <| BalancedExtension.opAlgebraMapCommEquiv_map A B g.hom

end Projection

section ProjectionComm

variable (B : Type u) [CommRing B] [Algebra A B] (Q : ModuleCat.{u} B)

/-- **The projection isomorphism.** For a commutative algebra `B` over a commutative ring `A`, a
`B`-module `Q` and a right `A`-module `X`, the right `A`-module underlying `(X ⊗_A B) ⊗[B] Q` is
`X ⊗[A] Q`, naturally in `X`. -/
noncomputable def balancedExtensionCompActionLeftCompRestrictScalarsIso :
    BalancedExtension.functor.{u, u, u} (RingHom.op (algebraMap A B)) ⋙
        actionLeft (ModuleCat.{u} Bᵐᵒᵖ) Q ⋙ restrictScalars.{u} (RingHom.op (algebraMap A B)) ≅
      actionLeft (ModuleCat.{u} Aᵐᵒᵖ) ((restrictScalars.{u} (algebraMap A B)).obj Q) :=
  letI := moduleOfAlgebra A B Q
  NatIso.ofComponents (fun X ↦ LinearEquiv.toModuleIso <|
      AddEquiv.toLinearEquiv (M := (restrictScalars (RingHom.op (algebraMap A B))).obj
          (of Bᵐᵒᵖ
            ((BalancedExtension.functor.{u, u, u} (RingHom.op (algebraMap A B))).obj X ⊗[B] Q)))
        (BalancedExtension.opAlgebraMapTensorEquiv A B X Q)
        (BalancedExtension.opAlgebraMapTensorEquiv_smul A B Q))
    fun g ↦ hom_ext <| LinearMap.ext <|
      BalancedExtension.opAlgebraMapTensorEquiv_rTensor_map A B Q g.hom

end ProjectionComm

section BaseChange

variable {A' : Type u} [CommRing A'] [Algebra A A'] (B : Type u) [Ring B] [Algebra A B]
  [Algebra A' B] [IsScalarTower A A' B] (M : ModuleCat.{u} A)

/-- Acting by the extension of scalars `A' ⊗_A M` through `A' → B` is acting by `M` through
`A → B`: `X ⊗[A'] (A' ⊗_A M) ≅ X ⊗[A] M`, naturally in `X`. -/
noncomputable def actionLeftBalancedExtensionIso :
    actionLeft (ModuleCat.{u} B) ((BalancedExtension.functor.{u, u, u} (algebraMap A A')).obj M) ≅
      actionLeft (ModuleCat.{u} B) M :=
  have (X : ModuleCat.{u} B) : IsScalarTower A A' X := ⟨fun a a' x ↦ by
    rw [← algebraMap_smul B (a • a') x, ← algebraMap_smul B a' x, ← algebraMap_smul B a (_ : X),
      ← mul_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]⟩
  NatIso.ofComponents (fun X ↦ (BalancedExtension.tensorCancelEquiv A' B X M).toModuleIso)
    fun g ↦ hom_ext <| LinearMap.ext <| BalancedExtension.tensorCancelEquiv_rTensor A' B M g.hom

end BaseChange

end ModuleCat
