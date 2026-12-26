/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BimodAdjunction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic

/-!
# The bimodule tensor–Hom adjunction for right modules

For an `(A, B)`-bimodule `M`, tensoring on the right sends a right `A`-module `N` to the
right `B`-module `N ⊗_A M`. Its right adjoint sends a right `B`-module `X` to the right
`A`-module of right `B`-linear maps from `M` to `X`, with action `(f a)(m) = f(a m)`.

The natural isomorphism `bimodRightFunctorIso` reverses the tensor factors over the
opposite ring. It transports `bimodLeftHomAdjunction` to `bimodRightHomAdjunction`,
as in `TauCeti.RightBalancedExtension.adjunction` for extension of scalars.

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, §12.12, pp. 98–99,
  applied to the opposite rings.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe u t v

namespace TauCeti.BalancedTensorProduct

variable (A : Type u) [Ring A] (B : Type t) [Ring B] (M : Type v) [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

attribute [local instance 100] rightModule

/-- Tensoring right modules with the `(A, B)`-bimodule `M`, with right `B`-action through `M`. -/
-- Expose the carrier so that pure tensors are elements of the functor's values.
@[expose]
def bimodRightFunctor : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModuleCat.{v} Bᵐᵒᵖ where
  obj N := ModuleCat.of Bᵐᵒᵖ (BalancedTensorProduct ℤ A N M)
  map f := ModuleCat.ofHom (rTensorRight ℤ M Bᵐᵒᵖ f.hom)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    (rTensorRight_apply ℤ M Bᵐᵒᵖ _ z).trans (LinearMap.congr_fun rTensor_id z)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    simp [rTensor_comp]

/-- The right action on a pure tensor acts on the second factor. -/
@[simp]
theorem bimodRightFunctor_obj_smul_tmul (N : ModuleCat.{v} Aᵐᵒᵖ) (b : Bᵐᵒᵖ) (n : N) (m : M) :
    HSMul.hSMul (β := (bimodRightFunctor A B M).obj N) b (tmul ℤ A n m) =
      tmul ℤ A n (b • m) :=
  smul_tmul_right Bᵐᵒᵖ b n m

/-- `- ⊗_A M` applies a map to the first factor of a pure tensor. -/
@[simp]
theorem bimodRightFunctor_map_hom_tmul {N N' : ModuleCat.{v} Aᵐᵒᵖ} (f : N ⟶ N') (n : N) (m : M) :
    ((bimodRightFunctor A B M).map f).hom (tmul ℤ A n m) = tmul ℤ A (f.hom n) m :=
  (rTensorRight_apply ℤ M Bᵐᵒᵖ f.hom _).trans (rTensor_tmul f.hom n m)

section Reversal

attribute [local instance 100] leftModule

variable [Module Aᵐᵒᵖᵐᵒᵖ M] [SMulCommClass Bᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ M]
  (h : ∀ (a : A) (m : M), op (op a) • m = a • m)

/-- Reversal identifies `- ⊗_A M` on right modules with `M ⊗_{Aᵐᵒᵖ} -` on left modules
over the opposite rings, for any compatible double-opposite action on `M`. -/
def bimodRightFunctorIso :
    bimodRightFunctor A B M ≅ bimodLeftFunctor Bᵐᵒᵖ Aᵐᵒᵖ M :=
  NatIso.ofComponents (fun N ↦ LinearEquiv.toModuleIso <| AddEquiv.toLinearEquiv
    (reverseEquiv ℤ A (V := N) h).toAddEquiv (reverseEquiv_smul_right ℤ A Bᵐᵒᵖ h))
    fun {N N'} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      -- Both maps are defined on the balanced product via the ground-linear tensor maps.
      refine (congrArg (reverseEquiv ℤ A (V := N') h)
        (rTensorRight_apply ℤ M Bᵐᵒᵖ f.hom z)).trans ?_
      refine Eq.trans ?_ (lTensorLeft_apply ℤ M Bᵐᵒᵖ f.hom (reverseEquiv ℤ A h z)).symm
      rw [rTensor_eq_map, lTensor_eq_map]
      exact reverseEquiv_map ℤ A h h (f.hom.restrictScalars ℤ) LinearMap.id
        (fun a n ↦ f.hom.map_smul (op a) n) (fun _ _ ↦ rfl) z

/-- Reversal sends `n ⊗_A m` to `m ⊗_{Aᵐᵒᵖ} n`. -/
@[simp]
theorem bimodRightFunctorIso_hom_app_hom_tmul (N : ModuleCat.{v} Aᵐᵒᵖ) (n : N) (m : M) :
    ((bimodRightFunctorIso A B M h).hom.app N).hom (tmul ℤ A n m) = tmul ℤ Aᵐᵒᵖ m n :=
  reverseEquiv_tmul ℤ A h n m

/-- Inverse reversal sends `m ⊗_{Aᵐᵒᵖ} n` to `n ⊗_A m`. -/
@[simp]
theorem bimodRightFunctorIso_inv_app_hom_tmul (N : ModuleCat.{v} Aᵐᵒᵖ) (m : M) (n : N) :
    ((bimodRightFunctorIso A B M h).inv.app N).hom (tmul ℤ Aᵐᵒᵖ m n) = tmul ℤ A n m :=
  reverseEquiv_symm_tmul ℤ A h m n

end Reversal

attribute [local instance] opOpModule

local instance opOpSMulCommClass : SMulCommClass Bᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ M :=
  ⟨fun b a m ↦ (smul_comm a.unop.unop b m).symm⟩

/-- Right `B`-linear maps from `M`, with right `A`-action by precomposition.
The double-opposite action on `M` comes from its given left `A`-action. -/
abbrev bimodHomLeft : ModuleCat.{v} Bᵐᵒᵖ ⥤ ModuleCat.{v} Aᵐᵒᵖ :=
  bimodHomRight Bᵐᵒᵖ Aᵐᵒᵖ M

/-- The right action of `a : A` on `f` precomposes `f` with left multiplication by `a` on `M`. -/
@[simp]
theorem bimodHomLeft_obj_op_smul_apply (X : ModuleCat.{v} Bᵐᵒᵖ) (a : A)
    (f : (bimodHomLeft A B M).obj X) (m : M) :
    (op a • f) m = f (a • m) :=
  OppositeDual.homModule_smul_apply Aᵐᵒᵖ Bᵐᵒᵖ M X (op a) f m

/-- For any bimodule `M`, the functor `- ⊗_A M` on right modules is left adjoint to
`Hom_{Bᵐᵒᵖ}(M, -)`. -/
def bimodRightHomAdjunction : bimodRightFunctor A B M ⊣ bimodHomLeft A B M :=
  (bimodLeftHomAdjunction Bᵐᵒᵖ Aᵐᵒᵖ M).ofNatIsoLeft
    (bimodRightFunctorIso A B M (fun _ _ ↦ rfl)).symm

/-- The adjunction sends `φ` to `n ↦ (m ↦ φ (n ⊗ m))`. -/
@[simp]
theorem bimodRightHomAdjunction_homEquiv_apply_hom_apply_apply {N : ModuleCat.{v} Aᵐᵒᵖ}
    {X : ModuleCat.{v} Bᵐᵒᵖ} (φ : (bimodRightFunctor A B M).obj N ⟶ X) (n : N) (m : M) :
    ((bimodRightHomAdjunction A B M).homEquiv N X φ).hom n m = φ.hom (tmul ℤ A n m) := by
  rw [bimodRightHomAdjunction, Adjunction.homEquiv_ofNatIsoLeft_apply,
    bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply]
  exact congrArg φ.hom (bimodRightFunctorIso_inv_app_hom_tmul A B M (fun _ _ ↦ rfl) N m n)

/-- The inverse correspondence evaluates `ψ n` at `m`. -/
@[simp]
theorem bimodRightHomAdjunction_homEquiv_symm_apply_hom_tmul {N : ModuleCat.{v} Aᵐᵒᵖ}
    {X : ModuleCat.{v} Bᵐᵒᵖ} (ψ : N ⟶ (bimodHomLeft A B M).obj X) (n : N) (m : M) :
    (((bimodRightHomAdjunction A B M).homEquiv N X).symm ψ).hom (tmul ℤ A n m) = ψ.hom n m := by
  rw [← bimodRightHomAdjunction_homEquiv_apply_hom_apply_apply, Equiv.apply_symm_apply]

/-- The unit sends `n` to the map `m ↦ n ⊗ m`. -/
@[simp]
theorem bimodRightHomAdjunction_unit_app_hom_apply_apply (N : ModuleCat.{v} Aᵐᵒᵖ)
    (n : N) (m : M) :
    ModuleCat.Hom.hom (A := N) (B := (bimodHomLeft A B M).obj ((bimodRightFunctor A B M).obj N))
      ((bimodRightHomAdjunction A B M).unit.app N) n m = tmul ℤ A n m := by
  rw [← Adjunction.homEquiv_id]
  exact bimodRightHomAdjunction_homEquiv_apply_hom_apply_apply A B M (𝟙 _) n m

/-- The counit sends `f ⊗ m` to `f m`. -/
@[simp]
theorem bimodRightHomAdjunction_counit_app_hom_tmul (X : ModuleCat.{v} Bᵐᵒᵖ)
    (f : (bimodHomLeft A B M).obj X) (m : M) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      (((bimodRightHomAdjunction A B M).counit.app X).hom
        (tmul ℤ A (M := (bimodHomLeft A B M).obj X) f m) = f m) := by
  rw [← Adjunction.homEquiv_symm_id]
  exact bimodRightHomAdjunction_homEquiv_symm_apply_hom_tmul A B M (𝟙 _) f m

instance : (bimodRightFunctor A B M).IsLeftAdjoint :=
  (bimodRightHomAdjunction A B M).isLeftAdjoint

instance : (bimodHomLeft A B M).IsRightAdjoint :=
  (bimodRightHomAdjunction A B M).isRightAdjoint

/-- The adjunction therefore also gives an additive equivalence of Hom groups via
`Adjunction.homAddEquiv`. -/
instance : (bimodRightFunctor A B M).Additive :=
  (bimodRightHomAdjunction A B M).left_adjoint_additive

end TauCeti.BalancedTensorProduct
