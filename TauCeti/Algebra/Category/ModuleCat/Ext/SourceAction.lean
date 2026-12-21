/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.RegularExtTensor
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithSourceAction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# The regular-coefficient tensor comparison respects source actions

An action `ρ : B →+* (End X)ᵐᵒᵖ` makes `Extⁿ_A(X, A)` a left `B`-module. Its right `A`-action
by multiplication on the coefficients commutes with this source action. Thus tensoring with a
left `A`-module gives a left `B`-module, and the regular-coefficient comparison with
`Extⁿ_A(X, M)` is `B`-linear. A length-one finite projective resolution makes it an equivalence
in degree one.

For the action on `D A` dual to left multiplication on the right regular module, this is the
left-module structure in the hereditary description `τ⁻ M ≃ Ext¹_A(D A, A) ⊗_A M`.
The construction retains `ExtWithSourceAction` as the carrier of the source action.
Open the scope `ModuleCat.SourceActionExt` for its base-ring and regular-coefficient actions,
and for the outer action on its balanced tensor product.

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.Abelian
open scoped ModuleCat.Algebra ModuleCat.LeftRegularExt

universe w u v

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

namespace ModuleCat.SourceActionExt

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {B : Type*} [Semiring B] {X : ModuleCat.{max u v} A}
  (ρ : B →+* (End X)ᵐᵒᵖ)

/-- The ordinary ground-ring action on Ext with a specified source action. -/
scoped instance baseModule (Y : ModuleCat.{max u v} A) (n : ℕ) :
    Module k (ExtWithSourceAction ρ Y n) :=
  ExtWithSourceAction.baseModule ρ k

/-- The specified source action commutes with ground-ring scalars. -/
scoped instance baseSMulCommClass (Y : ModuleCat.{max u v} A) (n : ℕ) :
    SMulCommClass B k (ExtWithSourceAction ρ Y n) :=
  ExtWithSourceAction.baseSMulCommClass ρ k

/-- Right multiplication on the regular coefficients acts on Ext with source action. -/
scoped instance rightModule (n : ℕ) :
    Module Aᵐᵒᵖ (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) :=
  ExtWithSourceAction.targetModule ρ leftRegularEndRingEquiv.toRingHom

/-- The source action commutes with right multiplication on regular coefficients. -/
scoped instance rightSMulCommClass (n : ℕ) :
    SMulCommClass B Aᵐᵒᵖ (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) :=
  ExtWithSourceAction.targetSMulCommClass ρ leftRegularEndRingEquiv.toRingHom

/-- The source action induces the outer left action on the regular-coefficient tensor product. -/
scoped instance tensorModule (M : ModuleCat.{max u v} A) (n : ℕ) :
    Module B (BalancedTensorProduct k A
      (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) M) :=
  BalancedTensorProduct.leftModule B

end ModuleCat.SourceActionExt

open scoped ModuleCat.SourceActionExt

namespace TauCeti

variable (k : Type w) [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {B : Type*} [Semiring B] {X : ModuleCat.{max u v} A}
  (ρ : B →+* (End X)ᵐᵒᵖ)

private def forgetSourceTensorEquiv (M : ModuleCat.{max u v} A) (n : ℕ) :
    BalancedTensorProduct k A (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) M ≃ₗ[k]
      BalancedTensorProduct k A (Ext X (ModuleCat.of A (ULift.{v} A)) n) M :=
  BalancedTensorProduct.congr (ExtWithSourceAction.toExtBaseLinearEquiv ρ k)
    (LinearEquiv.refl k M)
    (fun a e ↦ by
      rw [ExtWithSourceAction.toExtBaseLinearEquiv_apply,
        ExtWithSourceAction.toExtBaseLinearEquiv_apply,
        ExtWithSourceAction.toExt_target_smul, Ext.leftRegular_smul_eq_comp_mk₀,
        RingEquiv.coe_toRingHom, leftRegularEndRingEquiv_apply_asHom])
    (fun a m ↦ by simp only [LinearEquiv.refl_apply])

private theorem forgetSourceTensorEquiv_tmul (M : ModuleCat.{max u v} A) (n : ℕ)
    (e : ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) (m : M) :
    forgetSourceTensorEquiv k ρ M n (BalancedTensorProduct.tmul k A e m) =
      BalancedTensorProduct.tmul k A (ExtWithSourceAction.toExt ρ e) m := by
  calc
    _ = BalancedTensorProduct.tmul k A (ExtWithSourceAction.toExtBaseLinearEquiv ρ k e)
        ((LinearEquiv.refl k M) m) := BalancedTensorProduct.congr_tmul _ _ _ _ e m
    _ = _ := by rw [ExtWithSourceAction.toExtBaseLinearEquiv_apply, LinearEquiv.refl_apply]

/-- The regular-coefficient tensor comparison as a map linear for an action on the source.
The source and regular-coefficient actions commute, giving the tensor product its outer action. -/
def regularExtTensorSourceHom (M : ModuleCat.{max u v} A) (n : ℕ) :
    BalancedTensorProduct k A (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) M →ₗ[B]
      ExtWithSourceAction ρ M n where
  toFun z := (ExtWithSourceAction.toExt ρ).symm
    (regularExtTensorHom k X M n (forgetSourceTensorEquiv k ρ M n z))
  map_add' := by intros; simp
  map_smul' b z := by
    apply (ExtWithSourceAction.toExt ρ).injective
    simp only [AddEquiv.apply_symm_apply, ExtWithSourceAction.toExt_smul, RingHom.id_apply]
    induction z using BalancedTensorProduct.induction_on with
    | ht e m =>
      simp only [BalancedTensorProduct.smul_tmul_left, forgetSourceTensorEquiv_tmul,
        regularExtTensorHom_tmul, ExtWithSourceAction.toExt_smul,
        Ext.comp_assoc_of_third_deg_zero]
    | ha z z' hz hz' =>
      simpa only [smul_add, map_add, Ext.comp_add] using congrArg₂ (· + ·) hz hz'

/-- On a pure tensor the comparison pushes the extension forward along `a ↦ a • m`. -/
@[simp]
theorem regularExtTensorSourceHom_tmul (M : ModuleCat.{max u v} A) (n : ℕ)
    (e : ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) (m : M) :
    regularExtTensorSourceHom k ρ M n (BalancedTensorProduct.tmul k A e m) =
      ExtWithSourceAction.map ρ (ModuleCat.ofHom
        (LinearMap.toSpanSingleton A M m ∘ₗ ULift.moduleEquiv.toLinearMap)) e := by
  apply (ExtWithSourceAction.toExt ρ).injective
  simp [regularExtTensorSourceHom, forgetSourceTensorEquiv_tmul]

/-- The source-linear comparison is natural in the coefficient module. -/
theorem regularExtTensorSourceHom_lTensor {M M' : ModuleCat.{max u v} A} (g : M ⟶ M')
    (n : ℕ)
    (z : BalancedTensorProduct k A (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) n) M) :
    regularExtTensorSourceHom k ρ M' n
        (BalancedTensorProduct.lTensor k _ g.hom z) =
      ExtWithSourceAction.map ρ g (regularExtTensorSourceHom k ρ M n z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht e m =>
    rw [BalancedTensorProduct.lTensor_tmul, regularExtTensorSourceHom_tmul,
      regularExtTensorSourceHom_tmul, ← LinearMap.comp_apply, ← ExtWithSourceAction.map_comp]
    congr 2
    ext a
    simp
  | ha z z' hz hz' => simpa only [map_add] using congrArg₂ (· + ·) hz hz'

variable {S : ShortComplex (ModuleCat.{max u v} A)}
  [Module.Finite A S.X₁] [Module.Projective A S.X₁]
  [Module.Finite A S.X₂] [Module.Projective A S.X₂]

/-- A length-one finite projective resolution makes the regular-coefficient tensor comparison
an equivalence linear for any action on its source. -/
def regularExtTensorSourceEquivExt (hS : S.ShortExact)
    (ρ : B →+* (End S.X₃)ᵐᵒᵖ) (M : ModuleCat.{max u v} A) :
    BalancedTensorProduct k A (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) 1) M ≃ₗ[B]
      ExtWithSourceAction ρ M 1 :=
  LinearEquiv.ofBijective (regularExtTensorSourceHom k ρ M 1)
    ((ExtWithSourceAction.toExt ρ).symm.bijective.comp
      ((regularExtTensorHom_one_bijective (k := k) hS M).comp
        (forgetSourceTensorEquiv k ρ M 1).bijective))

/-- The source-linear equivalence is the canonical regular-coefficient comparison. -/
@[simp]
theorem regularExtTensorSourceEquivExt_apply (hS : S.ShortExact)
    (ρ : B →+* (End S.X₃)ᵐᵒᵖ) (M : ModuleCat.{max u v} A)
    (z : BalancedTensorProduct k A (ExtWithSourceAction ρ (ModuleCat.of A (ULift.{v} A)) 1) M) :
    regularExtTensorSourceEquivExt k hS ρ M z = regularExtTensorSourceHom k ρ M 1 z :=
  (rfl)

end TauCeti
