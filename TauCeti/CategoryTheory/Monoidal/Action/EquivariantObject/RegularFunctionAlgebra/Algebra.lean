/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Braided
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The regular function algebra on a finite group

The diagonal unit and pointwise multiplication make the regular function object a commutative
algebra in equivariant finite-dimensional modules. An equivariant map to regular functions is
determined by its evaluation at the identity, and the unit and multiplication are the transposes
of the counit maps, as in EGNO, Proposition 8.8.8, (8.26) and Example 8.8.9(i)–(ii).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped TensorProduct MonObj Obj MonoidalLeftAction

namespace TauCeti.EquivariantObject

universe u

attribute [local instance] regularGroupTrivialAction

variable {k : Type u} [Field k]

section InternalAlgebra

variable {H : Type u} [Group H] [Finite H]

local notation "𝓐" => regularFunctions (k := k) (G := H)

private theorem fgTensor_hom_ext {X Y Z : FGModuleCat.{u} k} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x : X, ∀ y : Y, f.hom.hom (x ⊗ₜ[k] y) = g.hom.hom (x ⊗ₜ[k] y)) :
    f = g :=
  FGModuleCat.hom_ext (TensorProduct.ext' h)

private def regularOneHom :
    (𝟙_ (FGModuleCat.{u} k)) ⟶ (𝓐).obj :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k (H → k) 1)⟩

/-- The diagonal unit as an equivariant map. -/
def regularOne : (𝟙_ (EquivariantObject H (FGModuleCat.{u} k))) ⟶ 𝓐 where
  hom := regularOneHom
  comm c := by
    change regularOneHom ≫ ((𝓐).iso c).hom = _ ≫ regularOneHom
    rw [tensorUnit_iso, TrivialAction.actionTensorUnitIso_hom, Category.id_comp]
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro (a : k)
    funext h
    change ((𝓐).iso c).hom.hom.hom (a • (1 : H → k)) h = (a • (1 : H → k)) h
    exact (regularFunctions_iso_hom_apply c.as h (a • (1 : H → k))).trans (by simp)

private def regularMulHom : (𝓐).obj ⊗ (𝓐).obj ⟶ (𝓐).obj :=
  ⟨ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul k (H → k)))⟩

private theorem regularMulHom_tmul (f g : H → k) :
    (regularMulHom (H := H) (k := k)).hom.hom (f ⊗ₜ[k] g) = f * g := by
  change TensorProduct.lift (LinearMap.mul k (H → k)) (f ⊗ₜ[k] g) = f * g
  exact TensorProduct.lift.tmul _ _

/-- Pointwise multiplication as an equivariant map. -/
def regularMul : 𝓐 ⊗ 𝓐 ⟶ 𝓐 where
  hom := regularMulHom
  comm c := by
    change regularMulHom ≫ ((𝓐).iso c).hom = _ ≫ regularMulHom
    have hi : ((𝓐 ⊗ 𝓐).iso c).hom = ((𝓐).iso c).hom ⊗ₘ ((𝓐).iso c).hom := by
      simp only [tensorObj_iso, Iso.trans_hom, TrivialAction.actionTensorObjIso_hom, tensorIso_hom]
      exact Category.id_comp _
    rw [hi]
    apply fgTensor_hom_ext
    intro (f : H → k) (g : H → k)
    let ρ : (H → k) →ₗ[k] (H → k) := ((𝓐).iso c).hom.hom.hom
    change ρ (regularMulHom.hom.hom (f ⊗ₜ[k] g)) =
      regularMulHom.hom.hom ((TensorProduct.map ρ ρ) (f ⊗ₜ[k] g))
    rw [TensorProduct.map_tmul]
    have h (z : H → k) (x : H) : ρ z x = z (c.as⁻¹ * x) :=
      regularFunctions_iso_hom_apply c.as x z
    have hmul : ρ (f * g) = ρ f * ρ g := by
      funext x
      change ρ (f * g) x = ρ f x * ρ g x
      exact (h (f * g) x).trans (congrArg₂ (· * ·) (h f x).symm (h g x).symm)
    exact (congrArg (fun z : H → k ↦ ρ z) (regularMulHom_tmul f g)).trans
      (hmul.trans (regularMulHom_tmul (ρ f) (ρ g)).symm)

/-- The equivariant regular function algebra has the diagonal unit and pointwise multiplication. -/
instance regularFunctionsMonObj : MonObj 𝓐 where
  one := regularOne
  mul := regularMul
  one_mul := by
    apply hom_ext
    apply fgTensor_hom_ext
    intro (a : k) (f : H → k)
    change regularMulHom.hom.hom (((regularOneHom ▷ (𝓐).obj).hom.hom) (a ⊗ₜ[k] f)) =
      (TensorProduct.lid k (H → k)) (a ⊗ₜ[k] f)
    change regularMulHom.hom.hom ((a • (1 : H → k)) ⊗ₜ[k] f) = _
    rw [regularMulHom_tmul, TensorProduct.lid_tmul, smul_mul_assoc, _root_.one_mul]
  mul_one := by
    apply hom_ext
    apply fgTensor_hom_ext
    intro (f : H → k) (a : k)
    change regularMulHom.hom.hom (f ⊗ₜ[k] (a • (1 : H → k))) =
      (TensorProduct.rid k (H → k)) (f ⊗ₜ[k] a)
    rw [regularMulHom_tmul, TensorProduct.rid_tmul, mul_smul_comm, _root_.mul_one]
  mul_assoc := by
    apply hom_ext
    apply FGModuleCat.hom_ext
    let F := H → k
    let m : F ⊗[k] F →ₗ[k] F := regularMulHom.hom.hom
    change m.comp (m.rTensor F) =
      m.comp ((m.lTensor F).comp (TensorProduct.assoc k F F F).toLinearMap)
    apply TensorProduct.ext'
    intro z h
    induction z using TensorProduct.inductionOn with
    | tmul f g =>
      change m (m (f ⊗ₜ[k] g) ⊗ₜ[k] h) = m (f ⊗ₜ[k] m (g ⊗ₜ[k] h))
      have hm (a b : F) : m (a ⊗ₜ[k] b) = a * b := regularMulHom_tmul a b
      simp only [hm, _root_.mul_assoc]
    | add z w hz hw =>
      simp only [TensorProduct.add_tmul, map_add, hz, hw]

/-- The trivial action on finite-dimensional modules preserves their symmetry. -/
instance trivialActionBraidedFGModuleCat :
    TensorAction.IsBraided (Discrete H) (FGModuleCat.{u} k) where
  actionHomRight_braiding_hom _ _ _ := by simp

instance regularFunctionsIsCommMonObj : IsCommMonObj 𝓐 where
  mul_comm := by
    apply hom_ext
    apply fgTensor_hom_ext
    intro (f : H → k) (g : H → k)
    change regularMulHom.hom.hom ((TensorProduct.comm k (H → k) (H → k)) (f ⊗ₜ[k] g)) =
      regularMulHom.hom.hom (f ⊗ₜ[k] g)
    rw [TensorProduct.comm_tmul]
    exact (regularMulHom_tmul g f).trans
      ((_root_.mul_comm g f).trans (regularMulHom_tmul f g).symm)

private def actionLinear (X : EquivariantObject H (FGModuleCat.{u} k)) (g : H) :
    X.obj →ₗ[k] X.obj := (X.iso ⟨g⟩).hom.hom.hom

omit [Finite H] in
private theorem actionLinear_one (X : EquivariantObject H (FGModuleCat.{u} k)) :
    actionLinear X (1 : H) = LinearMap.id := by
  exact congrArg (fun a ↦ a.asHom.hom.hom)
    (map_one (structureAction H (FGModuleCat.{u} k) X))

omit [Finite H] in
private theorem actionLinear_mul (X : EquivariantObject H (FGModuleCat.{u} k))
    (g h : H) (x : X.obj) : actionLinear X (g * h) x = actionLinear X g (actionLinear X h x) := by
  exact congrArg (fun a ↦ a.asHom.hom.hom x)
    (map_mul (structureAction H (FGModuleCat.{u} k) X) g h)

private def regularEvaluationInverse (X : EquivariantObject H (FGModuleCat.{u} k))
    (ℓ : X.obj →ₗ[k] k) : X ⟶ 𝓐 where
  hom := ⟨ModuleCat.ofHom (LinearMap.pi fun g ↦ ℓ.comp (actionLinear X g⁻¹))⟩
  comm c := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext h
    change ((𝓐).iso c).hom.hom.hom
      (fun g ↦ ℓ (actionLinear X g⁻¹ x)) h = ℓ (actionLinear X h⁻¹ (actionLinear X c.as x))
    rw [regularFunctions_iso_hom_apply, ← actionLinear_mul]
    simp

/-- An equivariant map to regular functions is determined by evaluation at the identity. -/
def regularEvaluation (X : EquivariantObject H (FGModuleCat.{u} k)) :
    (X ⟶ 𝓐) ≃ (X.obj →ₗ[k] k) where
  toFun f := (LinearMap.proj (1 : H)).comp f.hom.hom.hom
  invFun := regularEvaluationInverse X
  left_inv f := by
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    have h := congrArg (fun m ↦ m.hom.hom x (1 : H)) (f.comm ⟨g⁻¹⟩)
    change ((𝓐).iso (⟨g⁻¹⟩ : Discrete H)).hom.hom.hom (f.hom.hom.hom x) 1 =
      f.hom.hom.hom (actionLinear X g⁻¹ x) 1 at h
    have e := regularFunctions_iso_hom_apply (k := k) g⁻¹ 1 (f.hom.hom.hom x)
    rw [inv_inv, mul_one] at e
    exact h.symm.trans e
  right_inv ℓ := by
    apply LinearMap.ext
    intro x
    change ℓ (actionLinear X ((1 : H)⁻¹) x) = ℓ x
    rw [inv_one, actionLinear_one]
    rfl

/-- Evaluation at the identity commutes with precomposition by an equivariant map. -/
theorem regularEvaluation_comp {X Y : EquivariantObject H (FGModuleCat.{u} k)}
    (f : X ⟶ Y) (h : Y ⟶ 𝓐) :
    regularEvaluation X (f ≫ h) = (regularEvaluation Y h).comp f.hom.hom.hom := by
  rfl

/-- The inverse to evaluation uses the inverse group element on the argument. -/
theorem regularEvaluation_symm_apply (X : EquivariantObject H (FGModuleCat.{u} k))
    (ℓ : X.obj →ₗ[k] k) (x : X.obj) (g : H) :
    ((regularEvaluation X).symm ℓ).hom.hom.hom x g = ℓ ((X.iso ⟨g⁻¹⟩).hom.hom.hom x) := by
  rfl

/-- The unit corresponds to the identity linear map on the ground field under evaluation. -/
theorem regularEvaluation_one_apply (a : k) :
    regularEvaluation _ (regularOne (k := k) (H := H)) a = a := by
  change (a • (1 : H → k)) (1 : H) = a
  simp

/-- The multiplication corresponds to the tensor product of the two evaluations at identity. -/
theorem regularEvaluation_mul_tmul (f g : H → k) :
    regularEvaluation _ (regularMul (k := k) (H := H)) (f ⊗ₜ[k] g) = f 1 * g 1 :=
  congrFun (regularMulHom_tmul f g) (1 : H)

/-- Transposing the identity map along evaluation gives the regular algebra unit. -/
theorem regularEvaluation_symm_id :
    (regularEvaluation _).symm (LinearMap.id : k →ₗ[k] k) =
      regularOne (k := k) (H := H) := by
  apply (regularEvaluation _).injective
  rw [Equiv.apply_symm_apply]
  apply LinearMap.ext
  intro a
  exact (regularEvaluation_one_apply a).symm

/-- Transposing the tensor of the two counit maps gives the regular algebra multiplication. -/
theorem regularEvaluation_symm_tensorCounit :
    (regularEvaluation _).symm ((TensorProduct.lid k k).toLinearMap.comp
      (TensorProduct.map (LinearMap.proj (R := k) (1 : H)) (LinearMap.proj (R := k) (1 : H)))) =
      regularMul (k := k) (H := H) := by
  apply (regularEvaluation _).injective
  rw [Equiv.apply_symm_apply]
  apply TensorProduct.ext'
  intro f g
  change H → k at f g
  have ht : (TensorProduct.lid k k) ((TensorProduct.map
      (LinearMap.proj (R := k) (1 : H)) (LinearMap.proj (R := k) (1 : H))) (f ⊗ₜ[k] g)) =
      f 1 * g 1 := by
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
    rfl
  exact ht.trans (regularEvaluation_mul_tmul f g).symm

end InternalAlgebra

end TauCeti.EquivariantObject
