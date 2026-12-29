/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Mod
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Braided
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Limits
public import TauCeti.CategoryTheory.Monoidal.Mod.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RingTheory.Ideal.Basic

/-!
# Regular functions on a finite group

The pointwise algebra of functions with the left translation action represents evaluation at
the identity, as in EGNO, Proposition 8.8.8 and Example 8.8.9(i)–(ii). Taking the identity
fibre gives a symmetric monoidal equivalence with finite-dimensional vector spaces, using the
native balanced coequalizer. Evaluation computes the fibre of a free module.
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
instance trivialActionBraidedFGModuleCat : TensorAction.IsBraided (Discrete H) (FGModuleCat.{u} k) where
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

private abbrev RegularEquivariant (L : Type u) [Monoid L] (K : Type u) [Field K] :=
  EquivariantObject L (FGModuleCat.{u} K)

local notation "E" => RegularEquivariant H k
local notation "AMod" => Mod E 𝓐

private def moduleAction (M : AMod) : (H → k) ⊗[k] M.X.obj →ₗ[k] M.X.obj := by
  let p : 𝓐 ⊗ M.X ⟶ M.X := γ[𝓐, M.X]
  exact p.hom.hom.hom

private def moduleAct (M : AMod) (f : H → k) : M.X.obj →ₗ[k] M.X.obj :=
  (moduleAction M).comp (TensorProduct.mk k (H → k) M.X.obj f)

private theorem moduleAct_one (M : AMod) (x : M.X.obj) :
    moduleAct M 1 x = x := by
  have h := congrArg (fun z : ((𝟙_ (FGModuleCat.{u} k)) ⊗ M.X.obj : FGModuleCat.{u} k) ⟶ M.X.obj ↦
    z.hom.hom ((1 : k) ⊗ₜ[k] x)) (congrArg Hom.hom (ModObj.one_smul_self 𝓐 M.X))
  change moduleAct M ((1 : k) • (1 : H → k)) x = (1 : k) • x at h
  simpa only [one_smul] using h

private theorem moduleAct_mul (M : AMod) (f g : H → k) (x : M.X.obj) :
    moduleAct M (f * g) x = moduleAct M f (moduleAct M g x) := by
  have h := congrArg (fun z : (((𝓐).obj ⊗ (𝓐).obj) ⊗ M.X.obj : FGModuleCat.{u} k) ⟶ M.X.obj ↦
    z.hom.hom ((f ⊗ₜ[k] g) ⊗ₜ[k] x)) (congrArg Hom.hom (ModObj.mul_smul_self 𝓐 M.X))
  change moduleAct M (regularMulHom.hom.hom (f ⊗ₜ[k] g)) x =
    moduleAct M f (moduleAct M g x) at h
  exact (congrArg (fun a : H → k ↦ moduleAct M a x) (regularMulHom_tmul f g)).symm.trans h

private theorem moduleAct_equivariant (M : AMod) (g : H) (f : H → k) (x : M.X.obj) :
    actionLinear M.X g (moduleAct M f x) =
      moduleAct M (regularTranslate g f) (actionLinear M.X g x) := by
  let p : 𝓐 ⊗ M.X ⟶ M.X := γ[𝓐, M.X]
  have h := p.comm ⟨g⟩
  simp only [tensorObj_iso, Iso.trans_hom, TrivialAction.actionTensorObjIso_hom,
    tensorIso_hom, Category.assoc] at h
  have he := congrArg (fun z : ((𝓐).obj ⊗ M.X.obj : FGModuleCat.{u} k) ⟶ M.X.obj ↦
    z.hom.hom (f ⊗ₜ[k] x)) h
  change actionLinear M.X g (moduleAct M f x) =
    moduleAct M (((𝓐).iso ⟨g⟩).hom.hom.hom f) (actionLinear M.X g x) at he
  have hg : ((𝓐).iso ⟨g⟩).hom.hom.hom f = regularTranslate g f :=
    funext fun t ↦ regularFunctions_iso_hom_apply g t f
  exact he.trans (congrArg (fun a : H → k ↦ moduleAct M a (actionLinear M.X g x)) hg)

private theorem moduleAct_natural {M N : AMod} (φ : M ⟶ N) (f : H → k) (x : M.X.obj) :
    φ.hom.hom.hom.hom (moduleAct M f x) = moduleAct N f (φ.hom.hom.hom.hom x) := by
  have h := congrArg Hom.hom (IsModHom.smul_hom (A := 𝓐) (f := φ.hom))
  exact congrArg (fun z : ((𝓐).obj ⊗ M.X.obj : FGModuleCat.{u} k) ⟶ N.X.obj ↦ z.hom.hom (f ⊗ₜ[k] x)) h

omit [Group H] [Finite H] in
private theorem delta_mul_fun [DecidableEq H] (g : H) (f : H → k) :
    regularDelta g * f = f g • regularDelta g := by
  funext h
  by_cases he : h = g
  · subst h
    simp [regularDelta]
  · simp [regularDelta, he]

omit [Group H] [Finite H] in
private theorem delta_mul_delta [DecidableEq H] (g h : H) :
    (regularDelta (k := k) g) * regularDelta h = if g = h then regularDelta g else 0 := by
  rw [delta_mul_fun]
  by_cases he : g = h <;> simp [regularDelta, he]

omit [Group H] [Finite H] in
private theorem sum_delta [DecidableEq H] [Fintype H] :
    ∑ g : H, regularDelta (k := k) g = 1 := by
  funext h
  simp [Finset.sum_apply, regularDelta]

private def moduleActLinear (M : AMod) (x : M.X.obj) : (H → k) →ₗ[k] M.X.obj :=
  (moduleAction M).comp ((TensorProduct.mk k (H → k) M.X.obj).flip x)

private theorem moduleAct_delta_delta [DecidableEq H] (M : AMod) (g h : H)
    (x : M.X.obj) :
    moduleAct M (regularDelta g) (moduleAct M (regularDelta h) x) =
      if g = h then moduleAct M (regularDelta g) x else 0 := by
  rw [← moduleAct_mul, delta_mul_delta]
  by_cases he : g = h
  · simp only [ite_eq_left he]
  · simp only [ite_eq_right he]
    exact (moduleActLinear M x).map_zero

private theorem moduleAct_sum_delta [DecidableEq H] [Fintype H] (M : AMod) (x : M.X.obj) :
    ∑ g : H, moduleAct M (regularDelta g) x = x := by
  calc
    ∑ g : H, moduleAct M (regularDelta g) x = moduleActLinear M x (∑ g : H, regularDelta g) :=
      (map_sum (moduleActLinear M x) _ _).symm
    _ = x := by rw [sum_delta]; exact moduleAct_one M x

private theorem actionLinear_delta [DecidableEq H] (M : AMod) (g h : H) (x : M.X.obj) :
    actionLinear M.X g (moduleAct M (regularDelta h) x) =
      moduleAct M (regularDelta (g * h)) (actionLinear M.X g x) := by
  rw [moduleAct_equivariant, regularTranslate_delta]

private noncomputable def fibreSubmodule (M : AMod) : Submodule k M.X.obj := by
  classical
  exact LinearMap.range (moduleAct M (regularDelta 1))

private theorem mem_fibreSubmodule (M : AMod) (x : M.X.obj) :
    x ∈ fibreSubmodule M ↔ (by classical exact moduleAct M (regularDelta 1) x = x) := by
  classical
  have hproj (y : M.X.obj) : moduleAct M (regularDelta 1) (moduleAct M (regularDelta 1) y) =
      moduleAct M (regularDelta 1) y := by
    simpa using moduleAct_delta_delta M 1 1 y
  constructor
  · rintro ⟨y, rfl⟩
    exact hproj y
  · intro h
    exact ⟨x, h⟩

private noncomputable def transportToFibre (M : AMod) (g : H) :
    M.X.obj →ₗ[k] fibreSubmodule M := by
  classical
  refine ((actionLinear M.X g⁻¹).comp (moduleAct M (regularDelta g))).codRestrict _ fun x ↦ ?_
  change actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) x) ∈ fibreSubmodule M
  rw [actionLinear_delta, inv_mul_cancel]
  exact LinearMap.mem_range_self _ _

private def transportFromFibre (M : AMod) (g : H) :
    fibreSubmodule M →ₗ[k] M.X.obj :=
  (actionLinear M.X g).comp (fibreSubmodule M).subtype

omit [Finite H] in
private theorem actionLinear_inv_cancel (X : E) (g : H) (x : X.obj) :
    actionLinear X g⁻¹ (actionLinear X g x) = x := by
  rw [← actionLinear_mul, inv_mul_cancel, actionLinear_one]
  rfl

omit [Finite H] in
private theorem actionLinear_cancel_inv (X : E) (g : H) (x : X.obj) :
    actionLinear X g (actionLinear X g⁻¹ x) = x := by
  rw [← actionLinear_mul, mul_inv_cancel, actionLinear_one]
  rfl

private theorem transport_roundtrip (M : AMod) (g : H) (x : M.X.obj) :
    (by
      classical
      exact transportFromFibre M g (transportToFibre M g x) = moduleAct M (regularDelta g) x) := by
  classical
  change actionLinear M.X g (actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) x)) = _
  exact actionLinear_cancel_inv _ _ _

private theorem transportFromFibre_fixed (M : AMod) (g : H) (x : fibreSubmodule M) :
    (by classical exact moduleAct M (regularDelta g) (transportFromFibre M g x) =
      transportFromFibre M g x) := by
  classical
  have hx := (mem_fibreSubmodule M x).mp x.property
  change moduleAct M (regularDelta g) (actionLinear M.X g x) = actionLinear M.X g x
  have h := actionLinear_delta M g 1 x.val
  rw [mul_one, hx] at h
  exact h.symm

private theorem transportToFibre_from (M : AMod) (g h : H) (x : fibreSubmodule M) :
    (by classical exact transportToFibre M g (transportFromFibre M h x) =
      if g = h then x else 0) := by
  classical
  have hf := transportFromFibre_fixed M h x
  have hp := moduleAct_delta_delta M g h (transportFromFibre M h x)
  rw [hf] at hp
  by_cases e : g = h
  · subst h
    simp only [ite_eq_left, eq_self]
    apply Subtype.ext
    change actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) (transportFromFibre M g x)) = x.val
    rw [hf]
    exact actionLinear_inv_cancel _ _ _
  · simp only [ite_eq_right e] at hp ⊢
    apply Subtype.ext
    change actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) (transportFromFibre M h x)) = 0
    rw [hp, map_zero]

private noncomputable def fibreCoordinates (M : AMod) :
    M.X.obj ≃ₗ[k] (H → fibreSubmodule M) := by
  classical
  letI := Fintype.ofFinite H
  refine LinearEquiv.ofLinearMap (LinearMap.pi (transportToFibre M))
    (∑ g : H, (transportFromFibre M g).comp (LinearMap.proj g)) ?_ ?_
  · apply LinearMap.ext
    intro y
    funext g
    change transportToFibre M g
      ((∑ h : H, (transportFromFibre M h).comp (LinearMap.proj h)) y) = y g
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    simp [transportToFibre_from]
  · apply LinearMap.ext
    intro x
    change (∑ g : H, (transportFromFibre M g).comp (LinearMap.proj g))
      (fun g ↦ transportToFibre M g x) = x
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, transport_roundtrip]
      using moduleAct_sum_delta M x

private def productTranslate (V : FGModuleCat.{u} k) (g : H) :
    (H → V) →ₗ[k] (H → V) :=
  LinearMap.pi fun h ↦ LinearMap.proj (g⁻¹ * h)

private def productAction (V : FGModuleCat.{u} k) : Action (FGModuleCat.{u} k) H := by
  letI := Fintype.ofFinite H
  exact
    { V := FGModuleCat.of k (H → V)
      ρ :=
        { toFun := fun g ↦ End.of (FGModuleCat.ofHom (productTranslate V g))
          map_one' := by
            apply End.ext
            ext f h
            change f ((1 : H)⁻¹ * h) = f h
            simp
          map_mul' := fun g g' ↦ by
            apply End.ext
            ext f h
            change f ((g * g')⁻¹ * h) = f (g'⁻¹ * (g⁻¹ * h))
            simp [mul_assoc] } }

private def productObject (V : FGModuleCat.{u} k) : E :=
  (equivAction (FGModuleCat.{u} k) H).inverse.obj (productAction V)

private theorem productObject_iso_hom_apply (V : FGModuleCat.{u} k)
    (g h : H) (x : H → V) :
    ((productObject V).iso ⟨g⟩).hom.hom.hom x h = x (g⁻¹ * h) :=
  congrArg (fun a ↦ a.hom.hom x h) (Action.ofAction_obj_iso_hom (productAction V) g)

private def coordinateAction (V : FGModuleCat.{u} k) :
    (H → k) →ₗ[k] (H → V) →ₗ[k] (H → V) where
  toFun f := LinearMap.pi fun h ↦ f h • LinearMap.proj h
  map_add' f g := by
    apply LinearMap.ext
    intro x
    funext h
    change (f h + g h) • x h = f h • x h + g h • x h
    exact add_smul _ _ _
  map_smul' a f := by
    apply LinearMap.ext
    intro x
    funext h
    change (a * f h) • x h = a • (f h • x h)
    exact mul_smul _ _ _

private def productActionHom (V : FGModuleCat.{u} k) : 𝓐 ⊗ productObject V ⟶ productObject V where
  hom := ⟨ModuleCat.ofHom (TensorProduct.lift (coordinateAction V))⟩
  comm c := by
    simp only [tensorObj_iso, Iso.trans_hom, TrivialAction.actionTensorObjIso_hom,
      tensorIso_hom, Category.assoc]
    apply fgTensor_hom_ext
    intro (f : H → k) (x : H → V)
    funext h
    change ((productObject V).iso c).hom.hom.hom (fun h ↦ f h • x h) h =
      ((𝓐).iso c).hom.hom.hom f h • ((productObject V).iso c).hom.hom.hom x h
    rw [productObject_iso_hom_apply, regularFunctions_iso_hom_apply, productObject_iso_hom_apply]

@[instance_reducible]
private def productModObj (V : FGModuleCat.{u} k) :
    ModObj 𝓐 (productObject (H := H) V) where
  smul := productActionHom V
  one_smul := by
    apply hom_ext
    apply fgTensor_hom_ext
    intro (a : k) (x : H → V)
    funext h
    change ((a • (1 : H → k)) h) • x h = a • x h
    simp
  mul_smul := by
    apply hom_ext
    apply FGModuleCat.hom_ext
    let F := H → k
    let U := H → V
    let p : F ⊗[k] U →ₗ[k] U := TensorProduct.lift (coordinateAction V)
    let m : F ⊗[k] F →ₗ[k] F := regularMulHom.hom.hom
    change p.comp (m.rTensor U) =
      p.comp ((p.lTensor F).comp (TensorProduct.assoc k F F U).toLinearMap)
    apply TensorProduct.ext'
    intro z x
    induction z using TensorProduct.inductionOn with
    | tmul f g =>
      have hm := regularMulHom_tmul f g
      change m (f ⊗ₜ[k] g) = f * g at hm
      funext h
      change (m (f ⊗ₜ[k] g)) h • x h = f h • (g h • x h)
      rw [hm]
      exact mul_smul _ _ _
    | add z w hz hw =>
      simp only [TensorProduct.add_tmul, map_add, hz, hw]

private def productModule (V : FGModuleCat.{u} k) :
    Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)) where
  X := productObject V
  mod := productModObj V

private theorem regularModule_act (f g : H → k) :
    moduleAct (Mod.regular (𝓐)) f g = f * g :=
  regularMulHom_tmul f g

private def regularModuleIdeal {M : AMod} (i : M ⟶ Mod.regular (𝓐)) : Ideal (H → k) where
  carrier := Set.range i.hom.hom.hom.hom
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨moduleAct M a x, (moduleAct_natural i a x).trans (regularModule_act a _)⟩

private theorem regularModuleIdeal_translate {M : AMod} (i : M ⟶ Mod.regular (𝓐))
    (g : H) (f : H → k) (hf : f ∈ regularModuleIdeal i) :
    regularTranslate g f ∈ regularModuleIdeal i := by
  obtain ⟨x, rfl⟩ := hf
  refine ⟨actionLinear M.X g x, ?_⟩
  funext h
  have he := congrArg (fun z ↦ z.hom.hom x h) (i.hom.comm ⟨g⟩)
  exact he.symm.trans (regularFunctions_iso_hom_apply g h _)

private theorem regularModuleIdeal_eq_bot_or_top {M : AMod} (i : M ⟶ Mod.regular (𝓐)) :
    regularModuleIdeal i = ⊥ ∨ regularModuleIdeal i = ⊤ :=
  regularTranslate_ideal_eq_bot_or_top _ (regularModuleIdeal_translate i)

private def fibreMap {M N : AMod} (φ : M ⟶ N) : fibreSubmodule M →ₗ[k] fibreSubmodule N := by
  classical
  refine (φ.hom.hom.hom.hom.comp (fibreSubmodule M).subtype).codRestrict _ fun x ↦ ?_
  apply (mem_fibreSubmodule N _).mpr
  change moduleAct N (regularDelta 1) (φ.hom.hom.hom.hom x.val) = φ.hom.hom.hom.hom x.val
  rw [← moduleAct_natural, (mem_fibreSubmodule M _).mp x.property]

private def fibreFunctor :
    Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)) ⥤ FGModuleCat.{u} k where
  obj M := FGModuleCat.of k (fibreSubmodule M)
  map φ := FGModuleCat.ofHom (fibreMap φ)
  map_id M := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_comp φ ψ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

private theorem moduleAct_product_apply (V : FGModuleCat.{u} k)
    (f : H → k) (x : H → V) (g : H) :
    moduleAct (productModule V) f x g = f g • x g := by
  change (TensorProduct.lift (coordinateAction V)) (f ⊗ₜ[k] x) g = _
  exact congrFun (TensorProduct.lift.tmul f x) g

private theorem transportToFibre_smul (M : AMod) (g : H) (f : H → k) (x : M.X.obj) :
    transportToFibre M g (moduleAct M f x) = f g • transportToFibre M g x := by
  classical
  apply Subtype.ext
  change actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) (moduleAct M f x)) =
    f g • actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) x)
  rw [← moduleAct_mul, delta_mul_fun]
  have he := (moduleActLinear M x).map_smul (f g) (regularDelta g)
  change moduleAct M (f g • regularDelta g) x = f g • moduleAct M (regularDelta g) x at he
  rw [he, map_smul]

private theorem transportToFibre_equivariant (M : AMod) (g h : H) (x : M.X.obj) :
    transportToFibre M g (actionLinear M.X h x) =
      transportToFibre M (h⁻¹ * g) x := by
  classical
  apply Subtype.ext
  change actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) (actionLinear M.X h x)) =
    actionLinear M.X (h⁻¹ * g)⁻¹ (moduleAct M (regularDelta (h⁻¹ * g)) x)
  have he := actionLinear_delta M h (h⁻¹ * g) x
  rw [← mul_assoc, mul_inv_cancel, one_mul] at he
  rw [← he, ← actionLinear_mul]
  simp only [mul_inv_rev, inv_inv]

private def productMapHom {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    productObject (H := H) V ⟶ productObject W where
  hom := ⟨ModuleCat.ofHom
    (LinearMap.pi fun g : H ↦ f.hom.hom.comp (LinearMap.proj g))⟩
  comm c := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : H → V)
    funext h
    change ((productObject (H := H) W).iso c).hom.hom.hom (fun g ↦ f.hom.hom (x g)) h =
      f.hom.hom (((productObject (H := H) V).iso c).hom.hom.hom x h)
    rw [productObject_iso_hom_apply, productObject_iso_hom_apply]

private def productMap {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    productModule (H := H) V ⟶ productModule W :=
  Mod.Hom.mk' (productMapHom f) (by
    apply hom_ext
    apply fgTensor_hom_ext
    intro (a : H → k) (x : H → V)
    funext g
    change f.hom.hom (a g • x g) = a g • f.hom.hom (x g)
    exact map_smul _ _ _)

private def productFunctor :
    FGModuleCat.{u} k ⥤ Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)) where
  obj := productModule
  map := productMap
  map_id V := by
    apply Mod.Hom.ext
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply Mod.Hom.ext
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private def fibreCoordinateIso (M : AMod) :
    M ≅ productModule (H := H) (FGModuleCat.of k (fibreSubmodule M)) := by
  letI := Fintype.ofFinite H
  let e := (fibreCoordinates M).toFGModuleCatIso
  let i : M.X ≅ (productModule (H := H) (FGModuleCat.of k (fibreSubmodule M))).X :=
    isoMk e fun c ↦ by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext g
      change ((productObject (H := H) (FGModuleCat.of k (fibreSubmodule M))).iso c).hom.hom.hom
        (fun h ↦ transportToFibre M h x) g =
        transportToFibre M g (actionLinear M.X c.as x)
      rw [productObject_iso_hom_apply]
      exact (transportToFibre_equivariant M g c.as x).symm
  refine Mod.mkIso i ?_
  apply hom_ext
  apply fgTensor_hom_ext
  intro (f : H → k) x
  funext g
  change transportToFibre M g (moduleAct M f x) =
    moduleAct (productModule (FGModuleCat.of k (fibreSubmodule M))) f
      (fun h ↦ transportToFibre M h x) g
  rw [moduleAct_product_apply, transportToFibre_smul]

private theorem fibreCoordinateIso_apply (M : AMod) (x : M.X.obj) (g : H) :
    (fibreCoordinateIso M).hom.hom.hom.hom x g = transportToFibre M g x := by
  simp only [fibreCoordinateIso, Mod.mkIso_hom_hom]
  rfl

private def fibreProductEval (V : FGModuleCat.{u} k) :
    fibreSubmodule (productModule (H := H) V) ≃ₗ[k] V := by
  classical
  let q : (H → V) →ₗ[k] V := LinearMap.proj 1
  let j : V →ₗ[k] (H → V) := LinearMap.pi fun g ↦ if g = 1 then LinearMap.id else 0
  refine LinearEquiv.ofLinearMap (q.comp (fibreSubmodule (productModule V)).subtype)
    (j.codRestrict _ fun x ↦ ?_) ?_ ?_
  · apply (mem_fibreSubmodule (productModule V) _).mpr
    funext g
    rw [moduleAct_product_apply]
    change (regularDelta (1 : H)) g • ((if g = 1 then LinearMap.id else 0) x) =
      (if g = 1 then LinearMap.id else 0) x
    by_cases he : g = 1 <;> simp [regularDelta, he]
  · apply LinearMap.ext
    intro x
    change j x 1 = x
    simp [j]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    have he := congrFun ((mem_fibreSubmodule (productModule V) _).mp x.property) g
    have hf := (moduleAct_product_apply V (regularDelta (1 : H)) (x.val : H → V) g).symm.trans he
    change ((if g = 1 then LinearMap.id else 0) (x.val 1)) = x.val g
    by_cases he : g = 1
    · subst g
      simp
    · simpa [regularDelta, he] using hf

omit [Finite H] in
private theorem actionLinear_comm {M N : E} (f : M ⟶ N) (g : H) (x : M.obj) :
    actionLinear N g (f.hom.hom.hom x) = f.hom.hom.hom (actionLinear M g x) := by
  exact congrArg (fun z ↦ z.hom.hom x) (f.comm ⟨g⟩)

private theorem transportToFibre_natural {M N : AMod} (f : M ⟶ N) (g : H) (x : M.X.obj) :
    transportToFibre N g (f.hom.hom.hom.hom x) = fibreMap f (transportToFibre M g x) := by
  classical
  apply Subtype.ext
  change actionLinear N.X g⁻¹ (moduleAct N (regularDelta g) (f.hom.hom.hom.hom x)) =
    f.hom.hom.hom.hom (actionLinear M.X g⁻¹ (moduleAct M (regularDelta g) x))
  rw [← moduleAct_natural, actionLinear_comm]

private def fibresUnit :
    𝟭 (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H))) ≅
      (fibreFunctor (H := H)) ⋙ productFunctor :=
  NatIso.ofComponents fibreCoordinateIso fun {_ _} f ↦ by
    apply Mod.Hom.ext
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    change (fibreCoordinateIso _).hom.hom.hom.hom (f.hom.hom.hom.hom x) g =
      fibreMap f ((fibreCoordinateIso _).hom.hom.hom.hom x g)
    rw [fibreCoordinateIso_apply, fibreCoordinateIso_apply]
    exact transportToFibre_natural f g x

private def fibresCounit :
    (productFunctor (H := H)) ⋙ fibreFunctor ≅ 𝟭 (FGModuleCat.{u} k) :=
  NatIso.ofComponents (fun V ↦ (fibreProductEval (H := H) V).toFGModuleCatIso) fun {_ _} f ↦ by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Internal modules over regular functions are equivalent to finite-dimensional vector spaces.
The functor takes the fibre cut out by the idempotent at the identity. -/
def regularFibreEquivalence :
    Mod (EquivariantObject H (FGModuleCat.{u} k)) (regularFunctions (k := k) (G := H)) ≌
      FGModuleCat.{u} k where
  functor := fibreFunctor
  inverse := productFunctor
  unitIso := fibresUnit
  counitIso := fibresCounit
  functor_unitIso_comp M := by
    classical
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [fibresUnit, fibresCounit]
    change (fibreCoordinateIso M).hom.hom.hom.hom x.val 1 = x
    rw [fibreCoordinateIso_apply]
    apply Subtype.ext
    change actionLinear M.X ((1 : H)⁻¹) (moduleAct M (regularDelta 1) x.val) = x.val
    rw [inv_one, actionLinear_one]
    exact (mem_fibreSubmodule M _).mp x.property

private def cofreeRegularAction : FGModuleCat.{u} k ⥤ E where
  obj := productObject
  map := productMapHom
  map_id _ := by
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp _ _ := by
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private def cofreeLift {X : E} {V : FGModuleCat.{u} k} (f : X.obj ⟶ V) :
    X ⟶ productObject (H := H) V where
  hom := ⟨ModuleCat.ofHom (LinearMap.pi fun g : H ↦ f.hom.hom.comp (actionLinear X g⁻¹))⟩
  comm c := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    change ((productObject (H := H) V).iso c).hom.hom.hom
      (fun h ↦ f.hom.hom (actionLinear X h⁻¹ x)) g =
      f.hom.hom (actionLinear X g⁻¹ (actionLinear X c.as x))
    rw [productObject_iso_hom_apply, ← actionLinear_mul]
    simp

private def cofreeRegularHomEquiv (X : E) (V : FGModuleCat.{u} k) :
    (X.obj ⟶ V) ≃ (X ⟶ productObject (H := H) V) where
  toFun := cofreeLift
  invFun f := ⟨ModuleCat.ofHom ((LinearMap.proj (1 : H)).comp f.hom.hom.hom)⟩
  left_inv f := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom.hom (actionLinear X ((1 : H)⁻¹) x) = f.hom.hom x
    rw [inv_one, actionLinear_one]
    rfl
  right_inv f := by
    apply hom_ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    have h := congrArg (fun a ↦ a.hom.hom x (1 : H)) (f.comm ⟨g⁻¹⟩)
    change ((productObject (H := H) V).iso ⟨g⁻¹⟩).hom.hom.hom (f.hom.hom.hom x) 1 =
      f.hom.hom.hom (actionLinear X g⁻¹ x) 1 at h
    have e := productObject_iso_hom_apply (H := H) V g⁻¹ 1 (f.hom.hom.hom x)
    rw [inv_inv, mul_one] at e
    exact h.symm.trans e

private def cofreeRegularAdjunction :
    forget H (FGModuleCat.{u} k) ⊣ cofreeRegularAction (H := H) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := cofreeRegularHomEquiv
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

open Limits BraidedCategory

private def forgetTensorLeftIso (X : E) :
    tensorLeft X ⋙ forget H (FGModuleCat.{u} k) ≅
      forget H (FGModuleCat.{u} k) ⋙ tensorLeft X.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)

private def forgetTensorRightIso (X : E) :
    MonoidalCategory.tensorRight X ⋙ forget H (FGModuleCat.{u} k) ≅
      forget H (FGModuleCat.{u} k) ⋙ MonoidalCategory.tensorRight X.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)

scoped instance regularTrivialActionPreservesColimits (c : Discrete H) :
    PreservesColimitsOfSize.{0, 0} (actionLeft (FGModuleCat.{u} k) c) :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0} (𝟭 (FGModuleCat.{u} k)))

scoped instance regularTensorLeftPreservesColimits
    (X : EquivariantObject H (FGModuleCat.{u} k)) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) where
  preservesColimitsOfShape := by
    intro J _
    let F := forget H (FGModuleCat.{u} k)
    let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
    have := preservesColimitsOfShape_of_natIso (J := J) (forgetTensorLeftIso X).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves (tensorLeft X) F

scoped instance regularTensorRightPreservesColimits
    (X : EquivariantObject H (FGModuleCat.{u} k)) :
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) where
  preservesColimitsOfShape := by
    intro J _
    let F := forget H (FGModuleCat.{u} k)
    let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
    have := preservesColimitsOfShape_of_natIso (J := J) (forgetTensorRightIso X).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves (MonoidalCategory.tensorRight X) F

private def fibreTensorProjection (M N : AMod) :
    M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  Mod.tensorπ M N

private abbrev FibreTensor (M N : AMod) :=
  (fibreSubmodule M) ⊗[k] (fibreSubmodule N)

private abbrev tensorFibreSpace (M N : AMod) : FGModuleCat.{u} k :=
  FGModuleCat.of k (FibreTensor M N)

private def tensorSeedLinear (M N : AMod) :
    M.X.obj ⊗[k] N.X.obj →ₗ[k] (H → FibreTensor M N) :=
  LinearMap.pi fun g ↦ TensorProduct.map (transportToFibre M g) (transportToFibre N g)

private theorem tensorSeedLinear_tmul (M N : AMod) (x : M.X.obj) (y : N.X.obj) (g : H) :
    tensorSeedLinear M N (x ⊗ₜ[k] y) g =
      transportToFibre M g x ⊗ₜ[k] transportToFibre N g y :=
  TensorProduct.map_tmul _ _ _ _

private def tensorSeed (M N : AMod) :
    M.X ⊗ N.X ⟶ productObject (H := H) (tensorFibreSpace M N) where
  hom := ⟨ModuleCat.ofHom (tensorSeedLinear M N)⟩
  comm c := by
    simp only [tensorObj_iso, Iso.trans_hom, TrivialAction.actionTensorObjIso_hom,
      tensorIso_hom, Category.assoc]
    apply fgTensor_hom_ext
    intro x y
    funext g
    change ((productObject (H := H) (tensorFibreSpace M N)).iso c).hom.hom.hom
      (tensorSeedLinear M N (x ⊗ₜ[k] y)) g =
        tensorSeedLinear M N
          (actionLinear M.X c.as x ⊗ₜ[k] actionLinear N.X c.as y) g
    rw [productObject_iso_hom_apply, tensorSeedLinear_tmul, tensorSeedLinear_tmul,
      transportToFibre_equivariant, transportToFibre_equivariant]

private theorem tensorSeed_balanced (M N : AMod) :
    ((β_ 𝓐 M.X).inv ≫ γ[𝓐, M.X]) ▷ N.X ≫ tensorSeed M N =
      (α_ M.X 𝓐 N.X).hom ≫ M.X ◁ γ[𝓐, N.X] ≫ tensorSeed M N := by
  apply hom_ext
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z y
  induction z using TensorProduct.inductionOn with
  | tmul x f =>
    funext g
    let a : H → k := f
    change tensorSeedLinear M N (moduleAct M a x ⊗ₜ[k] y) g =
      tensorSeedLinear M N (x ⊗ₜ[k] moduleAct N a y) g
    rw [tensorSeedLinear_tmul, tensorSeedLinear_tmul, transportToFibre_smul,
      transportToFibre_smul]
    exact (TensorProduct.smul_tmul' (a g) (transportToFibre M g x) (transportToFibre N g y)).trans
      (TensorProduct.tmul_smul (a g) (transportToFibre M g x) (transportToFibre N g y)).symm
  | add z z' hz hz' =>
    simp only [TensorProduct.add_tmul, map_add, hz, hz']

private def tensorQuotientCoordinates (M N : AMod) :
    (M ⊗ N).X ⟶ productObject (H := H) (tensorFibreSpace M N) :=
  Mod.tensorDesc (tensorSeed M N) (tensorSeed_balanced M N)

private theorem tensorQuotientCoordinates_tmul (M N : AMod)
    (x : M.X.obj) (y : N.X.obj) (g : H) :
    (tensorQuotientCoordinates M N).hom.hom.hom
      ((fibreTensorProjection M N).hom.hom.hom (x ⊗ₜ[k] y)) g =
        transportToFibre M g x ⊗ₜ[k] transportToFibre N g y := by
  have h := Mod.tensorπ_tensorDesc (tensorSeed M N) (tensorSeed_balanced M N)
  exact (congrArg (fun z ↦ z.hom.hom.hom (x ⊗ₜ[k] y) g) h).trans
    (tensorSeedLinear_tmul M N x y g)

private def tensorπLinear (M N : AMod) :
    M.X.obj ⊗[k] N.X.obj →ₗ[k] (M ⊗ N).X.obj :=
  (fibreTensorProjection M N).hom.hom.hom

private theorem moduleAct_tensorπ_tmul (M N : AMod) (a : H → k)
    (x : M.X.obj) (y : N.X.obj) :
    moduleAct (M ⊗ N) a (tensorπLinear M N (x ⊗ₜ[k] y)) =
      tensorπLinear M N (moduleAct M a x ⊗ₜ[k] y) := by
  have h := Mod.whiskerLeft_tensorπ_smul M N
  exact congrArg (fun z ↦ z.hom.hom.hom (a ⊗ₜ[k] (x ⊗ₜ[k] y))) h

private theorem tensorπ_balanced_tmul (M N : AMod) (a : H → k)
    (x : M.X.obj) (y : N.X.obj) :
    tensorπLinear M N (moduleAct M a x ⊗ₜ[k] y) =
      tensorπLinear M N (x ⊗ₜ[k] moduleAct N a y) := by
  have h := Mod.tensorπ_condition M N
  exact congrArg (fun z ↦ z.hom.hom.hom ((x ⊗ₜ[k] a) ⊗ₜ[k] y)) h

private theorem transportToFibre_one_val (M : AMod) (x : M.X.obj) :
    (by classical exact (transportToFibre M 1 x).val = moduleAct M (regularDelta 1) x) := by
  classical
  change actionLinear M.X ((1 : H)⁻¹) (moduleAct M (regularDelta 1) x) = _
  rw [inv_one, actionLinear_one]
  rfl

private theorem transportToFibre_one_of_mem (M : AMod) (x : fibreSubmodule M) :
    transportToFibre M 1 x.val = x := by
  classical
  apply Subtype.ext
  exact (transportToFibre_one_val M x.val).trans ((mem_fibreSubmodule M _).mp x.property)

private def tensorFibreForwardUnderlying (M N : AMod) :
    (M ⊗ N).X.obj →ₗ[k] FibreTensor M N :=
  (LinearMap.proj (1 : H)).comp (tensorQuotientCoordinates M N).hom.hom.hom

private def tensorFibreForward (M N : AMod) :
    fibreSubmodule (M ⊗ N) →ₗ[k] FibreTensor M N :=
  (tensorFibreForwardUnderlying M N).comp (fibreSubmodule (M ⊗ N)).subtype

private def tensorFibreInverseUnderlying (M N : AMod) :
    FibreTensor M N →ₗ[k] (M ⊗ N).X.obj :=
  (tensorπLinear M N).comp
    (TensorProduct.map (fibreSubmodule M).subtype (fibreSubmodule N).subtype)

private theorem tensorFibreInverseUnderlying_tmul (M N : AMod)
    (x : fibreSubmodule M) (y : fibreSubmodule N) :
    tensorFibreInverseUnderlying M N (x ⊗ₜ[k] y) =
      tensorπLinear M N (x.val ⊗ₜ[k] y.val) := by
  exact congrArg (fun z ↦ tensorπLinear M N z)
    (TensorProduct.map_tmul (fibreSubmodule M).subtype (fibreSubmodule N).subtype x y)

private def tensorFibreInverse (M N : AMod) :
    FibreTensor M N →ₗ[k] fibreSubmodule (M ⊗ N) := by
  classical
  have hp : (moduleAct (M ⊗ N) (regularDelta 1)).comp (tensorFibreInverseUnderlying M N) =
      tensorFibreInverseUnderlying M N := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, tensorFibreInverseUnderlying_tmul, moduleAct_tensorπ_tmul,
      (mem_fibreSubmodule M _).mp x.property]
  exact (tensorFibreInverseUnderlying M N).codRestrict _ fun z ↦
    (mem_fibreSubmodule (M ⊗ N) _).mpr (congrArg (fun f ↦ f z) hp)

private theorem tensorπLinear_surjective (M N : AMod) :
    Function.Surjective (tensorπLinear M N) := by
  let F := forget H (FGModuleCat.{u} k)
  let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
  have : Epi (fibreTensorProjection M N) := by
    unfold fibreTensorProjection
    infer_instance
  have h : Epi (F.map (fibreTensorProjection M N)) := F.map_epi _
  exact (FGModuleCat.epi_iff_surjective _).mp h

private theorem tensorFibreForwardInverse (M N : AMod) :
    (tensorFibreForward M N).comp (tensorFibreInverse M N) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  change tensorFibreForwardUnderlying M N (tensorFibreInverseUnderlying M N (x ⊗ₜ[k] y)) =
    x ⊗ₜ[k] y
  rw [tensorFibreInverseUnderlying_tmul]
  have h : tensorFibreForwardUnderlying M N (tensorπLinear M N (x.val ⊗ₜ[k] y.val)) =
      transportToFibre M 1 x.val ⊗ₜ[k] transportToFibre N 1 y.val :=
    tensorQuotientCoordinates_tmul M N x.val y.val 1
  rw [transportToFibre_one_of_mem, transportToFibre_one_of_mem] at h
  exact h

private theorem tensorFibreInverseForwardUnderlying (M N : AMod) :
    (tensorFibreInverseUnderlying M N).comp (tensorFibreForwardUnderlying M N) =
      (by classical exact moduleAct (M ⊗ N) (regularDelta 1)) := by
  classical
  have he : ((tensorFibreInverseUnderlying M N).comp (tensorFibreForwardUnderlying M N)).comp
      (tensorπLinear M N) = (moduleAct (M ⊗ N) (regularDelta 1)).comp (tensorπLinear M N) := by
    apply TensorProduct.ext'
    intro x y
    change tensorFibreInverseUnderlying M N
      (tensorFibreForwardUnderlying M N (tensorπLinear M N (x ⊗ₜ[k] y))) =
        moduleAct (M ⊗ N) (regularDelta 1) (tensorπLinear M N (x ⊗ₜ[k] y))
    have h : tensorFibreForwardUnderlying M N (tensorπLinear M N (x ⊗ₜ[k] y)) =
        transportToFibre M 1 x ⊗ₜ[k] transportToFibre N 1 y :=
      tensorQuotientCoordinates_tmul M N x y 1
    rw [h, tensorFibreInverseUnderlying_tmul, transportToFibre_one_val, transportToFibre_one_val,
      moduleAct_tensorπ_tmul]
    have hproj : moduleAct M (regularDelta 1) (moduleAct M (regularDelta 1) x) =
        moduleAct M (regularDelta 1) x := by
      simpa using moduleAct_delta_delta M 1 1 x
    exact (tensorπ_balanced_tmul M N (regularDelta 1) (moduleAct M (regularDelta 1) x) y).symm.trans
      (congrArg (fun z : M.X.obj ↦ tensorπLinear M N (z ⊗ₜ[k] y)) hproj)
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := tensorπLinear_surjective M N z
  exact congrArg (fun f ↦ f w) he

private theorem tensorFibreInverseForward (M N : AMod) :
    (tensorFibreInverse M N).comp (tensorFibreForward M N) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((tensorFibreInverseUnderlying M N).comp (tensorFibreForwardUnderlying M N)) x.val =
    x.val
  rw [tensorFibreInverseForwardUnderlying]
  exact (mem_fibreSubmodule (M ⊗ N) _).mp x.property

private def tensorFibreLinearEquiv (M N : AMod) :
    fibreSubmodule (M ⊗ N) ≃ₗ[k] FibreTensor M N :=
  LinearEquiv.ofLinearMap (tensorFibreForward M N) (tensorFibreInverse M N)
    (tensorFibreForwardInverse M N) (tensorFibreInverseForward M N)

private def fibreTensorUnitEquiv :
    k ≃ₗ[k] fibreSubmodule (𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))) := by
  classical
  let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
  let j : k →ₗ[k] (H → k) := LinearMap.toSpanSingleton k (H → k) (regularDelta 1)
  let q : (H → k) →ₗ[k] k := LinearMap.proj 1
  have hj (a : k) : j a ∈ fibreSubmodule U := by
    apply (mem_fibreSubmodule U _).mpr
    change moduleAct (Mod.regular 𝓐) (regularDelta 1) (j a) = j a
    rw [regularModule_act]
    funext g
    by_cases e : g = 1 <;> simp [j, regularDelta, e]
  refine LinearEquiv.ofLinearMap (j.codRestrict _ hj) (q.comp (fibreSubmodule U).subtype) ?_ ?_
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change j (x.val (1 : H)) = x.val
    have hx := (mem_fibreSubmodule U _).mp x.property
    let z : H → k := x.val
    have hδ : (regularDelta (1 : H)) * z = z :=
      (regularModule_act (regularDelta 1) z).symm.trans hx
    funext g
    have hg := congrFun hδ g
    change (regularDelta (1 : H)) g * z g = z g at hg
    change j (z 1) g = z g
    by_cases e : g = 1
    · subst g
      simp [j, regularDelta]
    · simpa [j, regularDelta, e] using hg
  · apply LinearMap.ext
    intro a
    change j a (1 : H) = a
    simp [j, regularDelta]

private theorem tensorFibreInverse_val_tmul (M N : AMod)
    (x : fibreSubmodule M) (y : fibreSubmodule N) :
    (tensorFibreInverse M N (x ⊗ₜ[k] y)).val = tensorπLinear M N (x.val ⊗ₜ[k] y.val) :=
  tensorFibreInverseUnderlying_tmul M N x y

private theorem tensorFibreInverse_natural_tmul {M M' N N' : AMod}
    (f : M ⟶ M') (g : N ⟶ N') (x : fibreSubmodule M) (y : fibreSubmodule N) :
    fibreMap (f ⊗ₘ g) (tensorFibreInverse M N (x ⊗ₜ[k] y)) =
      tensorFibreInverse M' N' (fibreMap f x ⊗ₜ[k] fibreMap g y) := by
  apply Subtype.ext
  have h := Mod.tensorπ_tensorHom_hom f g
  have he := congrArg (fun z ↦ z.hom.hom.hom (x.val ⊗ₜ[k] y.val)) h
  change (f ⊗ₘ g).hom.hom.hom.hom (tensorFibreInverse M N (x ⊗ₜ[k] y)).val =
    (tensorFibreInverse M' N' (fibreMap f x ⊗ₜ[k] fibreMap g y)).val
  rw [tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul]
  exact he

private def fibreTensorIso (M N : AMod) :
    fibreFunctor.obj M ⊗ fibreFunctor.obj N ≅ fibreFunctor.obj (M ⊗ N) :=
  (tensorFibreLinearEquiv M N).symm.toFGModuleCatIso

private def fibreUnitIso :
    𝟙_ (FGModuleCat.{u} k) ≅
      (fibreFunctor (H := H)).obj (𝟙_ (Mod (RegularEquivariant H k)
        (regularFunctions (k := k) (G := H)))) :=
  (fibreTensorUnitEquiv (H := H)).toFGModuleCatIso

private theorem tensorTriple_ext {U V W T : Type u}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup T] [Module k T]
    {f g : (U ⊗[k] V) ⊗[k] W →ₗ[k] T}
    (h : ∀ x y z, f ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = g ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) : f = g := by
  apply TensorProduct.ext'
  intro w z
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact h x y z
  | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']

open Classical in
private theorem fibreAct_smul_delta (M : AMod) (a : k) (x : fibreSubmodule M) :
    moduleAct M (a • regularDelta 1) x.val = a • x.val := by
  have h := (moduleActLinear M x.val).map_smul a (regularDelta 1)
  change _ = a • moduleAct M (regularDelta 1) x.val at h
  rw [(mem_fibreSubmodule M _).mp x.property] at h
  exact h

private theorem fibreTensor_assoc_val (M N P : AMod)
    (x : fibreSubmodule M) (y : fibreSubmodule N) (z : fibreSubmodule P) :
    (α_ M N P).hom.hom.hom.hom.hom
        (tensorFibreInverse (M ⊗ N) P (tensorFibreInverse M N (x ⊗ₜ[k] y) ⊗ₜ[k] z)).val =
      (tensorFibreInverse M (N ⊗ P) (x ⊗ₜ[k] tensorFibreInverse N P (y ⊗ₜ[k] z))).val := by
  rw [tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul,
    tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul]
  exact congrArg (fun f ↦ f.hom.hom.hom ((x.val ⊗ₜ[k] y.val) ⊗ₜ[k] z.val))
    (Mod.tensorπ_associator_hom_hom M N P)

/-- The tensor and unit isomorphisms for the identity-fibre functor. -/
def regularFibreMonoidalData :
    (regularFibreEquivalence (H := H) (k := k)).functor.CoreMonoidal where
  εIso := fibreUnitIso
  μIso := fibreTensorIso
  μIso_hom_natural_left f N := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    have h := tensorFibreInverse_natural_tmul f (𝟙 N) x y
    rw [tensorHom_id] at h
    exact h.symm
  μIso_hom_natural_right M g := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    have h := tensorFibreInverse_natural_tmul (𝟙 M) g x y
    rw [id_tensorHom] at h
    exact h.symm
  associativity M N P := by
    apply FGModuleCat.hom_ext
    apply tensorTriple_ext
    intro (x : fibreSubmodule M) (y : fibreSubmodule N) (z : fibreSubmodule P)
    exact Subtype.ext (fibreTensor_assoc_val M N P x y z)
  left_unitality M := by
    classical
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (a : k) (x : fibreSubmodule M)
    apply Subtype.ext
    let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
    change a • x.val = (λ_ M).hom.hom.hom.hom.hom
      (tensorFibreInverse U M ((fibreTensorUnitEquiv (H := H)) a ⊗ₜ[k] x)).val
    rw [tensorFibreInverse_val_tmul]
    let d : H → k := a • regularDelta 1
    have h := congrArg (fun f ↦ f.hom.hom.hom (d ⊗ₜ[k] x.val))
      (Mod.tensorπ_leftUnitor_hom_hom M)
    change _ = moduleAct M d x.val at h
    exact (h.trans (fibreAct_smul_delta M a x)).symm
  right_unitality M := by
    classical
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (x : fibreSubmodule M) (a : k)
    apply Subtype.ext
    let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
    change a • x.val = (ρ_ M).hom.hom.hom.hom.hom
      (tensorFibreInverse M U (x ⊗ₜ[k] (fibreTensorUnitEquiv (H := H)) a)).val
    rw [tensorFibreInverse_val_tmul]
    let d : H → k := a • regularDelta 1
    have h := congrArg (fun f ↦ f.hom.hom.hom (x.val ⊗ₜ[k] d))
      (Mod.tensorπ_rightUnitor_hom_hom M)
    change _ = moduleAct M d x.val at h
    exact (h.trans (fibreAct_smul_delta M a x)).symm

/-- The identity fibre is strong monoidal for the native balanced tensor product. -/
noncomputable instance regularFibreEquivalenceMonoidal :
    (regularFibreEquivalence (H := H) (k := k)).functor.Monoidal := by
  exact (regularFibreMonoidalData (H := H) (k := k)).toMonoidal

/-- The strong monoidal comparison for the identity fibre preserves the symmetry. -/
noncomputable instance regularFibreEquivalenceBraided :
    (regularFibreEquivalence (H := H) (k := k)).functor.Braided where
  braided M N := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (x : fibreSubmodule M) (y : fibreSubmodule N)
    apply Subtype.ext
    change (β_ M N).hom.hom.hom.hom.hom
        (tensorFibreInverse M N (x ⊗ₜ[k] y)).val =
      (tensorFibreInverse N M (y ⊗ₜ[k] x)).val
    rw [tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul]
    exact congrArg (fun f ↦ f.hom.hom.hom (x.val ⊗ₜ[k] y.val))
      (Mod.tensorπ_braiding_hom_hom M N)

/-- An equivariant subobject stable under multiplication by regular functions has zero image or
surjects onto the algebra. The closure hypothesis is the factorization of left multiplication
through the equivariant inclusion. -/
theorem regularIdealInclusion_zero_or_surjective
    {X : EquivariantObject H (FGModuleCat.{u} k)}
    (i : X ⟶ 𝓐) [Mono i] (v : 𝓐 ⊗ X ⟶ X)
    (hv : v ≫ i = 𝓐 ◁ i ≫ μ[𝓐]) :
    i.hom.hom.hom = 0 ∨ Function.Surjective i.hom.hom.hom := by
  let _ : ModObj 𝓐 𝓐 := (Mod.regular 𝓐).mod
  let M : AMod := { X := X, mod := TauCeti.CategoryTheory.ModObj.ofMono (M := 𝓐) i v hv }
  let f : M ⟶ Mod.regular 𝓐 :=
    { hom := i, isModHom := TauCeti.CategoryTheory.ModObj.isModHom_ofMono (M := 𝓐) i v hv }
  rcases regularModuleIdeal_eq_bot_or_top f with h | h
  · left
    apply LinearMap.ext
    intro x
    let a : H → k := i.hom.hom.hom x
    have hx : a ∈ regularModuleIdeal f := ⟨x, rfl⟩
    rw [h] at hx
    exact Ideal.mem_bot.mp hx
  · right
    intro a
    have ha : a ∈ regularModuleIdeal f := by rw [h]; trivial
    exact ha

/-- A nonzero equivariant quotient by an ideal of regular functions is isomorphic to the algebra.
The quotient is the categorical coequalizer of the ideal inclusion and a map with zero underlying
linear map. -/
theorem regularIdealQuotient_isIso
    {X Q : EquivariantObject H (FGModuleCat.{u} k)} [Nontrivial Q.obj]
    (i z : X ⟶ 𝓐) [Mono i] (v : 𝓐 ⊗ X ⟶ X)
    (hv : v ≫ i = 𝓐 ◁ i ≫ μ[𝓐]) (hz : z.hom.hom.hom = 0)
    (q : 𝓐 ⟶ Q) (hq : i ≫ q = z ≫ q) (hc : IsColimit (Cofork.ofπ q hq)) :
    IsIso q := by
  rcases regularIdealInclusion_zero_or_surjective i v hv with hi | hi
  · have e : i = z := hom_ext (FGModuleCat.hom_ext (hi.trans hz.symm))
    let s := Cofork.ofπ (𝟙 𝓐) (congrArg (· ≫ 𝟙 𝓐) e)
    let p := hc.desc s
    have hp : q ≫ p = 𝟙 𝓐 := hc.fac s WalkingParallelPair.one
    have h' : p ≫ q = 𝟙 Q := by
      apply Cofork.IsColimit.hom_ext hc
      simp [← Category.assoc, hp]
    exact ⟨⟨p, hp, h'⟩⟩
  · exfalso
    let F := forget H (FGModuleCat.{u} k)
    let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
    have : Epi q := epi_of_isColimit_cofork hc
    have hs := (FGModuleCat.epi_iff_surjective (F.map q)).mp (F.map_epi q)
    obtain ⟨a, b, hab⟩ := exists_pair_ne Q.obj
    apply hab
    have hzero (x : Q.obj) : x = 0 := by
      obtain ⟨y, hy⟩ := hs x
      obtain ⟨w, rfl⟩ := hi y
      have h := congrArg (fun f ↦ f.hom.hom.hom w) hq
      change q.hom.hom.hom (i.hom.hom.hom w) = q.hom.hom.hom (z.hom.hom.hom w) at h
      rw [hz] at h
      exact hy.symm.trans (h.trans (by simp))
    exact (hzero a).trans (hzero b).symm

private abbrev regularFreeModule (X : E) : AMod := (freeMod 𝓐).obj X

private theorem regularFree_act_tmul (X : E) (a f : H → k) (x : X.obj) :
    moduleAct (regularFreeModule X) a (f ⊗ₜ[k] x) = (a * f) ⊗ₜ[k] x := by
  have h := congrArg (fun m : 𝓐 ⊗ (𝓐 ⊗ X) ⟶ 𝓐 ⊗ X ↦
    m.hom.hom.hom (a ⊗ₜ[k] (f ⊗ₜ[k] x))) (freeMod_smul 𝓐 X)
  exact h.trans (congrArg (fun g : H → k ↦ g ⊗ₜ[k] x) (regularMulHom_tmul a f))

private def freeFibreEvalUnderlying (X : E) : (H → k) ⊗[k] X.obj →ₗ[k] X.obj :=
  (TensorProduct.lid k X.obj).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj (1 : H)) LinearMap.id)

omit [Finite H] in
private theorem freeFibreEvalUnderlying_tmul (X : E) (a : H → k) (x : X.obj) :
    freeFibreEvalUnderlying X (a ⊗ₜ[k] x) = a 1 • x := by
  unfold freeFibreEvalUnderlying
  rw [LinearMap.comp_apply, TensorProduct.map_tmul]
  exact TensorProduct.lid_tmul _ _

private def freeFibreEval (X : E) : fibreSubmodule (regularFreeModule X) ≃ₗ[k] X.obj := by
  classical
  let j : X.obj →ₗ[k] (H → k) ⊗[k] X.obj := TensorProduct.mk k (H → k) X.obj (regularDelta 1)
  have hj (x : X.obj) : j x ∈ fibreSubmodule (regularFreeModule X) := by
    apply (mem_fibreSubmodule _ _).mpr
    change moduleAct (regularFreeModule X) (regularDelta 1) (regularDelta 1 ⊗ₜ[k] x) = _
    rw [regularFree_act_tmul, delta_mul_fun]
    simp [j, regularDelta]
    rfl
  refine LinearEquiv.ofLinearMap ((freeFibreEvalUnderlying X).comp (fibreSubmodule _).subtype)
    (j.codRestrict _ hj) ?_ ?_
  · apply LinearMap.ext
    intro x
    change freeFibreEvalUnderlying X (regularDelta 1 ⊗ₜ[k] x) = x
    rw [freeFibreEvalUnderlying_tmul]
    simp [regularDelta]
  · have h : j.comp (freeFibreEvalUnderlying X) = moduleAct (regularFreeModule X) (regularDelta 1) := by
      apply TensorProduct.ext'
      intro f x
      change j (freeFibreEvalUnderlying X (f ⊗ₜ[k] x)) =
        moduleAct (regularFreeModule X) (regularDelta 1) (f ⊗ₜ[k] x)
      rw [freeFibreEvalUnderlying_tmul, regularFree_act_tmul, delta_mul_fun]
      change (regularDelta (1 : H)) ⊗ₜ[k] (f 1 • x) = (f 1 • regularDelta 1) ⊗ₜ[k] x
      exact (TensorProduct.tmul_smul (f 1) (regularDelta 1) x).trans
        (TensorProduct.smul_tmul' (f 1) (regularDelta 1) x).symm
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := (mem_fibreSubmodule _ _).mp w.property
    exact (congrArg (fun p ↦ p w.val) h).trans hw

/-- Evaluation at the identity on the first factor identifies the identity fibre of the native
free module with its space of generators. -/
def regularFreeFibreIso :
    freeMod (regularFunctions (k := k) (G := H)) ⋙
      (regularFibreEquivalence (k := k) (H := H)).functor ≅ forget H (FGModuleCat.{u} k) :=
  NatIso.ofComponents (fun X ↦ (freeFibreEval X).toFGModuleCatIso) (by
    intro X Y f
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have he : (freeFibreEvalUnderlying Y).comp
        (TensorProduct.map LinearMap.id f.hom.hom.hom) =
        f.hom.hom.hom.comp (freeFibreEvalUnderlying X) := by
      apply TensorProduct.ext'
      intro a y
      change freeFibreEvalUnderlying Y ((TensorProduct.map LinearMap.id f.hom.hom.hom) (a ⊗ₜ[k] y)) =
        f.hom.hom.hom (freeFibreEvalUnderlying X (a ⊗ₜ[k] y))
      rw [TensorProduct.map_tmul, LinearMap.id_apply, freeFibreEvalUnderlying_tmul,
        freeFibreEvalUnderlying_tmul, map_smul]
    exact congrArg (fun p ↦ p x.val) he)

private theorem freeFibreEval_symm_val (X : E) (x : X.obj) :
    (by classical exact ((freeFibreEval X).symm x).val = (regularDelta (1 : H) : H → k) ⊗ₜ[k] x) := by
  classical
  rfl

private theorem freeModι_apply (X : E) (x : X.obj) :
    (freeModι 𝓐 X).hom.hom.hom x = (1 : H → k) ⊗ₜ[k] x := by
  rw [freeModι_def]
  change ((1 : k) • (1 : H → k)) ⊗ₜ[k] x = _
  rw [one_smul]

private theorem freeModDesc_apply_tmul {X : E} (M : AMod) (f : X ⟶ M.X)
    (a : H → k) (x : X.obj) :
    (freeModDesc 𝓐 M f).hom.hom.hom.hom (a ⊗ₜ[k] x) =
      moduleAct M a (f.hom.hom.hom x) := by
  have h := congrArg (fun g ↦ g.hom.hom.hom (a ⊗ₜ[k] x)) (freeModDesc_hom 𝓐 M f)
  exact h

/-- Tensor the free generators and extend to a map of native free modules in the direction
from the free module of a tensor product to the balanced tensor of free modules. -/
def regularFreeTensorComparison (X Y : EquivariantObject H (FGModuleCat.{u} k)) :
    (freeMod 𝓐).obj (X ⊗ Y) ⟶ (freeMod 𝓐).obj X ⊗ (freeMod 𝓐).obj Y :=
  freeModDesc 𝓐 _ ((freeModι 𝓐 X ⊗ₘ freeModι 𝓐 Y) ≫ Mod.tensorπ _ _)

/-- The native comparison from the free module on the tensor unit to the regular module. -/
def regularFreeUnitComparison :
    (freeMod 𝓐).obj (𝟙_ (EquivariantObject H (FGModuleCat.{u} k))) ⟶
      𝟙_ (Mod (EquivariantObject H (FGModuleCat.{u} k)) (regularFunctions (k := k) (G := H))) :=
  freeModDesc 𝓐 _ η[𝓐]

/-- The free-module evaluation and the balanced tensor comparison agree on tensors of
generators. In this orientation the free comparison is defined by the native free adjunction. -/
theorem regularFreeFibre_tensorSquare (X Y : EquivariantObject H (FGModuleCat.{u} k)) :
    (regularFreeFibreIso (H := H) (k := k)).inv.app (X ⊗ Y) ≫
      (regularFibreEquivalence (H := H) (k := k)).functor.map (regularFreeTensorComparison X Y) =
    ((regularFreeFibreIso (H := H) (k := k)).inv.app X ⊗ₘ
      (regularFreeFibreIso (H := H) (k := k)).inv.app Y) ≫
      ((regularFibreMonoidalData (H := H) (k := k)).μIso
        ((freeMod 𝓐).obj X) ((freeMod 𝓐).obj Y)).hom := by
  classical
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro (x : X.obj) (y : Y.obj)
  apply Subtype.ext
  let M := regularFreeModule X
  let N := regularFreeModule Y
  let f : X ⊗ Y ⟶ (M ⊗ N).X :=
    (freeModι 𝓐 X ⊗ₘ freeModι 𝓐 Y) ≫ Mod.tensorπ M N
  change (freeModDesc 𝓐 (M ⊗ N) f).hom.hom.hom.hom
      ((freeFibreEval (X ⊗ Y)).symm (x ⊗ₜ[k] y)).val =
    (tensorFibreInverse M N ((freeFibreEval X).symm x ⊗ₜ[k] (freeFibreEval Y).symm y)).val
  rw [tensorFibreInverse_val_tmul, freeFibreEval_symm_val, freeFibreEval_symm_val,
    freeFibreEval_symm_val]
  refine (freeModDesc_apply_tmul (X := X ⊗ Y) (M ⊗ N) f
      (regularDelta (1 : H)) (x ⊗ₜ[k] y)).trans ?_
  have hf : f.hom.hom.hom (x ⊗ₜ[k] y) =
      tensorπLinear M N (((1 : H → k) ⊗ₜ[k] x) ⊗ₜ[k] ((1 : H → k) ⊗ₜ[k] y)) := by
    change tensorπLinear M N
      ((freeModι 𝓐 X).hom.hom.hom x ⊗ₜ[k] (freeModι 𝓐 Y).hom.hom.hom y) = _
    rw [freeModι_apply, freeModι_apply]
    rfl
  rw [hf, moduleAct_tensorπ_tmul, regularFree_act_tmul, mul_one]
  have balanced := tensorπ_balanced_tmul M N (regularDelta 1)
    ((regularDelta 1 : H → k) ⊗ₜ[k] x) ((1 : H → k) ⊗ₜ[k] y)
  rw [regularFree_act_tmul, regularFree_act_tmul, mul_one, delta_mul_fun] at balanced
  have hd : (regularDelta (1 : H) : H → k) 1 = 1 := by simp [regularDelta]
  rw [hd, one_smul] at balanced
  exact balanced

/-- Free-module evaluation sends the native unit comparison to the identity on the ground field. -/
theorem regularFreeFibre_unitSquare :
    (regularFreeFibreIso (H := H) (k := k)).inv.app
        (𝟙_ (EquivariantObject H (FGModuleCat.{u} k))) ≫
      (regularFibreEquivalence (H := H) (k := k)).functor.map
        (regularFreeUnitComparison (H := H) (k := k)) =
    (regularFibreMonoidalData (H := H) (k := k)).εIso.hom := by
  classical
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro (a : k)
  apply Subtype.ext
  let I : E := 𝟙_ (EquivariantObject H (FGModuleCat.{u} k))
  let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
  change (freeModDesc 𝓐 U η[𝓐]).hom.hom.hom.hom
      ((freeFibreEval I).symm a).val = a • regularDelta 1
  rw [freeFibreEval_symm_val]
  let e : I ⟶ U.X := η[𝓐]
  exact (freeModDesc_apply_tmul U e (regularDelta (1 : H)) a).trans (by
    change moduleAct (Mod.regular 𝓐) (regularDelta 1) (a • (1 : H → k)) = _
    rw [regularModule_act, delta_mul_fun]
    simp
    rfl)

/-- In the balanced tensor product of two regular modules, a pure tensor vanishes precisely
when the pointwise product of its factors vanishes. -/
theorem regularTensorProjection_tmul_eq_zero_iff (f g : H → k) :
    (Mod.tensorπ (Mod.regular (regularFunctions (k := k) (G := H)))
      (Mod.regular (regularFunctions (k := k) (G := H)))).hom.hom.hom (f ⊗ₜ[k] g) = 0 ↔
      f * g = 0 := by
  let M : AMod := Mod.regular 𝓐
  let F := Mod.forget (D := E) 𝓐 ⋙ forget H (FGModuleCat.{u} k)
  let l := F.mapIso (λ_ M)
  let L : (M ⊗ M).X.obj →ₗ[k] M.X.obj := l.hom.hom.hom
  let z := tensorπLinear M M (f ⊗ₜ[k] g)
  have h : L z = f * g :=
    (congrArg (fun p ↦ p.hom.hom.hom (f ⊗ₜ[k] g)) (Mod.tensorπ_leftUnitor_hom_hom M)).trans
      (regularModule_act f g)
  have hinj : Function.Injective L := (FGModuleCat.isoToLinearEquiv l).injective
  change z = 0 ↔ f * g = 0
  constructor
  · intro e
    exact h.symm.trans ((congrArg (fun x ↦ L x) e).trans (map_zero L))
  · intro e
    apply hinj
    exact h.trans (e.trans (map_zero L).symm)

/-- The fibre equivalence in the presentation by equivariant modules over the underlying
algebra, using the native comparison for internal modules. -/
def regularEquivariantModuleFibreEquivalence :
    EquivariantObject H
      (CategoryTheory.Mod (FGModuleCat.{u} k) (regularFunctions (k := k) (G := H)).obj) ≌
      FGModuleCat.{u} k :=
  (modEquivalence (regularFunctions (k := k) (G := H))).symm.trans
    (regularFibreEquivalence (H := H) (k := k))

end InternalAlgebra

end TauCeti.EquivariantObject
