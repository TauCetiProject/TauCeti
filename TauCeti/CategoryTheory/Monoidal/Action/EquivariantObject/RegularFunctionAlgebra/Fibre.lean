/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Algebra
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Mod
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Limits
import all TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Algebra
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RingTheory.Ideal.Basic

/-!
# The identity fibre of modules over regular functions

Taking the identity fibre gives an equivalence between internal modules over the regular
function algebra and finite-dimensional vector spaces; its inverse is the product of copies.
Every equivariant ideal inclusion into the algebra is zero or surjective, so a nonzero quotient
by such an ideal is isomorphic to the algebra.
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
  exact congrArg
    (fun z : ((𝓐).obj ⊗ M.X.obj : FGModuleCat.{u} k) ⟶ N.X.obj ↦ z.hom.hom (f ⊗ₜ[k] x)) h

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
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      transport_roundtrip]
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

open Limits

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

end InternalAlgebra

end TauCeti.EquivariantObject
