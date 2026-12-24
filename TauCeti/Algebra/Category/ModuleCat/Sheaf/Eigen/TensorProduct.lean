/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Desc

import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Tensor products and duals of eigensheaves

Let `φ` be an endomorphism of a sheaf of commutative rings `B` on a site and `ι : A ⟶ B` a morphism
of sheaves of rings with `ι ≫ φ = ι`. The product of an eigensection of `φ` for the eigenvalue `a`
with one for `b` is an eigensection for `a * b`. This file turns the multiplication of `B` into a
morphism of sheaves of `A`-modules

```text
eigenSheaf a ⊗ eigenSheaf b ⟶ eigenSheaf (a * b)
```

and shows that it is an isomorphism when `A` is the sheaf of `φ`-invariant sections and `a` has
local eigenunits: over an object with a unit `u` satisfying `φ u = a * u`, every element of the
sectionwise tensor product is `u ⊗ t` for a unique `t`, and multiplication by `u` is a bijection
from the eigensections for `b` to those for `a * b`. When `a * b = 1` it follows that the eigensheaf
for `b` is the dual of the eigensheaf for `a`.

## Main definitions

* `TauCeti.SheafOfModules.eigenSheafMul`: the multiplication
  `eigenSheaf a ⊗ eigenSheaf b ⟶ eigenSheaf (a * b)`, computed on sections by
  `coe_eigenSheafMul_app_forget_μ_app_tmul`.
* `TauCeti.SheafOfModules.eigenSheafTensorIso`: the isomorphism
  `eigenSheaf a ⊗ eigenSheaf b ≅ eigenSheaf (a * b)`.
* `TauCeti.SheafOfModules.eigenSheafTensorUnitIso` and `TauCeti.SheafOfModules.eigenSheafDualIso`:
  when `a * b = 1`, the isomorphisms of `eigenSheaf a ⊗ eigenSheaf b` with `A` and of the dual of
  `eigenSheaf a` with `eigenSheaf b`.

## Main results

* `TauCeti.SheafOfModules.isIso_eigenSheafMul`: multiplication is an isomorphism when `a` has local
  eigenunits.
* `TauCeti.SheafOfModules.braiding_hom_comp_eigenSheafMul`: multiplication is commutative.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite

namespace TauCeti

universe u

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules (unit)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {A B : Sheaf J CommRingCat.{u}} (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C}
  (hT : IsTerminal T) (a b : A.obj.obj (op T))

/-- Multiplication of eigensections, as a morphism from the sectionwise tensor product of the
eigensheaves for `a` and `b` to the eigensheaf for `a * b`. -/
def eigenPresheafMul :
    (eigenSheaf ι φ hφ hT a).val ⊗ (eigenSheaf ι φ hφ hT b).val ⟶
      (eigenSheaf ι φ hφ hT (a * b)).val :=
  PresheafOfModulesOfCommRing.homMk (R := A.obj) (M₂ := (eigenSheaf ι φ hφ hT (a * b)).val)
    (fun U ↦ ModuleCat.ofHom (TensorProduct.lift (eigenSheaf.mulₗ ι φ hφ hT a b U)))
    (fun f ↦ ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ (eigenSheaf.map_mulₗ f s t).symm)

variable {a b} in
theorem coe_eigenPresheafMul_app_tmul {U : Cᵒᵖ} (s : (eigenSheaf ι φ hφ hT a).val.obj U)
    (t : (eigenSheaf ι φ hφ hT b).val.obj U) :
    eigenSheaf.coe (hφ := hφ) ((eigenPresheafMul ι φ hφ hT a b).app U (s ⊗ₜ[A.obj.obj U] t)) =
      eigenSheaf.coe s * eigenSheaf.coe t :=
  eigenSheaf.coe_mulₗ s t

variable {ι φ hφ hT a b} in
/-- Over an object with a unit eigensection `u` for `a`, multiplication is a bijection from the
tensor product of the sections of the eigensheaves for `a` and `b` to the sections of the eigensheaf
for `a * b`: every element of the tensor product is `u ⊗ t` for some `t`. -/
theorem bijective_eigenPresheafMul_app (hfix : IsFixedSubsheaf ι φ) {U : Cᵒᵖ} {u : B.obj.obj U}
    (hunit : IsUnit u) (hu : IsEigensection ι φ hT a u) :
    Function.Bijective ((eigenPresheafMul ι φ hφ hT a b).app U) := by
  let e : (eigenSheaf.{u} ι φ hφ hT a).val.obj U := eigenSheaf.mk (hφ := hφ) u hu
  have key (x : ((eigenSheaf.{u} ι φ hφ hT a).val ⊗ (eigenSheaf.{u} ι φ hφ hT b).val).obj U) :
      ∃ t : (eigenSheaf.{u} ι φ hφ hT b).val.obj U, e ⊗ₜ[A.obj.obj U] t = x := by
    refine TensorProduct.inductionOn
      (motive := fun x ↦ ∃ t : (eigenSheaf.{u} ι φ hφ hT b).val.obj U, e ⊗ₜ[A.obj.obj U] t = x) x
      (fun s t ↦ ?_) ?_
    · obtain ⟨r, rfl⟩ := (bijective_smul_eigenSheaf_mk hfix hunit hu).surjective s
      exact ⟨r • t, (TensorProduct.smul_tmul _ _ _).symm⟩
    · rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
      exact ⟨t + t', TensorProduct.tmul_add _ _ _⟩
  have hmul (t : (eigenSheaf.{u} ι φ hφ hT b).val.obj U) : eigenSheaf.coe (hφ := hφ)
      ((eigenPresheafMul ι φ hφ hT a b).app U (e ⊗ₜ[A.obj.obj U] t)) = u * eigenSheaf.coe t :=
    (coe_eigenPresheafMul_app_tmul ι φ hφ hT e t).trans
      (congrArg (· * _) (eigenSheaf.coe_mk (hφ := hφ) u hu))
  refine ⟨fun x y h ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := key x
    obtain ⟨t', rfl⟩ := key y
    exact congrArg (e ⊗ₜ[A.obj.obj U] ·) <| eigenSheaf.ext <| hunit.mul_left_cancel <|
      (hmul t).symm.trans ((congrArg eigenSheaf.coe h).trans (hmul t'))
  · obtain ⟨t, ht, hts⟩ := hu.exists_mul_eq hunit (eigenSheaf.isEigensection_coe s)
    refine ⟨e ⊗ₜ[A.obj.obj U] eigenSheaf.mk (hφ := hφ) t ht, eigenSheaf.ext ((hmul _).trans ?_)⟩
    rw [eigenSheaf.coe_mk, hts]

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **Multiplication of eigensections**, as a morphism of sheaves of `A`-modules from the tensor
product of the eigensheaves for `a` and `b` to the eigensheaf for `a * b`. -/
def eigenSheafMul :
    eigenSheaf.{u} ι φ hφ hT a ⊗ eigenSheaf.{u} ι φ hφ hT b ⟶ eigenSheaf.{u} ι φ hφ hT (a * b) :=
  tensorDesc (eigenPresheafMul ι φ hφ hT a b)

/-- On the sectionwise tensor product, `eigenSheafMul` is the multiplication of eigensections. -/
@[reassoc]
theorem forget_μ_comp_eigenSheafMul_val :
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf A))
        (eigenSheaf.{u} ι φ hφ hT a) (eigenSheaf.{u} ι φ hφ hT b) ≫
        (eigenSheafMul ι φ hφ hT a b).val =
      eigenPresheafMul ι φ hφ hT a b :=
  forget_μ_comp_tensorDesc_val _

variable {a b} in
/-- **`eigenSheafMul` multiplies sections**: the image in `eigenSheaf a ⊗ eigenSheaf b` of an
elementary tensor `s ⊗ t` of sections is sent to the product `s * t` in `B`. -/
theorem coe_eigenSheafMul_app_forget_μ_app_tmul {U : Cᵒᵖ}
    (s : (eigenSheaf.{u} ι φ hφ hT a).val.obj U) (t : (eigenSheaf.{u} ι φ hφ hT b).val.obj U) :
    eigenSheaf.coe (hφ := hφ) ((eigenSheafMul ι φ hφ hT a b).val.app U
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf A))
        (eigenSheaf.{u} ι φ hφ hT a) (eigenSheaf.{u} ι φ hφ hT b)).app U
          (s ⊗ₜ[A.obj.obj U] t))) =
      eigenSheaf.coe s * eigenSheaf.coe t :=
  (congrArg eigenSheaf.coe (tensorDesc_val_app_forget_μ_app (eigenPresheafMul ι φ hφ hT a b) U
    (s ⊗ₜ[A.obj.obj U] t))).trans (coe_eigenPresheafMul_app_tmul ι φ hφ hT s t)

/-- **Multiplication of eigensections is commutative**: it is compatible with the braiding of the
tensor product. -/
@[reassoc]
theorem braiding_hom_comp_eigenSheafMul :
    (β_ (eigenSheaf.{u} ι φ hφ hT a) (eigenSheaf.{u} ι φ hφ hT b)).hom ≫
        eigenSheafMul ι φ hφ hT b a =
      eigenSheafMul ι φ hφ hT a b ≫ (eigenSheafCongr ι φ hφ hT (mul_comm a b)).hom := by
  have h : (β_ (eigenSheaf.{u} ι φ hφ hT a).val (eigenSheaf.{u} ι φ hφ hT b).val).hom ≫
      eigenPresheafMul ι φ hφ hT b a = eigenPresheafMul ι φ hφ hT a b ≫
        (eigenSheafCongr ι φ hφ hT (mul_comm a b)).hom.val := by
    ext1 U
    refine ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ eigenSheaf.ext ?_
    refine (coe_eigenPresheafMul_app_tmul ι φ hφ hT t s).trans ((mul_comm _ _).trans ?_)
    exact ((coe_eigenSheafCongr_hom_app (hφ := hφ) (mul_comm a b) _).trans
      (coe_eigenPresheafMul_app_tmul ι φ hφ hT s t)).symm
  refine tensor_hom_ext ?_
  have hβ := Functor.LaxBraided.braided (F := _root_.SheafOfModules.forget (ringCatSheaf A))
    (eigenSheaf.{u} ι φ hφ hT a) (eigenSheaf.{u} ι φ hφ hT b)
  rw [Functor.map_comp, Functor.map_comp, reassoc_of% hβ]
  -- the inclusion into presheaves of modules sends a morphism `ψ` to `ψ.val`
  exact (congrArg (_ ≫ ·) (forget_μ_comp_eigenSheafMul_val ι φ hφ hT b a)).trans <| h.trans
    (forget_μ_comp_eigenSheafMul_val_assoc ι φ hφ hT a b _).symm

variable {ι φ hφ hT a b}

/-- **Multiplication of eigensections is an isomorphism** from the tensor product of the
eigensheaves for `a` and `b` to the eigensheaf for `a * b`, when `A` is the sheaf of invariant
sections and `a` has local eigenunits. -/
theorem isIso_eigenSheafMul (hfix : IsFixedSubsheaf ι φ) (ha : HasLocalEigenunits ι φ hT a) :
    IsIso (eigenSheafMul ι φ hφ hT a b) := by
  let g := (PresheafOfModules.toPresheaf _).map (eigenPresheafMul ι φ hφ hT a b)
  have hbij {V : C} (h : ∃ u : B.obj.obj (op V), IsUnit u ∧ IsEigensection ι φ hT a u) :
      Function.Bijective (g.app (op V)) := by
    obtain ⟨u, hunit, hu⟩ := h
    -- `g` is the additive map underlying the multiplication, so both are the same function
    exact bijective_eigenPresheafMul_app (b := b) (hφ := hφ) hfix hunit hu
  have hinj : Presheaf.IsLocallyInjective J g := ⟨fun {U} x y h ↦ by
    obtain ⟨S, hS, hS'⟩ := ha.exists_sieve U.unop
    refine J.superset_covering (fun V f hf ↦ ?_) hS
    refine (hbij (hS' f hf)).injective ?_
    exact (NatTrans.naturality_apply g f.op x).trans <| (congrArg _ h).trans
      (NatTrans.naturality_apply g f.op y).symm⟩
  have hsurj : Presheaf.IsLocallySurjective J g := ⟨fun {U} s ↦ by
    obtain ⟨S, hS, hS'⟩ := ha.exists_sieve U
    exact J.superset_covering (fun V f hf ↦ (hbij (hS' f hf)).surjective _) hS⟩
  exact isIso_tensorDesc _

variable (hφ b) in
/-- **The tensor product of eigensheaves**: when `A` is the sheaf of invariant sections and `a` has
local eigenunits, multiplication identifies the tensor product of the eigensheaves for `a` and `b`
with the eigensheaf for `a * b`. -/
def eigenSheafTensorIso (hfix : IsFixedSubsheaf ι φ) (ha : HasLocalEigenunits ι φ hT a) :
    eigenSheaf.{u} ι φ hφ hT a ⊗ eigenSheaf.{u} ι φ hφ hT b ≅ eigenSheaf.{u} ι φ hφ hT (a * b) :=
  have := isIso_eigenSheafMul (hφ := hφ) (b := b) hfix ha
  asIso (eigenSheafMul ι φ hφ hT a b)

@[simp]
theorem eigenSheafTensorIso_hom (hfix : IsFixedSubsheaf ι φ) (ha : HasLocalEigenunits ι φ hT a) :
    (eigenSheafTensorIso hφ b hfix ha).hom = eigenSheafMul ι φ hφ hT a b :=
  (rfl)

variable (hφ) in
/-- The eigensheaves for inverse eigenvalues are inverse to each other: when `a * b = 1`,
multiplication identifies their tensor product with the sheaf of rings `A`. -/
def eigenSheafTensorUnitIso (hab : a * b = 1) (hfix : IsFixedSubsheaf ι φ)
    (ha : HasLocalEigenunits ι φ hT a) :
    eigenSheaf.{u} ι φ hφ hT a ⊗ eigenSheaf.{u} ι φ hφ hT b ≅ unit (ringCatSheaf A) :=
  eigenSheafTensorIso hφ b hfix ha ≪≫ eigenSheafCongr ι φ hφ hT hab ≪≫
    (unitIsoEigenSheafOne hφ hT hfix).symm

/-- **`eigenSheafTensorUnitIso` multiplies sections**: the image of an elementary tensor `s ⊗ t` of
sections is sent to the section of `A` whose image in `B` is `s * t`. -/
theorem app_eigenSheafTensorUnitIso_hom_app_forget_μ_app_tmul (hab : a * b = 1)
    (hfix : IsFixedSubsheaf ι φ) (ha : HasLocalEigenunits ι φ hT a) {U : Cᵒᵖ}
    (s : (eigenSheaf.{u} ι φ hφ hT a).val.obj U) (t : (eigenSheaf.{u} ι φ hφ hT b).val.obj U) :
    ι.hom.app U ((eigenSheafTensorUnitIso hφ hab hfix ha).hom.val.app U
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf A))
        (eigenSheaf.{u} ι φ hφ hT a) (eigenSheaf.{u} ι φ hφ hT b)).app U
          (s ⊗ₜ[A.obj.obj U] t))) =
      eigenSheaf.coe s * eigenSheaf.coe t :=
  (app_unitIsoEigenSheafOne_inv_app hfix _).trans <|
    (coe_eigenSheafCongr_hom_app hab _).trans <|
      coe_eigenSheafMul_app_forget_μ_app_tmul ι φ hφ hT s t

variable (hφ) in
/-- **The dual of an eigensheaf**: when `A` is the sheaf of invariant sections, `a` has local
eigenunits and `a * b = 1`, the dual of the eigensheaf for `a` is the eigensheaf for `b`. The
inverse of this isomorphism is the transpose of the multiplication. -/
def eigenSheafDualIso (hab : a * b = 1) (hfix : IsFixedSubsheaf ι φ)
    (ha : HasLocalEigenunits ι φ hT a) :
    (eigenSheaf.{u} ι φ hφ hT a).dual ≅ eigenSheaf.{u} ι φ hφ hT b :=
  let e := eigenSheafTensorUnitIso hφ hab hfix ha
  have := isIso_curry_of_iso e (β_ _ _ ≪≫ e)
  (asIso (MonoidalClosed.curry e.hom)).symm

/-- `eigenSheafDualIso` is adjoint to the multiplication: an eigensection for `b` acts on the
eigensections for `a` by multiplication. -/
theorem eigenSheafDualIso_inv (hab : a * b = 1) (hfix : IsFixedSubsheaf ι φ)
    (ha : HasLocalEigenunits ι φ hT a) :
    (eigenSheafDualIso hφ hab hfix ha).inv =
      MonoidalClosed.curry (eigenSheafTensorUnitIso hφ hab hfix ha).hom :=
  (rfl)

end SheafOfModules

end

end TauCeti
