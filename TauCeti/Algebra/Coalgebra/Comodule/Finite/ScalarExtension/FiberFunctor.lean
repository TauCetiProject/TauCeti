/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.Monoidal

/-!
# Comparison of two scalar extensions of finite comodules

Let `H` be a coalgebra over a commutative ring `R` and `A` a commutative `R`-algebra. There are two
functors that extend the scalars of the underlying module of a finite `H`-comodule to `A`:

* `TauCeti.FGComoduleCat.scalarExtensionFunctor R H A`, with values in `SemimoduleCat A`, which
  sends `M` to `A ⊗[R] M` for the module structure of `A` given by the algebra `R → A`;
* `(moduleFiberFunctor R H).scalarExtension A`, with values in `ModuleCat A`, the fibre functor
  followed by Mathlib's extension of scalars `ModuleCat.extendScalars (algebraMap R A)`.

This file identifies them through the equivalence `ModuleCat.equivalenceSemimoduleCat`, by the
isomorphism that is the identity on pure tensors. When `H` is a bialgebra the identification is
monoidal. It is what makes constructions with a general fibre functor, such as its group of
tensor automorphisms, comparable with those made directly from finite comodules.

## Main declarations

* `TauCeti.FGComoduleCat.scalarExtensionForgetEquiv`: the comparison of the underlying modules.
* `TauCeti.FGComoduleCat.scalarExtensionForgetIso`: the comparison of the two functors.
* `TauCeti.FGComoduleCat.isMonoidal_scalarExtensionForgetIso_hom`: it is monoidal.
* `TauCeti.FGComoduleCat.scalarExtensionForgetEquiv_conj_rTensor`: its compatibility with base
  change of endomorphisms along a morphism of algebras.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

variable (R : Type u) [CommRing R]
variable (H : Type v)
variable (A : Type u) [CommRing A] [Algebra R A]

section Coalgebra

variable [AddCommMonoid H] [Module R H] [Coalgebra R H]

/-- The scalar extension of the fibre functor at a finite comodule `M` is `A ⊗[R] M`, by the
identity on pure tensors. -/
noncomputable def scalarExtensionForgetEquiv (M : FGComoduleCat.{u, v, u} R H) :
    ((moduleFiberFunctor R H).scalarExtension A).obj M ≃ₗ[A] A ⊗[R] M :=
  (ModuleCat.extendScalarsAlgebraMapIso ((moduleFiberFunctor R H).obj M)).toLinearEquiv

/-- `scalarExtensionForgetEquiv` is the linear equivalence underlying
`ModuleCat.extendScalarsAlgebraMapIso`. The body of `scalarExtensionForgetEquiv` is not exposed, so
modules importing this file rewrite with this lemma. -/
theorem scalarExtensionForgetEquiv_def (M : FGComoduleCat.{u, v, u} R H) :
    scalarExtensionForgetEquiv R H A M =
      (ModuleCat.extendScalarsAlgebraMapIso (S := A)
        ((moduleFiberFunctor R H).obj M)).toLinearEquiv :=
  (rfl)

/-- `scalarExtensionForgetEquiv` sends `a ⊗ m` to `a ⊗ m`. -/
-- Not `simp`: `Functor.comp_obj` rewrites the carrier in the type of the left-hand side.
theorem scalarExtensionForgetEquiv_tmul (M : FGComoduleCat.{u, v, u} R H) (a : A) (m : M) :
    scalarExtensionForgetEquiv R H A M
      (TensorProduct.tmul R (M := (ModuleCat.restrictScalars (algebraMap R A)).obj (.of A A))
        (N := (moduleFiberFunctor R H).obj M) a m) = a ⊗ₜ[R] m :=
  ModuleCat.extendScalarsAlgebraMapIso_hom_tmul ((moduleFiberFunctor R H).obj M) a m

/-- The inverse of `scalarExtensionForgetEquiv` sends `a ⊗ m` to `a ⊗ m`. -/
-- Not `simp`: `Functor.comp_obj` rewrites the carrier in the type of the left-hand side.
theorem scalarExtensionForgetEquiv_symm_tmul (M : FGComoduleCat.{u, v, u} R H) (a : A) (m : M) :
    (scalarExtensionForgetEquiv R H A M).symm (a ⊗ₜ[R] m) =
      (TensorProduct.tmul R (M := (ModuleCat.restrictScalars (algebraMap R A)).obj (.of A A))
        (N := (moduleFiberFunctor R H).obj M) a m) :=
  ModuleCat.extendScalarsAlgebraMapIso_inv_tmul ((moduleFiberFunctor R H).obj M) a m

/-- `scalarExtensionForgetEquiv` is natural in the finite comodule. -/
theorem scalarExtensionForgetEquiv_naturality {M N : FGComoduleCat.{u, v, u} R H} (f : M ⟶ N) :
    (scalarExtensionForgetEquiv R H A N).toLinearMap ∘ₗ
        (((moduleFiberFunctor R H).scalarExtension A).map f).hom =
      f.hom.toLinearMap.baseChange A ∘ₗ (scalarExtensionForgetEquiv R H A M).toLinearMap :=
  congrArg ModuleCat.Hom.hom
    (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := A) ((moduleFiberFunctor R H).map f))

/-- For a morphism of algebras `f : A →ₐ[R] B`, conjugating the extension of scalars of an
endomorphism `φ` of the scalar extension of `M` to `A` by the composition isomorphism is
compatible with `φ` along the comparison map `A ⊗[R] M → B ⊗[R] M`. -/
theorem scalarExtensionForgetEquiv_conj_rTensor {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (M : FGComoduleCat.{u, v, u} R H)
    (φ : ((moduleFiberFunctor R H).scalarExtension A).obj M ⟶
      ((moduleFiberFunctor R H).scalarExtension A).obj M) (t : A ⊗[R] M) :
    scalarExtensionForgetEquiv R H B M
      (((ModuleCat.extendScalarsComp' (algebraMap R A) (f : A →+* B) (algebraMap R B)
            f.comp_algebraMap.symm).hom.app ((moduleFiberFunctor R H).obj M) ≫
          (ModuleCat.extendScalars (f : A →+* B)).map φ ≫
            (ModuleCat.extendScalarsComp' (algebraMap R A) (f : A →+* B) (algebraMap R B)
              f.comp_algebraMap.symm).inv.app ((moduleFiberFunctor R H).obj M)).hom
        ((scalarExtensionForgetEquiv R H B M).symm (f.toLinearMap.rTensor M t))) =
      f.toLinearMap.rTensor M
        (scalarExtensionForgetEquiv R H A M
          (φ.hom ((scalarExtensionForgetEquiv R H A M).symm t))) :=
  (LinearEquiv.eq_symm_apply _).mp
    (ModuleCat.extendScalarsComp'_conj_extendScalarsAlgebraMapIso_inv_rTensor f
      ((moduleFiberFunctor R H).obj M) φ t)

/-- `scalarExtensionForgetEquiv` as an isomorphism in `SemimoduleCat A`. -/
noncomputable def scalarExtensionForgetObjIso (M : FGComoduleCat.{u, v, u} R H) :
    ((moduleFiberFunctor R H).scalarExtension A ⋙
      ModuleCat.equivalenceSemimoduleCat.functor).obj M ≅ SemimoduleCat.of A (A ⊗[R] M) :=
  (scalarExtensionForgetEquiv R H A M).toModuleIsoₛ

/-- The linear map underlying `scalarExtensionForgetObjIso` is `scalarExtensionForgetEquiv`. -/
@[simp]
theorem scalarExtensionForgetObjIso_hom_hom (M : FGComoduleCat.{u, v, u} R H) :
    (scalarExtensionForgetObjIso R H A M).hom.hom =
      (scalarExtensionForgetEquiv R H A M).toLinearMap :=
  (rfl)

/-- The linear map underlying the inverse of `scalarExtensionForgetObjIso` is the inverse of
`scalarExtensionForgetEquiv`. -/
@[simp]
theorem scalarExtensionForgetObjIso_inv_hom (M : FGComoduleCat.{u, v, u} R H) :
    (scalarExtensionForgetObjIso R H A M).inv.hom =
      (scalarExtensionForgetEquiv R H A M).symm.toLinearMap :=
  (rfl)

/-- Conjugating an endomorphism by `scalarExtensionForgetObjIso` conjugates its linear map by
`scalarExtensionForgetEquiv`. -/
theorem scalarExtensionForgetObjIso_conj_hom (M : FGComoduleCat.{u, v, u} R H)
    (φ : ((moduleFiberFunctor R H).scalarExtension A).obj M ⟶
      ((moduleFiberFunctor R H).scalarExtension A).obj M) :
    ((scalarExtensionForgetObjIso R H A M).inv ≫
        ModuleCat.equivalenceSemimoduleCat.functor.map φ ≫
          (scalarExtensionForgetObjIso R H A M).hom).hom =
      (scalarExtensionForgetEquiv R H A M).toLinearMap ∘ₗ φ.hom ∘ₗ
        (scalarExtensionForgetEquiv R H A M).symm.toLinearMap :=
  (rfl)

/-- The scalar extension of the fibre functor, viewed in `SemimoduleCat A`, is
`scalarExtensionFunctor R H A`. -/
noncomputable def scalarExtensionForgetIso :
    (moduleFiberFunctor R H).scalarExtension A ⋙ ModuleCat.equivalenceSemimoduleCat.functor ≅
      scalarExtensionFunctor R H A :=
  NatIso.ofComponents
    (fun M ↦ scalarExtensionForgetObjIso R H A M ≪≫
      eqToIso (scalarExtensionFunctor_obj R H A M).symm) fun {M N} f ↦ by
    rw [scalarExtensionFunctor_map]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    simp only [← Category.assoc]
    congr 1
    exact SemimoduleCat.hom_ext (scalarExtensionForgetEquiv_naturality R H A f)

/-- The components of `scalarExtensionForgetIso`. -/
@[simp]
theorem scalarExtensionForgetIso_hom_app (M : FGComoduleCat.{u, v, u} R H) :
    (scalarExtensionForgetIso R H A).hom.app M =
      (scalarExtensionForgetObjIso R H A M).hom ≫
        eqToHom (scalarExtensionFunctor_obj R H A M).symm := by
  simp [scalarExtensionForgetIso]

/-- The components of the inverse of `scalarExtensionForgetIso`. -/
@[simp]
theorem scalarExtensionForgetIso_inv_app (M : FGComoduleCat.{u, v, u} R H) :
    (scalarExtensionForgetIso R H A).inv.app M =
      eqToHom (scalarExtensionFunctor_obj R H A M) ≫
        (scalarExtensionForgetObjIso R H A M).inv := by
  simp [scalarExtensionForgetIso]

end Coalgebra

section Bialgebra

variable [Semiring H] [Bialgebra R H]

/-- `scalarExtensionForgetEquiv` carries the tensor comparison of the scalar extension of the fibre
functor to the inverse of `TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
theorem scalarExtensionForgetEquiv_μ (M N : FGComoduleCat.{u, v, u} R H)
    (x : ((moduleFiberFunctor R H).scalarExtension A).obj M)
    (y : ((moduleFiberFunctor R H).scalarExtension A).obj N) :
    scalarExtensionForgetEquiv R H A (M ⊗ N)
      (Functor.LaxMonoidal.μ ((moduleFiberFunctor R H).scalarExtension A) M N (x ⊗ₜ[A] y)) =
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm
      (scalarExtensionForgetEquiv R H A M x ⊗ₜ[A] scalarExtensionForgetEquiv R H A N y) := by
  obtain ⟨x, rfl⟩ := (scalarExtensionForgetEquiv R H A M).symm.surjective x
  obtain ⟨y, rfl⟩ := (scalarExtensionForgetEquiv R H A N).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
    | tmul b n =>
      rw [scalarExtensionForgetEquiv_symm_tmul, scalarExtensionForgetEquiv_symm_tmul]
      have hω : Functor.LaxMonoidal.μ (moduleFiberFunctor R H) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n :=
        forget₂_fgModuleCat_μ_apply M N m n
      rw [Functor.LaxMonoidal.comp_μ, ModuleCat.comp_apply]
      -- The pure tensors live in carriers of `ModuleCat.extendScalars` and of the monoidal product,
      -- which are tensor products only after unfolding, so `rw` does not match these lemmas.
      erw [ModuleCat.extendScalars_μ_tmul, ModuleCat.ExtendScalars.map_tmul, hω]
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
      exact scalarExtensionForgetEquiv_tmul R H A (M ⊗ N) (a * b) (m ⊗ₜ[R] n)

/-- The comparison of the two scalar extensions is monoidal. -/
instance isMonoidal_scalarExtensionForgetIso_hom :
    NatTrans.IsMonoidal (scalarExtensionForgetIso R H A).hom :=
  .of_tensor _ fun M N ↦ by
    have h : Functor.LaxMonoidal.μ ((moduleFiberFunctor R H).scalarExtension A ⋙
          ModuleCat.equivalenceSemimoduleCat.functor) M N ≫
            (scalarExtensionForgetObjIso R H A (M ⊗ N)).hom =
        ((scalarExtensionForgetObjIso R H A M).hom ⊗ₘ
            (scalarExtensionForgetObjIso R H A N).hom) ≫
          SemimoduleCat.ofHom
            (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap := by
      apply SemimoduleCat.hom_ext
      apply TensorProduct.ext'
      exact scalarExtensionForgetEquiv_μ R H A M N
    rw [scalarExtensionFunctor_μ, scalarExtensionForgetIso_hom_app,
      scalarExtensionForgetIso_hom_app, scalarExtensionForgetIso_hom_app,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [reassoc_of% h]
    -- Only associativity is left. The middle object is `of A (A ⊗[R] M) ⊗ of A (A ⊗[R] N)` in `h`
    -- and in `scalarExtensionFunctor_μ`, but the source of `SemimoduleCat.ofHom` is
    -- `of A ((A ⊗[R] M) ⊗[A] (A ⊗[R] N))`. The two agree by unfolding the monoidal product of
    -- `SemimoduleCat`, which `exact` does and `rw` and `simp` do not.
    exact Category.assoc _ _ _

end Bialgebra

end TauCeti.FGComoduleCat
