/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The ring transpose as a categorical transpose

Let `A` be a ring. The equivalence `moduleCatEquivModCat : ModuleCat A ≌ ModCat (SingleObj Aᵐᵒᵖ)`
carries finitely generated projective left `A`-modules into `proj (SingleObj Aᵐᵒᵖ)`
(`TauCeti.moduleCatEquivModCatProj`, `TauCeti.moduleCatEquivModCatProjHom`). This file compares
the ring constructions of Auslander–Bridger duality with their categorical counterparts over the
one-object preadditive category `SingleObj Aᵐᵒᵖ`:

* the dual `Hom_A(P, A)` of a module `P` whose image is finitely generated projective, with `A`
  acting by right multiplication, corresponds under
  `moduleCatMulOppositeEquivModCatOp : ModuleCat Aᵐᵒᵖ ≌ ModCat (SingleObj Aᵐᵒᵖ)ᵒᵖ` to the
  categorical dual `ModCat.projDualFunctor` (`TauCeti.moduleCatMulOppositeEquivModCatOpDualIso`),
  naturally in `P` (`TauCeti.moduleCatMulOppositeEquivModCatOpDualIso_hom_naturality`). The reason
  is that the regular module `A` corresponds to the representable `Hom(-, ∗)` and right
  multiplication by `a` to postcomposition with `op a`
  (`TauCeti.moduleCatEquivModCatDualAddEquiv_smul`);
* hence the Auslander–Bridger transpose `TauCeti.AuslanderReitenTranspose f` of a linear map `f`
  between finitely generated projective modules corresponds to the categorical transpose
  `ModCat.transpose` of its image (`TauCeti.moduleCatMulOppositeEquivModCatOpTransposeIso`);
* a module presented by `f` corresponds to the cokernel of the image of `f`
  (`TauCeti.moduleCatEquivModCatCokernelIso`).

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Chapter 2, §1, for the transpose.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti

open ModCat

variable {A : Type u} [Ring A]

/-- A linear form `d : P → A` corresponds to the morphism from the module over `SingleObj Aᵐᵒᵖ`
attached to `P` to the representable `Hom(-, ∗)` attached to `A`. -/
def moduleCatEquivModCatDualAddEquiv (P : ModuleCat.{u} A) :
    Module.Dual A P ≃+ ((moduleCatEquivModCat.{u} A).functor.obj P ⟶
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) :=
  (ModuleCat.homAddEquiv.symm.trans
      (AddEquiv.ofBijective (moduleCatEquivModCat.{u} A).functor.mapAddHom
        (by
          rw [Functor.coe_mapAddHom]
          exact (moduleCatEquivModCat.{u} A).fullyFaithfulFunctor.map_bijective _ _))).trans
    (Linear.homCongr ℤ (Iso.refl _) (moduleCatEquivModCatSelfIso A)).toAddEquiv

/-- A linear form `d` goes to the image of `d` followed by the identification of the image of the
regular module with the representable `Hom(-, ∗)`. -/
theorem moduleCatEquivModCatDualAddEquiv_apply (P : ModuleCat.{u} A) (d : Module.Dual A P) :
    moduleCatEquivModCatDualAddEquiv P d =
      (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom d) ≫
        (moduleCatEquivModCatSelfIso A).hom := by
  have hd : ModuleCat.homAddEquiv.symm d = ModuleCat.ofHom d :=
    ModuleCat.hom_ext (by rw [ModuleCat.homAddEquiv_symm_apply_hom, ModuleCat.hom_ofHom])
  rw [moduleCatEquivModCatDualAddEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply, hd,
    AddEquiv.ofBijective_apply, Functor.coe_mapAddHom, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- The morphism attached to a linear form `d` sends `p` to `op (d p)`. -/
theorem moduleCatEquivModCatDualAddEquiv_hom_app_apply (P : ModuleCat.{u} A)
    (d : Module.Dual A P) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (p : P) :
    AddCommGrpCat.Hom.hom ((moduleCatEquivModCatDualAddEquiv P d).hom.app X) p =
      (MulOpposite.op (d p) : Aᵐᵒᵖ) := by
  rw [moduleCatEquivModCatDualAddEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, moduleCatEquivModCat_functor_map_hom_app]
  exact moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X (d p)

/-- Right multiplication by `b` on linear forms is postcomposition with `b : ∗ ⟶ ∗`. -/
@[simp]
theorem moduleCatEquivModCatDualAddEquiv_smul (P : ModuleCat.{u} A) (b : Aᵐᵒᵖ)
    (d : Module.Dual A P) :
    moduleCatEquivModCatDualAddEquiv P (b • d) =
      moduleCatEquivModCatDualAddEquiv P d ≫ (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).map
        (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) b := by
  have key (q : P) : MulOpposite.op ((b • d) q) = b * MulOpposite.op (d q) := by
    rw [LinearMap.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul,
      MulOpposite.op_unop]
  ext X p
  refine (moduleCatEquivModCatDualAddEquiv_hom_app_apply P (b • d) X p).trans ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply]
  refine Eq.trans ?_ (congrArg (AddCommGrpCat.Hom.hom (((ModCat.yoneda _).map b).hom.app X))
    (moduleCatEquivModCatDualAddEquiv_hom_app_apply P d X p)).symm
  -- `ModCat.yoneda` is the lift of `preadditiveYoneda`, which acts by postcomposition, and
  -- composition in `SingleObj Aᵐᵒᵖ` is multiplication.
  exact (key p).trans
    ((preadditiveYoneda_map_app_apply b X _).trans (SingleObj.comp_as_mul _ _ _)).symm

/-- The ring dual `Hom_A(P, A)` of a module whose image is finitely generated projective, with `A`
acting by right multiplication, corresponds to its categorical dual over `SingleObj Aᵐᵒᵖ`. -/
def moduleCatMulOppositeEquivModCatOpDualIso (P : ModuleCat.{u} A)
    (hP : proj (SingleObj Aᵐᵒᵖ) ((moduleCatEquivModCat.{u} A).functor.obj P)) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P)) ≅
      ((projDualFunctor (SingleObj Aᵐᵒᵖ)).obj (op ⟨_, hP⟩)).obj :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦
    ((moduleCatEquivModCatDualAddEquiv P).trans
      (projDualValueEquiv ⟨_, hP⟩ X.unop.unop).symm).toAddCommGrpIso)
    (fun {X Y} f ↦ by
      ext d
      have hf := ConcreteCategory.congr_hom (moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map
          (A := A) (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P)) f) d
      apply (projDualValueEquiv ⟨_, hP⟩ Y.unop.unop).injective
      have h := projDualValueEquiv_obj_map ⟨_, hP⟩ f.unop.unop
        ((projDualValueEquiv ⟨_, hP⟩ X.unop.unop).symm (moduleCatEquivModCatDualAddEquiv P d))
      rw [AddEquiv.apply_symm_apply] at h
      exact ((AddEquiv.apply_symm_apply _ _).trans
        (congrArg (moduleCatEquivModCatDualAddEquiv P) hf)).trans
        ((moduleCatEquivModCatDualAddEquiv_smul P f.unop.unop d).trans h.symm)))

/-- The component of `moduleCatMulOppositeEquivModCatOpDualIso` at a linear form `d` is the
morphism `moduleCatEquivModCatDualAddEquiv P d`. -/
@[simp]
theorem projDualValueEquiv_moduleCatMulOppositeEquivModCatOpDualIso_hom_app (P : ModuleCat.{u} A)
    (hP : proj (SingleObj Aᵐᵒᵖ) ((moduleCatEquivModCat.{u} A).functor.obj P))
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) (d : Module.Dual A P) :
    projDualValueEquiv ⟨_, hP⟩ X.unop.unop
        ((moduleCatMulOppositeEquivModCatOpDualIso P hP).hom.hom.app X d) =
      moduleCatEquivModCatDualAddEquiv P d :=
  -- By construction (`ObjectProperty.isoMk` of `NatIso.ofComponents`), the component at `X` is
  -- `moduleCatEquivModCatDualAddEquiv P` followed by the inverse of `projDualValueEquiv`.
  (projDualValueEquiv ⟨_, hP⟩ X.unop.unop).apply_symm_apply _

variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]

/-- Precomposing linear forms with `f` corresponds to precomposing with the image of `f`. -/
@[simp]
theorem moduleCatEquivModCatDualAddEquiv_lcomp (f : P₁ →ₗ[A] P₀) (d : Module.Dual A P₀) :
    moduleCatEquivModCatDualAddEquiv (ModuleCat.of A P₁) (f.lcomp Aᵐᵒᵖ A d) =
      (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom f) ≫
        moduleCatEquivModCatDualAddEquiv (ModuleCat.of A P₀) d := by
  rw [moduleCatEquivModCatDualAddEquiv_apply, moduleCatEquivModCatDualAddEquiv_apply,
    ← Category.assoc, ← Functor.map_comp, ← ModuleCat.ofHom_comp, LinearMap.lcomp_apply']

/-- The image of a finitely generated projective `A`-module is finitely generated projective. -/
theorem proj_moduleCatEquivModCat_functor_obj (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] :
    proj (SingleObj Aᵐᵒᵖ) ((moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A P)) :=
  proj_iff.2 ⟨(ModuleCat.projective_moduleCatEquivModCat_functor_obj_iff _).2
      ((IsProjective.iff_projective P).1 inferInstance),
    (ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff _).2 inferInstance⟩

/-- A finitely generated projective `A`-module, viewed in `proj (SingleObj Aᵐᵒᵖ)`. -/
abbrev moduleCatEquivModCatProj (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] : (proj (SingleObj Aᵐᵒᵖ)).FullSubcategory :=
  ⟨_, proj_moduleCatEquivModCat_functor_obj P⟩

variable [Module.Finite A P₀] [Module.Projective A P₀] [Module.Finite A P₁]
  [Module.Projective A P₁]

/-- A linear map between finitely generated projective modules, viewed in
`proj (SingleObj Aᵐᵒᵖ)`. -/
abbrev moduleCatEquivModCatProjHom (f : P₁ →ₗ[A] P₀) :
    moduleCatEquivModCatProj (A := A) P₁ ⟶ moduleCatEquivModCatProj P₀ :=
  ObjectProperty.homMk ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom f))

/-- The comparison of duals is natural: precomposition with `f` on linear forms corresponds to
the categorical dual of the image of `f`. -/
theorem moduleCatMulOppositeEquivModCatOpDualIso_hom_naturality (f : P₁ →ₗ[A] P₀) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom (f.lcomp Aᵐᵒᵖ A)) ≫
        (moduleCatMulOppositeEquivModCatOpDualIso (ModuleCat.of A P₁)
          (proj_moduleCatEquivModCat_functor_obj P₁)).hom =
      (moduleCatMulOppositeEquivModCatOpDualIso (ModuleCat.of A P₀)
          (proj_moduleCatEquivModCat_functor_obj P₀)).hom ≫
        ((projDualFunctor (SingleObj Aᵐᵒᵖ)).map (moduleCatEquivModCatProjHom f).op).hom := by
  ext X d
  apply (projDualValueEquiv (moduleCatEquivModCatProj P₁) X.unop.unop).injective
  have h := projDualValueEquiv_map_app (moduleCatEquivModCatProjHom f) X.unop.unop
    ((projDualValueEquiv (moduleCatEquivModCatProj P₀) X.unop.unop).symm
      (moduleCatEquivModCatDualAddEquiv (ModuleCat.of A P₀) d))
  rw [AddEquiv.apply_symm_apply] at h
  exact ((projDualValueEquiv_moduleCatMulOppositeEquivModCatOpDualIso_hom_app _ _ X _).trans
    (moduleCatEquivModCatDualAddEquiv_lcomp f d)).trans h.symm

/-- If `f` and a surjection `π` form an exact sequence of modules, a functor preserving the
cokernel of `f` identifies the image of the target of `π` with the cokernel of the image of `f`. -/
private def mapIsoCokernelOfExact {R : Type u} [Ring R] {C : Type*} [Category C]
    [HasZeroMorphisms C] (F : ModuleCat.{u} R ⥤ C) [F.PreservesZeroMorphisms]
    {M N P : ModuleCat.{u} R} {f : M ⟶ N} {π : N ⟶ P} (hfπ : Function.Exact f.hom π.hom)
    (hπ : Function.Surjective π.hom) [PreservesColimit (parallelPair f 0) F] :
    F.obj P ≅ cokernel (F.map f) :=
  F.mapIso ((cokernelIsCokernel f).coconePointUniqueUpToIso
      (ModuleCat.isColimitCokernelCofork f π hfπ hπ)).symm ≪≫
    PreservesCokernel.iso F f

/-- The identification `mapIsoCokernelOfExact` is compatible with the quotient maps. -/
@[reassoc]
private theorem map_comp_mapIsoCokernelOfExact_hom {R : Type u} [Ring R] {C : Type*}
    [Category C] [HasZeroMorphisms C] (F : ModuleCat.{u} R ⥤ C) [F.PreservesZeroMorphisms]
    {M N P : ModuleCat.{u} R} {f : M ⟶ N} {π : N ⟶ P} (hfπ : Function.Exact f.hom π.hom)
    (hπ : Function.Surjective π.hom) [PreservesColimit (parallelPair f 0) F] :
    F.map π ≫ (mapIsoCokernelOfExact F hfπ hπ).hom = cokernel.π (F.map f) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_inv (cokernelIsCokernel _)
    (ModuleCat.isColimitCokernelCofork f π hfπ hπ) WalkingParallelPair.one
  simp only [Cofork.app_one_eq_π, CokernelCofork.π_ofπ, Cofork.π_ofπ] at h
  rw [mapIsoCokernelOfExact, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
    ← Functor.map_comp, h, PreservesCokernel.π_iso_hom]

/-- The ring transpose of `f` corresponds to the categorical transpose of its image. -/
def moduleCatMulOppositeEquivModCatOpTransposeIso (f : P₁ →ₗ[A] P₀) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f)) ≅
      ModCat.transpose (moduleCatEquivModCatProjHom f) :=
  mapIsoCokernelOfExact (moduleCatMulOppositeEquivModCatOp.{u} A).functor
      (f := ModuleCat.ofHom (f.lcomp Aᵐᵒᵖ A)) (π := ModuleCat.ofHom (AuslanderReitenTranspose.mk f))
      (LinearMap.exact_iff.2 (AuslanderReitenTranspose.ker_mk f))
      (AuslanderReitenTranspose.mk_surjective f) ≪≫
    cokernel.mapIso _ _
      (moduleCatMulOppositeEquivModCatOpDualIso _ (proj_moduleCatEquivModCat_functor_obj P₀))
      (moduleCatMulOppositeEquivModCatOpDualIso _ (proj_moduleCatEquivModCat_functor_obj P₁))
      (moduleCatMulOppositeEquivModCatOpDualIso_hom_naturality f)

/-- The comparison of transposes is compatible with the quotient maps from the duals of `P₁`. -/
@[reassoc (attr := simp)]
theorem moduleCatMulOppositeEquivModCatOp_map_mk_comp_transposeIso_hom (f : P₁ →ₗ[A] P₀) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.map
        (ModuleCat.ofHom (AuslanderReitenTranspose.mk f)) ≫
        (moduleCatMulOppositeEquivModCatOpTransposeIso f).hom =
      (moduleCatMulOppositeEquivModCatOpDualIso (ModuleCat.of A P₁)
          (proj_moduleCatEquivModCat_functor_obj P₁)).hom ≫ cokernel.π _ := by
  rw [moduleCatMulOppositeEquivModCatOpTransposeIso, Iso.trans_hom,
    map_comp_mapIsoCokernelOfExact_hom_assoc, cokernel.mapIso_hom, cokernel.π_desc]

/-- The presented module `X` corresponds to the cokernel of the image of `f`. -/
def moduleCatEquivModCatCokernelIso {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}
    (hfπ : Function.Exact f π) (hπ : Function.Surjective π) :
    (moduleCatEquivModCat.{u} A).functor.obj X ≅ cokernel (moduleCatEquivModCatProjHom f).hom :=
  mapIsoCokernelOfExact (moduleCatEquivModCat.{u} A).functor (f := ModuleCat.ofHom f)
    (π := ModuleCat.ofHom π) hfπ hπ

/-- The comparison of cokernels is compatible with the quotient maps from `P₀`. -/
@[reassoc (attr := simp)]
theorem moduleCatEquivModCat_map_comp_cokernelIso_hom {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀}
    {π : P₀ →ₗ[A] X} (hfπ : Function.Exact f π) (hπ : Function.Surjective π) :
    (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom π) ≫
        (moduleCatEquivModCatCokernelIso hfπ hπ).hom =
      cokernel.π (moduleCatEquivModCatProjHom f).hom :=
  map_comp_mapIsoCokernelOfExact_hom _ hfπ hπ

end TauCeti
