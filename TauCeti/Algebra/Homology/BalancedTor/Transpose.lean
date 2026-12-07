/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Transpose
public import TauCeti.CategoryTheory.Exact.Stable.Abelian

/-!
# The Auslander–Bridger formula over a ring

Let `A` be an algebra over a commutative ring `R`, and let `P₁ ⟶ P₀ ⟶ X ⟶ 0` be a presentation of a
left `A`-module `X` by finitely generated projective modules, with first map `f`. Write
`Tr f = AuslanderReitenTranspose f` for its Auslander–Bridger transpose, the cokernel of
`Hom_A(P₀, A) ⟶ Hom_A(P₁, A)`, a right `A`-module. This file proves the Auslander–Bridger formula

  `stable Hom_A(X, N) ≃ₗ[R] Tor₁^A(Tr f, N)`

for every left `A`-module `N` (`TauCeti.stableHomLinearEquivBalancedTorTranspose`), naturally in
`N` (`TauCeti.stableHomLinearEquivBalancedTorTranspose_naturality`). Here the stable `Hom` group is
the group of morphisms in the projective stable category of `ModuleCat A`, that is, linear maps
modulo those factoring through a projective module, and `Tor₁^A` is `TauCeti.BalancedTor R A 1`.

This is the one-object case of the formula over a preadditive category
(`TauCeti.ModCat.stableHomAddEquivTorTranspose`), applied to `SingleObj Aᵐᵒᵖ`. The equivalence
`moduleCatEquivModCat` carries `P₀` and `P₁` to finitely generated projective modules over
`SingleObj Aᵐᵒᵖ`, it carries `X` to the cokernel of the image of `f`, and it identifies the stable
`Hom` groups (`TauCeti.ExactStructure.abelianStableHomAddEquiv`). The dual `Hom_A(P, A)` of a
finitely generated projective module, with `A` acting by right multiplication, corresponds under
`moduleCatMulOppositeEquivModCatOp` to the categorical dual `ModCat.projDualFunctor`, because the
regular module `A` corresponds to the representable `Hom(-, ∗)` and right multiplication by `a`
to postcomposition with `op a`. Hence the ring transpose corresponds to the categorical transpose
`ModCat.transpose`, and `TauCeti.balancedTorForgetIso` identifies `ModCat.tor 1` over
`SingleObj Aᵐᵒᵖ` with `BalancedTor R A 1`. The resulting additive equivalence is natural in `N`, so
it commutes with the scalar endomorphisms `r • 𝟙 N` and is therefore `R`-linear.

## References

* M. Auslander, *Functors and morphisms determined by objects*, in: Representation theory of
  algebras (Philadelphia, 1976), Lecture Notes in Pure Appl. Math. 37, Dekker, 1978, 1–244,
  Part I, §3, Proposition 3.2.
* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Chapter 2, §1, for the transpose.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u t

namespace TauCeti

variable {A : Type u} [Ring A]

namespace BalancedTorTranspose

open ModCat

/-- A linear form `d : P → A` corresponds to the morphism from the module over `SingleObj Aᵐᵒᵖ`
attached to `P` to the representable `Hom(-, ∗)` attached to `A`. -/
private def dualAddEquiv (P : ModuleCat.{u} A) :
    Module.Dual A P ≃+ ((moduleCatEquivModCat.{u} A).functor.obj P ⟶
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) :=
  AddEquiv.mk' ((ModuleCat.homAddEquiv.symm.toEquiv.trans
      (moduleCatEquivModCat.{u} A).fullyFaithfulFunctor.homEquiv).trans
      ((Iso.refl _).homCongr (moduleCatEquivModCatSelfIso A))) fun d d' ↦ by
    simp [Iso.homCongr_apply, Preadditive.add_comp]

private theorem dualAddEquiv_apply (P : ModuleCat.{u} A) (d : Module.Dual A P) :
    dualAddEquiv P d = (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom d) ≫
      (moduleCatEquivModCatSelfIso A).hom :=
  rfl

private theorem dualAddEquiv_hom_app (P : ModuleCat.{u} A) (d : Module.Dual A P)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (p : P) :
    AddCommGrpCat.Hom.hom ((dualAddEquiv P d).hom.app X) p = (MulOpposite.op (d p) : Aᵐᵒᵖ) := by
  rw [dualAddEquiv_apply, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatEquivModCat_functor_map_hom_app]
  exact moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply (A := A) X (d p)

/-- Right multiplication by `b` on linear forms is postcomposition with `b : ∗ ⟶ ∗`. -/
private theorem dualAddEquiv_smul (P : ModuleCat.{u} A) (b : Aᵐᵒᵖ) (d : Module.Dual A P) :
    dualAddEquiv P (b • d) = dualAddEquiv P d ≫ (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).map
      (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) b := by
  ext X p
  refine (dualAddEquiv_hom_app P (b • d) X p).trans ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply]
  refine Eq.trans ?_ (congrArg (AddCommGrpCat.Hom.hom (((ModCat.yoneda _).map b).hom.app X))
    (dualAddEquiv_hom_app P d X p)).symm
  rfl

/-- The ring dual `Hom_A(P, A)` of a module whose image is finitely generated projective
corresponds to its categorical dual over `SingleObj Aᵐᵒᵖ`. -/
private def dualIso (P : ModuleCat.{u} A)
    (hP : proj (SingleObj Aᵐᵒᵖ) ((moduleCatEquivModCat.{u} A).functor.obj P)) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P)) ≅
      ((projDualFunctor (SingleObj Aᵐᵒᵖ)).obj (op ⟨_, hP⟩)).obj :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦
    ((dualAddEquiv P).trans (projDualValueEquiv ⟨_, hP⟩ X.unop.unop).symm).toAddCommGrpIso)
    (fun {X Y} f ↦ by
      ext d
      apply (projDualValueEquiv ⟨_, hP⟩ Y.unop.unop).injective
      have hf := ConcreteCategory.congr_hom (moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map
          (A := A) (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P)) f) d
      have h := projDualValueEquiv_obj_map ⟨_, hP⟩ f.unop.unop
        ((projDualValueEquiv ⟨_, hP⟩ X.unop.unop).symm (dualAddEquiv P d))
      rw [AddEquiv.apply_symm_apply] at h
      exact ((AddEquiv.apply_symm_apply _ _).trans (congrArg (dualAddEquiv P) hf)).trans
        ((dualAddEquiv_smul P f.unop.unop d).trans h.symm)))

variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]

private theorem proj_obj (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] :
    proj (SingleObj Aᵐᵒᵖ) ((moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A P)) :=
  proj_iff.2 ⟨(ModuleCat.projective_moduleCatEquivModCat_functor_obj_iff _).2
      ((IsProjective.iff_projective P).1 inferInstance),
    (ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff _).2 inferInstance⟩

/-- A finitely generated projective `A`-module, viewed in `proj (SingleObj Aᵐᵒᵖ)`. -/
private abbrev projObj (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] : (proj (SingleObj Aᵐᵒᵖ)).FullSubcategory :=
  ⟨_, proj_obj P⟩

private theorem dualAddEquiv_lcomp (f : P₁ →ₗ[A] P₀) (d : Module.Dual A P₀) :
    dualAddEquiv (ModuleCat.of A P₁) (f.lcomp Aᵐᵒᵖ A d) =
      (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom f) ≫
        dualAddEquiv (ModuleCat.of A P₀) d := by
  rw [dualAddEquiv_apply, dualAddEquiv_apply, ← Category.assoc, ← Functor.map_comp]
  rfl

variable [Module.Finite A P₀] [Module.Projective A P₀] [Module.Finite A P₁]
  [Module.Projective A P₁]

/-- A linear map between finitely generated projective modules, viewed in
`proj (SingleObj Aᵐᵒᵖ)`. -/
private abbrev projHom (f : P₁ →ₗ[A] P₀) : projObj (A := A) P₁ ⟶ projObj P₀ :=
  ObjectProperty.homMk ((moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom f))

private theorem dualIso_hom_naturality (f : P₁ →ₗ[A] P₀) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.map (ModuleCat.ofHom (f.lcomp Aᵐᵒᵖ A)) ≫
        (dualIso (ModuleCat.of A P₁) (proj_obj P₁)).hom =
      (dualIso (ModuleCat.of A P₀) (proj_obj P₀)).hom ≫
        ((projDualFunctor (SingleObj Aᵐᵒᵖ)).map (projHom f).op).hom := by
  ext X d
  apply (projDualValueEquiv (projObj P₁) X.unop.unop).injective
  have h := projDualValueEquiv_map_app (projHom f) X.unop.unop
    ((projDualValueEquiv (projObj P₀) X.unop.unop).symm (dualAddEquiv (ModuleCat.of A P₀) d))
  rw [AddEquiv.apply_symm_apply] at h
  exact ((AddEquiv.apply_symm_apply _ _).trans (dualAddEquiv_lcomp f d)).trans h.symm

/-- The ring transpose of `f` corresponds to the categorical transpose of its image. -/
private def transposeIso (f : P₁ →ₗ[A] P₀) :
    (moduleCatMulOppositeEquivModCatOp.{u} A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f)) ≅ ModCat.transpose (projHom f) :=
  (moduleCatMulOppositeEquivModCatOp.{u} A).functor.mapIso
      ((cokernelIsCokernel _).coconePointUniqueUpToIso
        (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom (f.lcomp Aᵐᵒᵖ A))
          (ModuleCat.ofHom (AuslanderReitenTranspose.mk f))
          (LinearMap.exact_iff.2 (AuslanderReitenTranspose.ker_mk f))
          (AuslanderReitenTranspose.mk_surjective f))).symm ≪≫
    PreservesCokernel.iso _ _ ≪≫
      cokernel.mapIso _ _ (dualIso _ (proj_obj P₀)) (dualIso _ (proj_obj P₁))
        (dualIso_hom_naturality f)

/-- The presented module `X` corresponds to the cokernel of the image of `f`. -/
private def cokernelIso {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}
    (hfπ : Function.Exact f π) (hπ : Function.Surjective π) :
    (moduleCatEquivModCat.{u} A).functor.obj X ≅ cokernel (projHom f).hom :=
  (moduleCatEquivModCat.{u} A).functor.mapIso
      ((cokernelIsCokernel _).coconePointUniqueUpToIso
        (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom f) (ModuleCat.ofHom π) hfπ hπ)).symm ≪≫
    PreservesCokernel.iso _ _

end BalancedTorTranspose

open BalancedTorTranspose

variable (R : Type*) [CommRing R] [Algebra R A]
variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
  [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
  [Module.Projective A P₁] {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}

/-- The additive equivalence underlying `stableHomLinearEquivBalancedTorTranspose`. -/
private def stableHomAddEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃+
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N :=
  let S := (ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableFunctor
  (ExactStructure.abelianStableHomAddEquiv (moduleCatEquivModCat.{u} A) X N).trans <|
    (AddEquiv.mk' ((S.mapIso (cokernelIso hfπ hπ)).homCongr (Iso.refl _)) fun φ ψ ↦ by
      simp [Iso.homCongr_apply, Preadditive.comp_add]).trans <|
    (ModCat.stableHomAddEquivTorTranspose (projHom f) _).trans <|
    ((((ModCat.tor 1).mapIso (transposeIso f)).app _).symm.addCommGroupIsoToAddEquiv).trans
      (((balancedTorForgetIso R A 1).app _).app N).symm.addCommGroupIsoToAddEquiv

private theorem stableHomAddEquivBalancedTorTranspose_naturality (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomAddEquivBalancedTorTranspose R hfπ hπ N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).map g
        (stableHomAddEquivBalancedTorTranspose R hfπ hπ N φ) := by
  simp only [stableHomAddEquivBalancedTorTranspose, AddEquiv.trans_apply,
    ExactStructure.abelianStableHomAddEquiv_naturality]
  simp only [AddEquiv.mk', AddEquiv.coe_mk, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id, Functor.mapIso_inv]
  rw [← Category.assoc, ModCat.stableHomAddEquivTorTranspose_naturality]
  have h₂ := ConcreteCategory.congr_hom (((ModCat.tor 1).map (transposeIso f).inv).naturality
    ((moduleCatEquivModCat.{u} A).functor.map g))
  have h₃ := ConcreteCategory.congr_hom (((balancedTorForgetIso R A 1).app
    (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).inv.naturality g)
  exact (congrArg _ (h₂ _)).trans (h₃ _)

open scoped ModuleCat.Algebra in
/-- **The Auslander–Bridger formula.** For a presentation `P₁ ⟶ P₀ ⟶ X ⟶ 0` of a left `A`-module
`X` by finitely generated projective modules with first map `f`, the stable morphisms from `X` to
a left module `N` form an `R`-module isomorphic to `Tor₁^A(Tr f, N)`, where `Tr f` is the
Auslander–Bridger transpose. -/
def stableHomLinearEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃ₗ[R]
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N where
  __ := stableHomAddEquivBalancedTorTranspose R hfπ hπ N
  map_smul' r φ := by
    have h : r • φ = φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map
        (r • 𝟙 N) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]
    simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
      RingHom.id_apply]
    rw [h, stableHomAddEquivBalancedTorTranspose_naturality, Functor.map_smul,
      CategoryTheory.Functor.map_id]
    rfl

open scoped ModuleCat.Algebra in
/-- The Auslander–Bridger formula is natural in the left module. -/
theorem stableHomLinearEquivBalancedTorTranspose_naturality (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomLinearEquivBalancedTorTranspose R hfπ hπ N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).map g
        (stableHomLinearEquivBalancedTorTranspose R hfπ hπ N φ) :=
  stableHomAddEquivBalancedTorTranspose_naturality R hfπ hπ g φ

open scoped ModuleCat.Algebra in
/-- **The Auslander–Bridger formula**, `stable Hom_A(X, N) ≃ₗ[R] Tor₁^A(Tr f, N)`, for a
presentation `P₁ ⟶ P₀ ⟶ X ⟶ 0` by finitely generated projective modules with first map `f`. -/
theorem nonempty_stableHomEquivBalancedTorTranspose (R : Type t) [CommRing R] [Algebra R A]
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
    [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [Module.Projective A P₁] {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}
    (hfπ : Function.Exact f π) (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    Nonempty (((TauCeti.ExactStructure.projectiveStableFunctor
        (TauCeti.ExactStructure.abelian (ModuleCat.{u} A))).obj X ⟶
      (TauCeti.ExactStructure.projectiveStableFunctor
        (TauCeti.ExactStructure.abelian (ModuleCat.{u} A))).obj N) ≃ₗ[R]
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (TauCeti.AuslanderReitenTranspose f))).obj N) :=
  ⟨stableHomLinearEquivBalancedTorTranspose R hfπ hπ N⟩

end TauCeti
