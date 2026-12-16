/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Transpose
public import TauCeti.RingTheory.Morita.FiniteProjective.Dual
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# `Tor` of the Auslander–Reiten transpose over a ring

For an algebra `A` over a commutative ring `R`, a finite projective presentation
`P₁ ⟶ P₀ ⟶ X ⟶ 0` of a left `A`-module and any left `A`-module `N`, this file proves the
Auslander–Bridger formula

  `stable Hom_A(X, N) ≃ₗ[R] Tor₁^A(Tr X, N)`,

naturally in `N` (`TauCeti.stableHomLinearEquivBalancedTorTranspose` and
`TauCeti.stableHomLinearEquivBalancedTorTranspose_naturality`). Here `Tr X` is the right module
`TauCeti.AuslanderReitenTranspose`, the cokernel of the dual map `P₀* ⟶ P₁*`, and the stable Hom
module is the `R`-module of morphisms in the projective stable category of `ModuleCat A`.

The formula is deduced from its preadditive version over the one-object category `SingleObj Aᵐᵒᵖ`,
`TauCeti.ModCat.stableHomAddEquivTorTranspose`. Under `moduleCatMulOppositeEquivModCatOp`, the
transpose of a morphism `u` of finitely generated projective modules corresponds to
`TauCeti.ModCat.transpose` of its image under `finiteProjectiveModulesEquivProj`
(`TauCeti.moduleCatMulOppositeEquivModCatOpTransposeIso`), since both are cokernels of dual maps
and the duals correspond (`TauCeti.finiteProjectiveModulesEquivProjDualIso`). The equivalence
`moduleCatEquivModCat` identifies the projective stable categories, and `BalancedTor` corresponds
to `ModCat.tor` (`TauCeti.balancedTorForgetIso`). This gives the formula additively and
naturally in `N`. It is then `R`-linear, because on both sides a scalar `r` acts through the image
of `r • 𝟙 N` (`CategoryTheory.Functor.map_smul_of_naturality`).

## References

* M. Auslander, *Functors and morphisms determined by objects*, in: Representation theory of
  algebras (Philadelphia, 1976), Lecture Notes in Pure Appl. Math. 37, Dekker, 1978, 1–244,
  Part I, Proposition 3.2, and the observation after Proposition 3.3 that these isomorphisms are
  linear over every ring acting on `Tr X`.
* M. Auslander, M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969), Chapter 2,
  §1, for the transpose.
* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. 365 (2003),
  267–270.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe t u

namespace TauCeti

variable {A : Type u} [Ring A]

section Transpose

variable {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q)

/-- The Auslander–Reiten transpose of a morphism `u` of finitely generated projective
modules is the cokernel of its dual map. -/
private def auslanderReitenTransposeIsoCokernel :
    ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose u.hom.hom) ≅
      cokernel (ModuleCat.ofHom (u.hom.hom.lcomp Aᵐᵒᵖ A)) :=
  IsColimit.coconePointUniqueUpToIso
    (ModuleCat.isColimitCokernelCofork _
      (ModuleCat.ofHom (AuslanderReitenTranspose.mk u.hom.hom))
      (LinearMap.exact_iff.2 (AuslanderReitenTranspose.ker_mk _))
      (AuslanderReitenTranspose.mk_surjective _))
    (colimit.isColimit _)

/-- Under the one-object module equivalences, the Auslander–Reiten transpose of a morphism `u`
of finitely generated projective modules is the transpose `ModCat.transpose` of the image of `u`
in the finitely generated projective modules over `SingleObj Aᵐᵒᵖ`. -/
def moduleCatMulOppositeEquivModCatOpTransposeIso :
    (moduleCatMulOppositeEquivModCatOp A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose u.hom.hom)) ≅
      ModCat.transpose ((finiteProjectiveModulesEquivProj A).functor.map u) :=
  (moduleCatMulOppositeEquivModCatOp A).functor.mapIso (auslanderReitenTransposeIsoCokernel u) ≪≫
    PreservesCokernel.iso _ _ ≪≫
      cokernel.mapIso _ _ (finiteProjectiveModulesEquivProjDualIso A Q)
        (finiteProjectiveModulesEquivProjDualIso A P)
        (finiteProjectiveModulesEquivProjDualIso_hom_naturality A u)

end Transpose

section Cokernel

variable {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) {X : ModuleCat.{u} A}
  (π : Q.obj ⟶ X)

/-- A module presented by a morphism `u` of finitely generated projective modules corresponds to
the cokernel of the image of `u` over `SingleObj Aᵐᵒᵖ`. -/
private def moduleCatEquivModCatObjIsoCokernel (hπ : Function.Exact u.hom.hom π.hom)
    (hπ' : Function.Surjective π) :
    (moduleCatEquivModCat A).functor.obj X ≅
      cokernel ((finiteProjectiveModulesEquivProj A).functor.map u).hom :=
  (moduleCatEquivModCat A).functor.mapIso
      (IsColimit.coconePointUniqueUpToIso (ModuleCat.isColimitCokernelCofork u.hom π hπ hπ')
        (colimit.isColimit _)) ≪≫
    PreservesCokernel.iso _ _ ≪≫
      cokernel.mapIso _ _ (eqToIso (finiteProjectiveModulesEquivProj_functor_obj_obj A P).symm)
        (eqToIso (finiteProjectiveModulesEquivProj_functor_obj_obj A Q).symm)
        (by simp [finiteProjectiveModulesEquivProj_functor_map_hom])

end Cokernel

section Stable

/-- The equivalence `moduleCatEquivModCat` pulls the projective stable ideal over
`SingleObj Aᵐᵒᵖ` back to the projective stable ideal over `A`. -/
private theorem projectiveStableIdeal_eq_comap_moduleCatEquivModCat :
    (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableIdeal =
      (ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableIdeal.comap
        (moduleCatEquivModCat A).functor :=
  ExactStructure.projectiveStableIdeal_eq_comap_of_equivalence _ _ _ fun _ ↦ by
    rw [ExactStructure.abelian_isProjective_iff, ExactStructure.abelian_isProjective_iff,
      Equivalence.map_projective_iff]

/-- The functor of the stable equivalence induced by `moduleCatEquivModCat` sends the stable
image of `X` to the stable image of the corresponding module over `SingleObj Aᵐᵒᵖ`. -/
private theorem mapEquivalence_functor_obj_projectiveStableFunctor_obj (X : ModuleCat.{u} A) :
    (MorphismIdeal.mapEquivalence _ _ _
        (projectiveStableIdeal_eq_comap_moduleCatEquivModCat (A := A))).functor.obj
        ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X) =
      (ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableFunctor.obj
        ((moduleCatEquivModCat A).functor.obj X) := by
  rw [MorphismIdeal.mapEquivalence_functor, MorphismIdeal.map_obj_quotientFunctor_obj]

/-- The equivalence `moduleCatEquivModCat` identifies the stable Hom groups over `A` with those
over `SingleObj Aᵐᵒᵖ`, through the induced equivalence of projective stable categories. -/
private def stableHomAddEquivModCat (X N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃+
      ((ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableFunctor.obj
          ((moduleCatEquivModCat A).functor.obj X) ⟶
        (ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableFunctor.obj
          ((moduleCatEquivModCat A).functor.obj N)) :=
  let e := MorphismIdeal.mapEquivalence _ _ _
    (projectiveStableIdeal_eq_comap_moduleCatEquivModCat (A := A))
  (AddEquiv.ofBijective e.functor.mapAddHom (by
      rw [Functor.coe_mapAddHom]
      exact e.fullyFaithfulFunctor.map_bijective _ _)).trans
    (Linear.homCongr ℤ (eqToIso (mapEquivalence_functor_obj_projectiveStableFunctor_obj X))
      (eqToIso (mapEquivalence_functor_obj_projectiveStableFunctor_obj N))).toAddEquiv

/-- The identification `stableHomAddEquivModCat` is natural in the target. -/
private theorem stableHomAddEquivModCat_comp (X : ModuleCat.{u} A) {N N' : ModuleCat.{u} A}
    (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomAddEquivModCat X N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      stableHomAddEquivModCat X N φ ≫
        (ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableFunctor.map
          ((moduleCatEquivModCat A).functor.map g) := by
  simp only [stableHomAddEquivModCat, AddEquiv.trans_apply, AddEquiv.ofBijective_apply,
    Functor.coe_mapAddHom, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    Linear.homCongr_apply, eqToIso.inv, eqToIso.hom, Functor.map_comp, Category.assoc]
  rw [Functor.congr_hom (MorphismIdeal.mapEquivalence_functor _ _ _ _)
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g)]
  simp only [Category.assoc, eqToHom_trans]
  rw [MorphismIdeal.map_map_quotientFunctor_map]
  simp only [eqToHom_trans_assoc]

end Stable

variable (R : Type t) [CommRing R] [Algebra R A]

/-- The right-hand side of `balancedTorForgetIso` at a right module `M`, as a composite. Stating
this definitional equality separately keeps elaboration of `torTransposeIso` fast. -/
private theorem comp_tor_obj_eq (M : ModuleCat.{u} Aᵐᵒᵖ) :
    (moduleCatEquivModCat A).functor ⋙
        (ModCat.tor 1).obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M) =
      ((moduleCatMulOppositeEquivModCatOp A).functor ⋙ ModCat.tor 1 ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat A).functor).obj M :=
  rfl

/-- `Tor₁` of the image over `SingleObj Aᵐᵒᵖ` of the Auslander–Reiten transpose of `u`, as a
functor of the left module, is `BalancedTor` of the transpose after forgetting the `R`-module
structure. -/
private def torTransposeIso {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) :
    (moduleCatEquivModCat A).functor ⋙
        (ModCat.tor 1).obj (ModCat.transpose ((finiteProjectiveModulesEquivProj A).functor.map u)) ≅
      (BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose u.hom.hom)) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  Functor.isoWhiskerLeft _
      ((ModCat.tor 1).mapIso (moduleCatMulOppositeEquivModCatOpTransposeIso u).symm) ≪≫
    eqToIso (comp_tor_obj_eq _) ≪≫ ((balancedTorForgetIso R A 1).app _).symm

/-- The components of `torTransposeIso` are natural in the left module. -/
private theorem torTransposeIso_app_hom_naturality
    {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) {N N' : ModuleCat.{u} A}
    (g : N ⟶ N')
    (y : ((ModCat.tor 1).obj
      (ModCat.transpose ((finiteProjectiveModulesEquivProj A).functor.map u))).obj
        ((moduleCatEquivModCat A).functor.obj N)) :
    ((torTransposeIso R u).app N').hom (((ModCat.tor 1).obj
        (ModCat.transpose ((finiteProjectiveModulesEquivProj A).functor.map u))).map
          ((moduleCatEquivModCat A).functor.map g) y) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose u.hom.hom))).map g
        (((torTransposeIso R u).app N).hom y) :=
  NatTrans.naturality_apply (torTransposeIso R u).hom g y

variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
  [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
  [Module.Projective A P₁] {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}

/-- The Auslander–Bridger isomorphism over a ring, as an additive isomorphism. -/
private def stableHomAddEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃+
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N :=
  let u : FiniteProjectiveModules.of A P₁ ⟶ FiniteProjectiveModules.of A P₀ :=
    ObjectProperty.homMk (ModuleCat.ofHom f)
  (stableHomAddEquivModCat X N).trans <|
    (Linear.homCongr ℤ ((ExactStructure.abelian _).projectiveStableFunctor.mapIso
      (moduleCatEquivModCatObjIsoCokernel u (ModuleCat.ofHom π) hfπ hπ))
        (Iso.refl _)).toAddEquiv.trans <|
    (ModCat.stableHomAddEquivTorTranspose _ _).trans
      ((torTransposeIso R u).app N).addCommGroupIsoToAddEquiv

private theorem stableHomAddEquivBalancedTorTranspose_naturality (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomAddEquivBalancedTorTranspose R hfπ hπ N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).map g
        (stableHomAddEquivBalancedTorTranspose R hfπ hπ N φ) := by
  simp only [stableHomAddEquivBalancedTorTranspose, AddEquiv.trans_apply,
    stableHomAddEquivModCat_comp, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    Linear.homCongr_apply, Iso.refl_hom, Category.comp_id, ← Category.assoc,
    ModCat.stableHomAddEquivTorTranspose_naturality]
  rw [Iso.addCommGroupIsoToAddEquiv_apply, Iso.addCommGroupIsoToAddEquiv_apply]
  exact torTransposeIso_app_hom_naturality R _ g _

open scoped ModuleCat.Algebra

/-- **The Auslander–Bridger formula over a ring.** For an `R`-algebra `A`, a presentation
`P₁ ⟶ P₀ ⟶ X ⟶ 0` by finitely generated projective left modules and any left module `N`, the
`R`-module of morphisms from `X` to `N` in the projective stable category is isomorphic to the
`R`-module `Tor₁^A(Tr X, N)`, where `Tr X` is the Auslander–Reiten transpose of `f`. -/
def stableHomLinearEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃ₗ[R]
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N :=
  (stableHomAddEquivBalancedTorTranspose R hfπ hπ N).toLinearEquiv fun r φ ↦
    Functor.map_smul_of_naturality
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f)))
      (fun N r z ↦ by rw [Functor.map_smul]; simp)
      (fun N ↦ (stableHomAddEquivBalancedTorTranspose R hfπ hπ N).toAddMonoidHom)
      (stableHomAddEquivBalancedTorTranspose_naturality R hfπ hπ) r φ

/-- The `R`-linear Auslander–Bridger isomorphism over a ring has the additive one as underlying
function. -/
private theorem coe_stableHomLinearEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ⇑(stableHomLinearEquivBalancedTorTranspose R hfπ hπ N) =
      stableHomAddEquivBalancedTorTranspose R hfπ hπ N :=
  AddEquiv.coe_toLinearEquiv _ _

/-- The Auslander–Bridger isomorphism over a ring is natural in the left module. -/
theorem stableHomLinearEquivBalancedTorTranspose_naturality (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomLinearEquivBalancedTorTranspose R hfπ hπ N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).map g
        (stableHomLinearEquivBalancedTorTranspose R hfπ hπ N φ) := by
  rw [coe_stableHomLinearEquivBalancedTorTranspose, coe_stableHomLinearEquivBalancedTorTranspose]
  exact stableHomAddEquivBalancedTorTranspose_naturality R hfπ hπ g φ

/-- **The Auslander–Bridger formula over a ring**, in existence form: the `R`-module of
morphisms from `X` to `N` in the projective stable category is isomorphic to `Tor₁^A(Tr X, N)`. -/
theorem nonempty_stableHomEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    Nonempty (((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃ₗ[R]
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N) :=
  ⟨stableHomLinearEquivBalancedTorTranspose R hfπ hπ N⟩

end TauCeti
