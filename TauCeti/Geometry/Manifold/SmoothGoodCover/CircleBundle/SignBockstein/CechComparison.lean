/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual coefficient comparisons through both Cech singular augmentations

This module keeps the native source, value and forgetful homology identifications together,
including the two lifted integral coefficient conventions in the sign line calculation.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace TopCat

open CategoryTheory.Limits

section DefaultNerveCoefficients

variable {X : _root_.TopCat.{0}} {ι : Type} (U : ι → Opens X)
  (hX : ⋃ i, (U i : Set X) = Set.univ)
  (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
    ContractibleSpace (openCoverTupleIntersection U a))
  {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.ShortExact)

/-- The native nerve comparison transports the coefficient Bockstein, through both
augmentations of the common total Čech–singular complex. -/
theorem singularCohomologyBockstein_comp_nerveComparison_default (n : ℕ) :
    let R := ModuleCat.of ℤ ℤ
    X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫
        (singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₁ hX hU (n + 1)).hom =
      (singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₃ hX hU n).hom ≫
        (((openCoverNerve U).chainComplex R).shortExact_map_linearYonedaObjFunctor ℤ hS).δ
          n (n + 1) rfl := by
  let R := ModuleCat.of ℤ ℤ
  have : Projective R := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  have (i : ℕ) : Projective ((((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X).X i) :=
    inferInstanceAs (Projective (((_root_.TopCat.toSSet.obj X).chainComplex R).X i))
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  have := _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverNerveTotalAugmentation U R) ℤ S.X₁
  let a := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₁).map
    (openCoverNerveTotalAugmentation U R).op) (n + 1)
  let N₁ := singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₁ hX hU (n + 1)
  let N₃ := singularCohomologyIsoOpenCoverNerveCohomology U R ℤ S.X₃ hX hU n
  let b := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₃).map
    (openCoverNerveTotalAugmentation U R).op) n
  let c₁ := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₁).map
    (openCoverSingularTotalAugmentation U R).op) (n + 1)
  let c₃ := HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ S.X₃).map
    (openCoverSingularTotalAugmentation U R).op) n
  let d := ((openCoverSingularTotal U R).shortExact_map_linearYonedaObjFunctor ℤ hS).δ
    n (n + 1) rfl
  let dN := (((openCoverNerve U).chainComplex R).shortExact_map_linearYonedaObjFunctor ℤ hS).δ
    n (n + 1) rfl
  have h₁ : N₁.hom ≫ a = c₁ :=
    singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
      U R ℤ S.X₁ hX hU _
  have h₃ : N₃.hom ≫ b = c₃ :=
    singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
      U R ℤ S.X₃ hX hU _
  have hs : X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫ c₁ = c₃ ≫ d :=
    (congrArg (· ≫ c₁) (X.singularCohomologyBockstein_eq_δ R ℤ hS n (n + 1) rfl)).trans
      (linearYoneda_coefficient_δ_naturality_general ℤ
        (openCoverSingularTotalAugmentation U R) hS n)
  have hn : dN ≫ a = b ≫ d :=
    linearYoneda_coefficient_δ_naturality_general ℤ
      (openCoverNerveTotalAugmentation U R) hS n
  apply (cancel_mono a).1
  exact (Category.assoc _ _ _).trans <|
    (congrArg (X.singularCohomologyBockstein R ℤ hS n (n + 1) rfl ≫ ·) h₁).trans <|
    hs.trans <| (congrArg (· ≫ d) h₃.symm).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (N₃.hom ≫ ·) hn.symm).trans
      (Category.assoc _ _ _).symm


end DefaultNerveCoefficients

section BothCoefficients

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C]
  (X : _root_.TopCat.{0}) (k : Type*) [Ring k] [Linear k C]
  {R R' A B : C}

/-- Changing the singular-chain source and the cochain values commutes on the same space. -/
theorem singularValueMap_comp_chainCoefficientMap (f : R' ⟶ R) (g : A ⟶ B) (n : ℕ) :
    X.singularCohomologyValueMap (R := R) k g n ≫
        X.singularCohomologyChainCoefficientMap k B f n =
      X.singularCohomologyChainCoefficientMap k A f n ≫
        X.singularCohomologyValueMap (R := R') k g n :=
  _root_.ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map k
    (((SSet.chainComplexFunctor C).map f).app (_root_.TopCat.toSSet.obj X)) g n

/-- The source-coefficient Bockstein comparison uses the actual projective singular chains,
for whichever native linear structure defines the cohomology. -/
theorem singularBockstein_chainCoefficient_naturality_general [Projective R] [Projective R']
    (f : R' ⟶ R) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    X.singularCohomologyBockstein R k hS n (n + 1) rfl ≫
        X.singularCohomologyChainCoefficientMap k S.X₁ f (n + 1) =
      X.singularCohomologyChainCoefficientMap k S.X₃ f n ≫
        X.singularCohomologyBockstein R' k hS n (n + 1) rfl := by
  rw [X.singularCohomologyBockstein_eq_δ R k hS n (n + 1) rfl,
    X.singularCohomologyBockstein_eq_δ R' k hS n (n + 1) rfl]
  dsimp only [_root_.TopCat.singularCohomologyChainCoefficientMap]
  exact linearYoneda_coefficient_δ_naturality_general k
    (((SSet.chainComplexFunctor C).map f).app (_root_.TopCat.toSSet.obj X)) hS n


end BothCoefficients

/-- Reading a lifted integral class down and lifting both coefficient positions restores
exactly the actual change of singular-chain source. -/
theorem singularValueMap_integralCoeffIso_hom_comp_uliftIntIso_inv
    (X : _root_.TopCat.{0}) (n : ℕ) :
    X.singularCohomologyValueMap (R := ModuleCat.of ℤ ℤ) ℤ integralCoeffIso.hom n ≫
        (X.uliftIntCohomologyIso n).inv =
      X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
        integralCoeffIso.hom n := by
  rw [X.uliftIntCohomologyIso_inv, ← Category.assoc]
  erw [singularValueMap_comp_chainCoefficientMap X ℤ integralCoeffIso.hom
    integralCoeffIso.hom n]
  rw [Category.assoc, ← _root_.TopCat.singularCohomologyValueMap_comp, Iso.hom_inv_id,
    _root_.TopCat.singularCohomologyValueMap_id, Category.comp_id]

/-- Changing both native integral coefficient positions transports the mod-two Bockstein,
with the mod-two class changed on the same singular-chain source. -/
theorem integralBockstein_ulift_reading (X : _root_.TopCat.{0})
    (n : ℕ) (a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) n) :
    (X.uliftIntCohomologyIso (n + 1)).inv
        (X.singularCohomologyValueMap ℤ integralCoeffIso.hom (n + 1)
          (X.singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ
            (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl a)) =
      X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl
        (X.singularCohomologyChainCoefficientMap ℤ
          (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) integralCoeffIso.hom n a) := by
  have h := ConcreteCategory.congr_hom
    (singularValueMap_integralCoeffIso_hom_comp_uliftIntIso_inv X (n + 1))
    (X.singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ
      (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl a)
  simp only [ConcreteCategory.comp_apply] at h
  erw [h]
  exact ConcreteCategory.congr_hom
    (singularBockstein_chainCoefficient_naturality_general X ℤ integralCoeffIso.hom
      (zmodCoefficientSequence_shortExact 2) n) a

section ConstantLocallyConstant

variable (X : _root_.TopCat.{0}) {R S : Type} [Ring R] [Ring S]

/-- A coefficient homomorphism acts on actual locally constant sections pointwise. -/
def locallyConstantCoefficientSheafMap (f : R →+ S) :
    X.locallyConstantAddCommGrpSheaf R ⟶ X.locallyConstantAddCommGrpSheaf S :=
  ⟨{ app := fun _ ↦ AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom f)
     naturality := by intro U V i; ext u; rfl }⟩

/-- The native constant-to-locally-constant sheaf identification is natural in coefficients. -/
theorem constantSheafIsoLocallyConstant_coefficient_naturality (f : R →+ S) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom f) ≫ (X.constantSheafIsoLocallyConstant S).hom =
      (X.constantSheafIsoLocallyConstant R).hom ≫ locallyConstantCoefficientSheafMap X f := by
  apply constantSheaf_hom_ext
  change toSheafify (Opens.grothendieckTopology X)
      ((Functor.const _).obj (AddCommGrpCat.of R)) ≫
      (((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom f)).hom ≫ (X.constantSheafIsoLocallyConstant S).hom.hom) =
    toSheafify (Opens.grothendieckTopology X)
      ((Functor.const _).obj (AddCommGrpCat.of R)) ≫
      ((X.constantSheafIsoLocallyConstant R).hom.hom ≫
        (locallyConstantCoefficientSheafMap X f).hom)
  rw [← Category.assoc, toSheafify_comp_constantSheaf_map_hom, Category.assoc,
    _root_.TopCat.toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom,
    ← Category.assoc, _root_.TopCat.toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom]
  ext U r
  simp only [NatTrans.comp_app, Functor.const_map_app, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom]
  rw [_root_.TopCat.constToLocallyConstant_app_apply,
    _root_.TopCat.constToLocallyConstant_app_apply]
  rfl

open scoped Simplicial

variable {ι : Type} (U : ι → Opens X)

/-- The actual Čech coefficient map applies the homomorphism to each locally constant component. -/
theorem cechLocallyConstantComponent_coefficientMap (f : R →+ S) (n : ℕ)
    (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent U S a
        (((cechComplexFunctor U).map (locallyConstantCoefficientSheafMap X f).hom).f n x) =
      LocallyConstant.mapAddMonoidHom f (cechLocallyConstantComponent U R a x) := by
  rw [cechLocallyConstantComponent_apply, cechLocallyConstantComponent_apply]
  erw [TauCeti.CategoryTheory.cechComplexFunctor_map_f_comp_cechXIso_hom_π_apply]
  rfl

/-- In nerve coordinates the actual Čech coefficient map is pointwise application. -/
theorem cechLocallyConstantValues_coefficientMap (f : R →+ S) (n : ℕ)
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve U) _⦋n⦌) :
    cechLocallyConstantValues U S n
        (((cechComplexFunctor U).map (locallyConstantCoefficientSheafMap X f).hom).f n x) σ =
      f (cechLocallyConstantValues U R n x σ) := by
  let p : ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X) := ⟨σ.property.some, by
    rw [← SetLike.mem_coe, coe_piObj_eq_openCoverTupleIntersection]
    exact σ.property.some_mem⟩
  rw [← cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues S hU _ σ p,
    ← cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU _ σ p,
    cechLocallyConstantComponent_coefficientMap]
  rfl

/-- The native Čech–nerve complex comparison commutes with actual coefficient homomorphisms. -/
theorem cechComplexLocallyConstantIsoNerveCochains_coefficient_naturality (f : R →+ S)
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    (cechComplexFunctor U).map (locallyConstantCoefficientSheafMap X f).hom ≫
        (cechComplexLocallyConstantIsoNerveCochains S hU).hom =
      (cechComplexLocallyConstantIsoNerveCochains R hU).hom ≫
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
          (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
            (ModuleCat.ofHom f.toIntLinearMap)) := by
  ext n x
  apply (cochainValuesEquiv ℤ (ModuleCat.of ℤ S) (openCoverNerve U) n).injective
  funext σ
  have h₁ := congrFun (cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f S hU n
    (((cechComplexFunctor U).map (locallyConstantCoefficientSheafMap X f).hom).f n x)) σ
  have h₃ := congrFun (cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f R hU n
    x) σ
  have h₄ := cochainValuesEquiv_comp ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n
    ((cechComplexLocallyConstantIsoNerveCochains R hU).hom.f n x)
    (ModuleCat.ofHom f.toIntLinearMap) σ
  simp only [ModuleCat.hom_ofHom] at h₄
  have h := h₁.trans ((cechLocallyConstantValues_coefficientMap X U f n (hU n) x σ).trans
    ((congrArg f h₃.symm).trans h₄.symm))
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    ModuleCat.forget₂_map, AddCommGrpCat.hom_ofHom, ConcreteCategory.comp_apply]
  erw [_root_.ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact h

/-- The constant-to-locally-constant comparison also reads actual module morphisms. -/
theorem constantSheafIsoLocallyConstant_module_naturality
    (f : ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ S) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map f) ≫
        (X.constantSheafIsoLocallyConstant S).hom =
      (X.constantSheafIsoLocallyConstant R).hom ≫
        locallyConstantCoefficientSheafMap X f.hom.toAddMonoidHom := by
  simp only [ModuleCat.forget₂_obj, ModuleCat.coe_of, ModuleCat.forget₂_map]
  exact constantSheafIsoLocallyConstant_coefficient_naturality X f.hom.toAddMonoidHom

end ConstantLocallyConstant

/-- Actual locally constant coefficient maps compose pointwise. -/
theorem locallyConstantCoefficientSheafMap_comp (X : _root_.TopCat.{0})
    {R S T : Type} [Ring R] [Ring S] [Ring T] (f : R →+ S) (g : S →+ T) :
    locallyConstantCoefficientSheafMap X (g.comp f) =
      locallyConstantCoefficientSheafMap X f ≫ locallyConstantCoefficientSheafMap X g := by
  ext U x
  rfl

/-- The zero coefficient map is the zero morphism of the actual locally constant sheaves. -/
theorem locallyConstantCoefficientSheafMap_zero (X : _root_.TopCat.{0})
    {R S : Type} [Ring R] [Ring S] :
    locallyConstantCoefficientSheafMap X (0 : R →+ S) = 0 := by
  ext U x
  rfl

/-- The actual locally constant multiplication-by-two coefficient sequence on the same base. -/
abbrev locallyConstantModTwoSequence (X : _root_.TopCat.{0}) :
    ShortComplex (X.Sheaf AddCommGrpCat.{0}) :=
  ShortComplex.mk
    (locallyConstantCoefficientSheafMap (R := ULift.{0} ℤ) (S := ULift.{0} ℤ) X
      (zmodCoefficientSequence.{0} 2).f.hom.toAddMonoidHom)
    (locallyConstantCoefficientSheafMap (R := ULift.{0} ℤ) (S := ULift.{0} (ZMod 2)) X
      (zmodCoefficientSequence.{0} 2).g.hom.toAddMonoidHom) (by
        have hz : (zmodCoefficientSequence.{0} 2).g.hom.toAddMonoidHom.comp
            (zmodCoefficientSequence.{0} 2).f.hom.toAddMonoidHom = 0 := by
          apply AddMonoidHom.ext
          intro x
          simpa only [AddMonoidHom.comp_apply, zero_apply, LinearMap.toAddMonoidHom_coe,
            ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using
            ConcreteCategory.congr_hom (zmodCoefficientSequence.{0} 2).zero x
        rw [← locallyConstantCoefficientSheafMap_comp, hz,
          locallyConstantCoefficientSheafMap_zero])

/-- The actual coefficient rows are identified by the native constant-sheaf isomorphisms. -/
@[expose] def constantModTwoIsoLocallyConstant (X : _root_.TopCat.{0}) :
    SignLine.constantModTwoSequence X ≅ locallyConstantModTwoSequence X :=
  ShortComplex.isoMk
    (by
      simpa only [SignLine.constantModTwoSequence, ShortComplex.map_X₁,
        ModuleCat.forget₂_obj_moduleCat_of] using
        X.constantSheafIsoLocallyConstant (ULift.{0} ℤ))
    (by
      simpa only [SignLine.constantModTwoSequence, ShortComplex.map_X₂,
        ModuleCat.forget₂_obj_moduleCat_of] using
        X.constantSheafIsoLocallyConstant (ULift.{0} ℤ))
    (by
      simpa only [SignLine.constantModTwoSequence, ShortComplex.map_X₃,
        ModuleCat.forget₂_obj_moduleCat_of] using
        X.constantSheafIsoLocallyConstant (ULift.{0} (ZMod 2)))
    (by
      simpa only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_f,
        ModuleCat.forget₂_obj, ModuleCat.coe_of, id_eq] using
        (constantSheafIsoLocallyConstant_module_naturality X
          (zmodCoefficientSequence.{0} 2).f).symm)
    (by
      simpa only [ShortComplex.map_X₂, ShortComplex.map_X₃, ShortComplex.map_g,
        ModuleCat.forget₂_obj, ModuleCat.coe_of, id_eq] using
        (constantSheafIsoLocallyConstant_module_naturality X
          (zmodCoefficientSequence.{0} 2).g).symm)

/-- The native sheaf-row identification induces the actual isomorphism of Čech coefficient rows. -/
@[expose] def constantModTwoCechIsoLocallyConstant (X : _root_.TopCat.{0})
    {ι : Type} (U : ι → Opens X) :
    (((SignLine.constantModTwoSequence X).map (sheafToPresheaf _ _)).map
      (cechComplexFunctor U)) ≅
    (((locallyConstantModTwoSequence X).map (sheafToPresheaf _ _)).map
      (cechComplexFunctor U)) :=
  (cechComplexFunctor U).mapShortComplex.mapIso
    ((sheafToPresheaf _ _).mapShortComplex.mapIso (constantModTwoIsoLocallyConstant X))

/-- Reading an actual integral module map as an additive map and rebuilding it preserves it. -/
theorem integralModuleMap_rebuild {R S : Type} [Ring R] [Ring S]
    (f : ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ S) :
    ModuleCat.ofHom f.hom.toAddMonoidHom.toIntLinearMap = f := by
  ext x
  rfl

/-- The actual locally constant Čech mod-two row is the native nerve cochain coefficient row. -/
def locallyConstantModTwoCechIsoNerve (X : _root_.TopCat.{0})
    {ι : Type} (U : ι → Opens X)
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    (((locallyConstantModTwoSequence X).map (sheafToPresheaf _ _)).map
      (cechComplexFunctor U)) ≅
    (((zmodCoefficientSequence.{0} 2).map
      (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjFunctor ℤ)).map
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _)) :=
  ShortComplex.isoMk
    (cechComplexLocallyConstantIsoNerveCochains (ULift.{0} ℤ) hU)
    (cechComplexLocallyConstantIsoNerveCochains (ULift.{0} ℤ) hU)
    (cechComplexLocallyConstantIsoNerveCochains (ULift.{0} (ZMod 2)) hU)
    (by
      have h := cechComplexLocallyConstantIsoNerveCochains_coefficient_naturality X U
        (zmodCoefficientSequence.{0} 2).f.hom.toAddMonoidHom hU
      rw [integralModuleMap_rebuild] at h
      exact h.symm)
    (by
      have h := cechComplexLocallyConstantIsoNerveCochains_coefficient_naturality X U
        (zmodCoefficientSequence.{0} 2).g.hom.toAddMonoidHom hU
      rw [integralModuleMap_rebuild] at h
      exact h.symm)

/-- The native nerve cochain row of the actual multiplication-by-two coefficient sequence. -/
abbrev nerveModTwoModuleRow (X : _root_.TopCat.{0}) {ι : Type} (U : ι → Opens X) :=
  (zmodCoefficientSequence.{0} 2).map
    (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjFunctor ℤ)

/-- Projectivity of the actual native nerve chains makes the module coefficient row short exact. -/
theorem shortExact_nerveModTwoModuleRow (X : _root_.TopCat.{0}) {ι : Type} (U : ι → Opens X) :
    (nerveModTwoModuleRow X U).ShortExact := by
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  exact ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).shortExact_map_linearYonedaObjFunctor
    ℤ (zmodCoefficientSequence_shortExact 2)

section GoodCoverCoefficientRow

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] (C : SmoothGoodCover IM (M := M))

/-- The locally constant mod-two sequence is short exact on the actual smooth good cover. -/
theorem shortExact_cechComplex_locallyConstantModTwoSequence :
    (((locallyConstantModTwoSequence (_root_.TopCat.of M)).map (sheafToPresheaf _ _)).map
      (cechComplexFunctor C.openSet)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (constantModTwoCechIsoLocallyConstant (_root_.TopCat.of M) C.openSet)
    (SignLine.shortExact_cechComplex_constantModTwoSequence IM M C)

/-- The native constant-to-locally-constant Čech row identification commutes with
connecting maps. -/
theorem δ_cechComplex_constantModTwoIsoLocallyConstant (n : ℕ) :
    HomologicalComplex.homologyMap
        (constantModTwoCechIsoLocallyConstant (_root_.TopCat.of M) C.openSet).hom.τ₃ n ≫
        (shortExact_cechComplex_locallyConstantModTwoSequence IM C).δ n (n + 1) rfl =
      (SignLine.shortExact_cechComplex_constantModTwoSequence IM M C).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          (constantModTwoCechIsoLocallyConstant (_root_.TopCat.of M) C.openSet).hom.τ₁ (n + 1) :=
  (HomologicalComplex.HomologySequence.δ_naturality
    (constantModTwoCechIsoLocallyConstant (_root_.TopCat.of M) C.openSet).hom
    (SignLine.shortExact_cechComplex_constantModTwoSequence IM M C)
    (shortExact_cechComplex_locallyConstantModTwoSequence IM C) n (n + 1) rfl).symm

/-- The actual native nerve cochain coefficient sequence is short exact after forgetting modules. -/
theorem shortExact_nerveModTwoCoefficientRow :
    (((zmodCoefficientSequence.{0} 2).map
      (((openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
        (ModuleCat.of ℤ ℤ)).linearYonedaObjFunctor ℤ)).map
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _)).ShortExact :=
  ShortComplex.shortExact_of_iso
    (locallyConstantModTwoCechIsoNerve (_root_.TopCat.of M) C.openSet
      (fun _ a ↦ C.isPreconnected_pi_openSet a))
    (shortExact_cechComplex_locallyConstantModTwoSequence IM C)

/-- The native locally constant Čech–nerve row comparison commutes with connecting maps. -/
theorem δ_cechComplex_locallyConstantModTwoIsoNerve (n : ℕ) :
    HomologicalComplex.homologyMap
        (locallyConstantModTwoCechIsoNerve (_root_.TopCat.of M) C.openSet
          (fun _ a ↦ C.isPreconnected_pi_openSet a)).hom.τ₃ n ≫
        (shortExact_nerveModTwoCoefficientRow IM C).δ n (n + 1) rfl =
      (shortExact_cechComplex_locallyConstantModTwoSequence IM C).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          (locallyConstantModTwoCechIsoNerve (_root_.TopCat.of M) C.openSet
            (fun _ a ↦ C.isPreconnected_pi_openSet a)).hom.τ₁ (n + 1) :=
  (HomologicalComplex.HomologySequence.δ_naturality
    (locallyConstantModTwoCechIsoNerve (_root_.TopCat.of M) C.openSet
      (fun _ a ↦ C.isPreconnected_pi_openSet a)).hom
    (shortExact_cechComplex_locallyConstantModTwoSequence IM C)
    (shortExact_nerveModTwoCoefficientRow IM C) n (n + 1) rfl).symm

/-- Forgetting the actual native nerve module row commutes with its connecting map through
precisely the homology isomorphisms used in the Čech–singular comparison. -/
theorem δ_nerveModTwoCoefficientRow_forget (n : ℕ) :
    (shortExact_nerveModTwoCoefficientRow IM C).δ n (n + 1) rfl ≫
        ((((nerveModTwoModuleRow (_root_.TopCat.of M) C.openSet).X₁).sc
          (n + 1)).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).hom =
      ((((nerveModTwoModuleRow (_root_.TopCat.of M) C.openSet).X₃).sc n).mapHomologyIso
          (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).hom ≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          ((shortExact_nerveModTwoModuleRow (_root_.TopCat.of M) C.openSet).δ n (n + 1) rfl) :=
  coefficient_δ_map_homologyPreservingFunctor
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})
    (shortExact_nerveModTwoModuleRow (_root_.TopCat.of M) C.openSet)
    (shortExact_nerveModTwoCoefficientRow IM C) n

/-- The actual locally constant Čech connecting map is the native singular mod-two Bockstein,
transported through both projective augmentations and the same forgetful homology isomorphisms. -/
theorem δ_cechModTwo_comp_singularComparison (n : ℕ) :
    (shortExact_cechComplex_locallyConstantModTwoSequence IM C).δ n (n + 1) rfl ≫
        (C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} ℤ) (n + 1)).hom =
      (C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) n).hom ≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          ((_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ
            (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl) := by
  let hU := fun (p : ℕ) (a : Fin (p + 1) → C.Index) ↦
    C.contractibleSpace_openCoverTupleIntersection a
  let N₁ := singularCohomologyIsoOpenCoverNerveCohomology
    (X := _root_.TopCat.of M) C.openSet (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) C.iUnion_openSet hU (n + 1)
  let N₃ := singularCohomologyIsoOpenCoverNerveCohomology
    (X := _root_.TopCat.of M) C.openSet (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) C.iUnion_openSet hU n
  have hN : (shortExact_nerveModTwoModuleRow (_root_.TopCat.of M) C.openSet).δ
        n (n + 1) rfl ≫ N₁.inv =
      N₃.inv ≫ (_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ
        (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl :=
    (CommSq.mk (singularCohomologyBockstein_comp_nerveComparison_default
      (X := _root_.TopCat.of M) C.openSet
      C.iUnion_openSet hU (zmodCoefficientSequence_shortExact 2) n)).vert_inv.w
  have hc := δ_cechComplex_locallyConstantModTwoIsoNerve IM C n
  dsimp only [locallyConstantModTwoCechIsoNerve] at hc
  have hf := δ_nerveModTwoCoefficientRow_forget IM C n
  rw [C.cechHomologyLocallyConstantIsoSingularCohomology_def,
    C.cechHomologyLocallyConstantIsoSingularCohomology_def,
    cechHomologyLocallyConstantIsoSingularCohomology_def,
    cechHomologyLocallyConstantIsoSingularCohomology_def]
  dsimp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Functor.mapIso_hom,
    Iso.symm_hom]
  simp only [HomologicalComplex.homologyMapIso_hom, Category.assoc]
  erw [← reassoc_of% hc, reassoc_of% hf, ← Functor.map_comp, hN, Functor.map_comp]
  rfl

end GoodCoverCoefficientRow

end TopCat

end TauCeti
