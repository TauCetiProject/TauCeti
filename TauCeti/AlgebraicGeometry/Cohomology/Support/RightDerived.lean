/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support
public import TauCeti.AlgebraicGeometry.Cohomology.Support.Sheaf
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.GlobalSections
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-!
# Cohomology with supports is the right derived functor of supported sections

Let `X` be a scheme over a commutative ring `R`, `Z` a closed subset of `X` and `M` a sheaf of
`𝒪_X`-modules. The cohomology `H^n_Z(X, M)` of `M` with supports in `Z`
(`Scheme.Modules.cohomologyWithSupport`) is defined as the relative cohomology
`H^n(X, X ∖ Z; M) = Extⁿ(ℤ_{X, X ∖ Z}, M)` of the underlying abelian sheaf. This file identifies it
with the `n`-th right derived functor, computed in `𝒪_X`-modules, of the functor
`Γ_Z(X, -) : 𝒪_X-Mod ⥤ R-Mod` of global sections supported in `Z`
(`Scheme.Modules.sectionsWithSupportBaseFunctor`), the global sections of the subsheaf
`H_Z(M)` of sections supported in `Z`:

`H^n_Z(X, M) ≃+ Rⁿ Γ_Z(X, -)(M)`

(`Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv`; Stacks, Section 20.21 (0A39)),
naturally in `M` (`cohomologyWithSupportRightDerivedAddEquiv_cohomologyWithSupportMap`). In degree
`0` it is the canonical map `Γ_Z(X, M) ⟶ R⁰ Γ_Z(X, -)(M)`
(`cohomologyWithSupportRightDerivedAddEquiv_zero_apply`).

The proof computes both sides from an injective resolution `M ⟶ I` in `𝒪_X`-modules. The right
derived functor is the cohomology of the complex `Γ_Z(X, I)`. The terms of `I` are flasque
(`SheafOfModules.isFlasque_of_injective`), so their underlying abelian sheaves have no relative
cohomology in positive degrees (`CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque`),
and the Ext groups out of `ℤ_{X, X ∖ Z}` are the cohomology of the complex `Hom(ℤ_{X, X ∖ Z}, I)`
(`CochainComplex.extAddEquivHomologyOfResolution`). Morphisms `ℤ_{X, X ∖ Z} ⟶ N` are the global
sections of `N` vanishing on `X ∖ Z` (`TauCeti.CategoryTheory.FreeSheafSections.relativeHomEquiv`),
which are the global sections of `H_Z(N)`, naturally in `N`, so the two complexes agree.

## Main declarations

* `Scheme.Modules.sectionsWithSupportBaseFunctor R Z`: the functor `Γ_Z(X, -)` of global sections
  supported in `Z`, with values in `R`-modules.
* `Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv`: `H^n_Z(X, M) ≃+ Rⁿ Γ_Z(X, -)(M)`.
* `Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv_cohomologyWithSupportMap`: its
  naturality in `M`.
* `Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv_zero_apply`: in degree `0` it is
  `Functor.toRightDerivedZero` on the global sections supported in `Z`.

## References

* [Stacks Project, Section 20.21 (Tag 0A39)](https://stacks.math.columbia.edu/tag/0A39)
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise III.2.3.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (Z : Closeds X)

/-- The functor `Γ_Z(X, -)` of global sections supported in the closed subset `Z`, with values in
modules over the base ring `R`: the global sections over `R` of the subsheaf `H_Z(M)` of sections
supported in `Z` (`Scheme.Modules.supportedSubsheafFunctor`). Its sections are the global sections
of `M` whose restriction to `X ∖ Z` vanishes
(`Scheme.Modules.supportedSubsheafGlobalSectionsLinearEquiv`). -/
abbrev sectionsWithSupportBaseFunctor : X.Modules ⥤ ModuleCat.{u} R :=
  supportedSubsheafFunctor Z ⋙ globalSectionsBaseFunctor R X

/-- The relative free abelian sheaf `ℤ_{X, X ∖ Z}` of the inclusion of the complement of `Z`,
which corepresents global sections supported in `Z`. -/
private abbrev supportedFreeSheaf : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  relativeFreeYonedaSheaf (Opens.grothendieckTopology X) (Z.complInclusion ⊤)

/-- The functor `Hom(ℤ_{X, X ∖ Z}, -)` on abelian sheaves. -/
private abbrev supportedFreeCoyoneda :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  preadditiveCoyoneda.obj (op (supportedFreeSheaf Z))

/-- `Hom(ℤ_{X, X ∖ Z}, -)` is corepresented by `ℤ_{X, X ∖ Z}`. -/
private def supportedFreeCoyonedaCorepresentableBy :
    (supportedFreeCoyoneda Z ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy
      (supportedFreeSheaf Z) :=
  -- `Hom(P, -)` followed by the forgetful functor is `coyoneda.obj (op P)` by definition.
  Functor.CorepresentableBy.coyoneda (op (supportedFreeSheaf Z))

variable {Z}

/-- Morphisms `ℤ_{X, X ∖ Z} ⟶ N` are the global sections of `H_Z(N)`. -/
private def supportedFreeHomAddEquiv (N : X.Modules) :
    (supportedFreeSheaf Z ⟶ (toSheaf X).obj N) ≃+ Γ((supportedSubsheafFunctor Z).obj N, ⊤) :=
  ((freeYonedaSheafSections _).relativeHomEquiv (Z.complInclusion ⊤) ((toSheaf X).obj N)).trans <|
    ({ Equiv.subtypeEquivRight fun s ↦ (N.mem_sectionsWithSupport_iff Z (s := s)).symm with
        map_add' := fun _ _ ↦ rfl } :
      (((toSheaf X).obj N).obj.map (Z.complInclusion ⊤).op).hom.ker ≃+
        N.sectionsWithSupport Z).trans
    (N.supportedSubsheafGlobalSectionsLinearEquiv Z).symm.toAddEquiv

private lemma supportedSubsheafι_app_top_supportedFreeHomAddEquiv (N : X.Modules)
    (g : supportedFreeSheaf Z ⟶ (toSheaf X).obj N) :
    ((supportedSubsheafι Z).app N).app ⊤ (supportedFreeHomAddEquiv N g) =
      ((freeYonedaSheafSections _).relativeHomEquiv (Z.complInclusion ⊤) _ g :
        ((toSheaf X).obj N).obj.obj (op ⊤)) := by
  rw [← coe_supportedSubsheafGlobalSectionsLinearEquiv_apply]
  simp only [supportedFreeHomAddEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  -- `simp` leaves the inverse as the coercion of `LinearEquiv.toAddEquiv`, which
  -- `LinearEquiv.apply_symm_apply` only matches up to unfolding that coercion.
  erw [LinearEquiv.apply_symm_apply]
  -- The remaining equivalence `Equiv.subtypeEquivRight` only changes the membership proof.
  rfl

private lemma supportedFreeHomAddEquiv_comp {N N' : X.Modules} (φ : N ⟶ N')
    (g : supportedFreeSheaf Z ⟶ (toSheaf X).obj N) :
    supportedFreeHomAddEquiv N' (g ≫ (toSheaf X).map φ) =
      ((supportedSubsheafFunctor Z).map φ).app ⊤ (supportedFreeHomAddEquiv N g) := by
  -- The components of `supportedSubsheafι` are the supported kernel inclusions.
  have hinj : Function.Injective (((supportedSubsheafι Z).app N').app ⊤) :=
    Hom.app_injective_of_mono (N'.supportedKernelι _) ⊤
  apply hinj
  have h := congr(($((supportedSubsheafι Z).naturality φ)).app ⊤ (supportedFreeHomAddEquiv N g))
  rw [Hom.comp_app, Hom.comp_app, Functor.id_map, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  rw [h, supportedSubsheafι_app_top_supportedFreeHomAddEquiv,
    supportedSubsheafι_app_top_supportedFreeHomAddEquiv]
  -- `(toSheaf X).map φ` acts on sections as `φ` (`toSheaf_map_hom`, `mapPresheaf_app`).
  exact (freeYonedaSheafSections _).relativeHomEquiv_naturality_right _ g ((toSheaf X).map φ)

variable (Z)

/-- On `𝒪_X`-modules, `Hom(ℤ_{X, X ∖ Z}, -)` is `Γ_Z(X, -)`, naturally. -/
private def supportedFreeCoyonedaIso :
    toSheaf X ⋙ supportedFreeCoyoneda Z ≅
      sectionsWithSupportBaseFunctor R Z ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun N ↦ (supportedFreeHomAddEquiv N).toAddCommGrpIso)
    fun {N N'} φ ↦ by
      ext g
      exact supportedFreeHomAddEquiv_comp φ g

variable {M : X.Modules}

/-- For an injective resolution `M ⟶ I`, the cohomology of `Hom(ℤ_{X, X ∖ Z}, I)` is
`Rⁿ Γ_Z(X, -)(M)`. -/
private def homologyIso (P : InjectiveResolution M) (n : ℕ) :
    (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
        (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).homology n ≅
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj
        (((sectionsWithSupportBaseFunctor R Z).rightDerived n).obj M) :=
  HomologicalComplex.homologyMapIso
      ((NatIso.mapHomologicalComplex (supportedFreeCoyonedaIso R Z) _).app P.cocomplex) n ≪≫
    ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplexCompHomologyFunctorIso
      _ n).app (((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex _).obj P.cocomplex) ≪≫
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapIso
      (P.isoRightDerivedObj (sectionsWithSupportBaseFunctor R Z) n).symm

/-- `homologyIso` is natural in maps of injective resolutions. -/
private lemma homologyMap_comp_homologyIso_hom {N : X.Modules} (φ : M ⟶ N)
    (P : InjectiveResolution M) (Q : InjectiveResolution N) (ψ : P.cocomplex ⟶ Q.cocomplex)
    (hψ : P.ι.f 0 ≫ ψ.f 0 = φ ≫ Q.ι.f 0) (n : ℕ) :
    HomologicalComplex.homologyMap (((supportedFreeCoyoneda Z).mapHomologicalComplex _).map
          (((toSheaf X).mapHomologicalComplex _).map ψ)) n ≫ (homologyIso R Z Q n).hom =
      (homologyIso R Z P n).hom ≫ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (((sectionsWithSupportBaseFunctor R Z).rightDerived n).map φ) := by
  have h₁ := (NatTrans.mapHomologicalComplex (supportedFreeCoyonedaIso R Z).hom _).naturality ψ
  have h₂ := (Functor.mapHomologicalComplexCompHomologyFunctorIso
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) (ComplexShape.up ℕ) n).hom.naturality
      (((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex _).map ψ)
  have h₃ := InjectiveResolution.isoRightDerivedObj_inv_naturality φ P Q ψ hψ
    (sectionsWithSupportBaseFunctor R Z) n
  simp only [homologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.app_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Functor.map_comp, h₃, Functor.map_comp]
  -- The composite functors `toSheaf X ⋙ Hom(ℤ_{X, X ∖ Z}, -)` and `Γ_Z(X, -) ⋙ forget₂` act on
  -- complexes as the successive actions of their factors, by definition.
  erw [← reassoc_of% h₂]
  rw [← HomologicalComplex.homologyMap_comp_assoc]
  erw [h₁]
  rw [HomologicalComplex.homologyMap_comp_assoc]
  rfl

/-- The terms of an injective resolution of an `𝒪_X`-module are flasque, so they have no
cohomology with supports in positive degrees. -/
private lemma subsingleton_ext_supportedFreeSheaf_succ (P : InjectiveResolution M) (j k : ℕ) :
    Subsingleton (Ext (supportedFreeSheaf Z)
      ((((toSheaf X).mapHomologicalComplex _).obj P.cocomplex).X j) (k + 1)) := by
  have : TopCat.Presheaf.IsFlasque ((toSheaf X).obj (P.cocomplex.X j)).obj :=
    (P.cocomplex.X j).isFlasque_of_injective
  exact Sheaf.relativeH'.subsingleton_succ_of_isFlasque ((toSheaf X).obj (P.cocomplex.X j)) _ k

/-- For an injective resolution `M ⟶ I`, `H^n_Z(X, M)` is the cohomology of the complex
`Hom(ℤ_{X, X ∖ Z}, I)`, since the terms of `I` are flasque. -/
private def extAddEquiv (P : InjectiveResolution M) (n : ℕ) :
    M.cohomologyWithSupport Z ⊤ n ≃+
      (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
        (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).homology n :=
  have : Mono ((toSheaf X).map (P.ι.f 0)) := Functor.map_mono _ _
  CochainComplex.extAddEquivHomologyOfResolution ((toSheaf X).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d (toSheaf X) P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact (toSheaf X) P.exact₀)
    (CochainComplex.map_exactAt_succ (toSheaf X) P.cocomplex_exactAt_succ)
    (subsingleton_ext_supportedFreeSheaf_succ Z P) (supportedFreeCoyoneda Z)
    (supportedFreeCoyonedaCorepresentableBy Z) n

/-- `extAddEquiv` is natural in maps of injective resolutions. -/
private lemma extAddEquiv_cohomologyWithSupportMap {N : X.Modules} (φ : M ⟶ N)
    (P : InjectiveResolution M) (Q : InjectiveResolution N) (ψ : P.cocomplex ⟶ Q.cocomplex)
    (hψ : P.ι.f 0 ≫ ψ.f 0 = φ ≫ Q.ι.f 0) {n : ℕ} (x : M.cohomologyWithSupport Z ⊤ n) :
    extAddEquiv Z Q n (cohomologyWithSupportMap Z ⊤ φ n x) =
      HomologicalComplex.homologyMap (((supportedFreeCoyoneda Z).mapHomologicalComplex _).map
          (((toSheaf X).mapHomologicalComplex _).map ψ)) n (extAddEquiv Z P n x) := by
  have : Mono ((toSheaf X).map (P.ι.f 0)) := Functor.map_mono _ _
  have : Mono ((toSheaf X).map (Q.ι.f 0)) := Functor.map_mono _ _
  have hψ' : (toSheaf X).map (P.ι.f 0) ≫ (((toSheaf X).mapHomologicalComplex _).map ψ).f 0 =
      (toSheaf X).map φ ≫ (toSheaf X).map (Q.ι.f 0) := by
    rw [Functor.mapHomologicalComplex_map_f, ← Functor.map_comp, hψ, Functor.map_comp]
  rw [cohomologyWithSupportMap_apply]
  exact CochainComplex.extAddEquivHomologyOfResolution_comp_mk₀ ((toSheaf X).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d (toSheaf X) P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact (toSheaf X) P.exact₀)
    (CochainComplex.map_exactAt_succ (toSheaf X) P.cocomplex_exactAt_succ)
    ((toSheaf X).map (Q.ι.f 0))
    (CochainComplex.map_augmentation_comp_d (toSheaf X) Q.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact (toSheaf X) Q.exact₀)
    (CochainComplex.map_exactAt_succ (toSheaf X) Q.cocomplex_exactAt_succ) hψ'
    (subsingleton_ext_supportedFreeSheaf_succ Z P) (supportedFreeCoyoneda Z)
    (supportedFreeCoyonedaCorepresentableBy Z) (subsingleton_ext_supportedFreeSheaf_succ Z Q) n x

variable (M) in
/-- **Cohomology with supports is the right derived functor of supported sections**: for a scheme
`X` over `R`, a closed subset `Z` and an `𝒪_X`-module `M`, the cohomology `H^n_Z(X, M)` of `M` with
supports in `Z` is the `n`-th right derived functor of `Γ_Z(X, -) : 𝒪_X-Mod ⥤ R-Mod`
(`Scheme.Modules.sectionsWithSupportBaseFunctor`) at `M`. It is natural in `M`
(`Scheme.Modules.cohomologyWithSupportRightDerivedAddEquiv_cohomologyWithSupportMap`). -/
def cohomologyWithSupportRightDerivedAddEquiv (n : ℕ) :
    M.cohomologyWithSupport Z ⊤ n ≃+
      ((sectionsWithSupportBaseFunctor R Z).rightDerived n).obj M :=
  (extAddEquiv Z (injectiveResolution M) n).trans
    (homologyIso R Z (injectiveResolution M) n).addCommGroupIsoToAddEquiv

/-- **Naturality of `cohomologyWithSupportRightDerivedAddEquiv`**: the comparison carries the map
`H^n_Z(X, M) → H^n_Z(X, N)` induced by `φ : M ⟶ N` to the map induced on right derived
functors. -/
theorem cohomologyWithSupportRightDerivedAddEquiv_cohomologyWithSupportMap {N : X.Modules}
    (φ : M ⟶ N) {n : ℕ} (x : M.cohomologyWithSupport Z ⊤ n) :
    N.cohomologyWithSupportRightDerivedAddEquiv R Z n (cohomologyWithSupportMap Z ⊤ φ n x) =
      ((sectionsWithSupportBaseFunctor R Z).rightDerived n).map φ
        (M.cohomologyWithSupportRightDerivedAddEquiv R Z n x) := by
  -- Both comparisons are computed through the chosen injective resolutions of `M` and `N`, which
  -- are related by a lift `ψ` of `φ`.
  let ψ := InjectiveResolution.desc φ (injectiveResolution N) (injectiveResolution M)
  have hψ := InjectiveResolution.desc_commutes_zero φ (injectiveResolution N)
    (injectiveResolution M)
  simp only [cohomologyWithSupportRightDerivedAddEquiv, AddEquiv.trans_apply]
  rw [extAddEquiv_cohomologyWithSupportMap Z φ _ _ ψ hψ]
  exact ConcreteCategory.congr_hom (homologyMap_comp_homologyIso_hom R Z φ _ _ ψ hψ n) _

/-- For an injective resolution `M ⟶ I`, `extAddEquiv` sends the degree-`0` class of
`g : ℤ_{X, X ∖ Z} ⟶ M` to the cohomology class of the cycle `g ≫ ι` of `Hom(ℤ_{X, X ∖ Z}, I)`. -/
private lemma extAddEquiv_mk₀ (P : InjectiveResolution M)
    (g : supportedFreeSheaf Z ⟶ (toSheaf X).obj M)
    (c : (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
      (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).cycles 0)
    (hc : (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
      (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).iCycles 0 c =
        g ≫ (toSheaf X).map (P.ι.f 0)) :
    extAddEquiv Z P 0 (Ext.mk₀ g) = (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
      (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).homologyπ 0 c := by
  have : Mono ((toSheaf X).map (P.ι.f 0)) := Functor.map_mono _ _
  have hf : (g ≫ (toSheaf X).map (P.ι.f 0)) ≫
      (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex).d 0 1 = 0 := by
    rw [Category.assoc,
      CochainComplex.map_augmentation_comp_d (toSheaf X) P.ι_f_zero_comp_complex_d, comp_zero]
  have h := CochainComplex.extAddEquivHomologyOfResolution_extMk ((toSheaf X).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d (toSheaf X) P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact (toSheaf X) P.exact₀)
    (CochainComplex.map_exactAt_succ (toSheaf X) P.cocomplex_exactAt_succ)
    (subsingleton_ext_supportedFreeSheaf_succ Z P) (supportedFreeCoyoneda Z)
    (supportedFreeCoyonedaCorepresentableBy Z) _ hf c hc
  -- In degree `0`, the class of the cocycle `g ≫ ι` is that of its factorization `g` through `ι`.
  have hl : (CochainComplex.map_augmentation_exact (toSheaf X) P.exact₀).lift
      (g ≫ (toSheaf X).map (P.ι.f 0)) hf = g := by
    rw [← cancel_mono ((toSheaf X).map (P.ι.f 0)), ShortComplex.Exact.lift_f]
  rw [CochainComplex.extMk_of_deg_zero, hl] at h
  exact h

/-- For an injective resolution `M ⟶ I`, the cycle `g ≫ ι` of `Hom(ℤ_{X, X ∖ Z}, I)` in degree `0`
corresponds under `supportedFreeCoyonedaIso` to the image of `g`, seen as a global section of
`H_Z(M)`, among the cycles of `Γ_Z(X, I)`. -/
private lemma mapCyclesIso_hom_cyclesMap_supportedFreeCoyonedaIso (P : InjectiveResolution M)
    (g : supportedFreeSheaf Z ⟶ (toSheaf X).obj M)
    (c : (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
      (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).cycles 0)
    (hc : (((supportedFreeCoyoneda Z).mapHomologicalComplex _).obj
      (((toSheaf X).mapHomologicalComplex _).obj P.cocomplex)).iCycles 0 c =
        g ≫ (toSheaf X).map (P.ι.f 0)) :
    (((((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex _).obj P.cocomplex).sc
        0).mapCyclesIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).hom
        (HomologicalComplex.cyclesMap ((NatIso.mapHomologicalComplex
          (supportedFreeCoyonedaIso R Z) _).app P.cocomplex).hom 0 c) =
      P.toRightDerivedZero' (sectionsWithSupportBaseFunctor R Z)
        (supportedFreeHomAddEquiv M g) := by
  set α := ((NatIso.mapHomologicalComplex (supportedFreeCoyonedaIso R Z)
    (ComplexShape.up ℕ)).app P.cocomplex).hom
  set S := (((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj P.cocomplex).sc 0
  apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
  have h₁ := ConcreteCategory.congr_hom
    (S.mapCyclesIso_hom_iCycles (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))
    (HomologicalComplex.cyclesMap α 0 c)
  have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i α 0) c
  have h₃ := ConcreteCategory.congr_hom
    (P.toRightDerivedZero'_comp_iCycles (sectionsWithSupportBaseFunctor R Z))
    (supportedFreeHomAddEquiv M g)
  simp only [ConcreteCategory.comp_apply] at h₁ h₂ h₃
  -- Both sides are compared in degree `0` of `Γ_Z(X, I)`, where `forget₂` does not change the
  -- maps and the component of `α` is `supportedFreeHomAddEquiv`.
  refine h₁.trans (h₂.trans ((congrArg (α.f 0) hc).trans ?_))
  exact (supportedFreeHomAddEquiv_comp (P.ι.f 0) g).trans h₃.symm

/-- In degree `0`, the class of `g : ℤ_{X, X ∖ Z} ⟶ M` corresponds under the comparison to `g`
seen as a global section of `H_Z(M)`, mapped into `R⁰ Γ_Z(X, -)(M)`. -/
private lemma cohomologyWithSupportRightDerivedAddEquiv_mk₀
    (g : supportedFreeSheaf Z ⟶ (toSheaf X).obj M) :
    M.cohomologyWithSupportRightDerivedAddEquiv R Z 0 (Ext.mk₀ g) =
      (sectionsWithSupportBaseFunctor R Z).toRightDerivedZero.app M
        (supportedFreeHomAddEquiv M g) := by
  set P := injectiveResolution M
  set L := ((supportedFreeCoyoneda Z).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (((toSheaf X).mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex)
  -- The cocycle `g ≫ ι` of `Hom(ℤ_{X, X ∖ Z}, I)` is a cycle `c` of `L`.
  have hd : (supportedFreeCoyoneda Z).map
      ((((toSheaf X).mapHomologicalComplex _).obj P.cocomplex).d 0 ((ComplexShape.up ℕ).next 0))
      (g ≫ (toSheaf X).map (P.ι.f 0)) = 0 := by
    rw [CochainComplex.next]
    exact (Category.assoc _ _ _).trans <| (congrArg (g ≫ ·)
      (CochainComplex.map_augmentation_comp_d (toSheaf X) P.ι_f_zero_comp_complex_d)).trans
        comp_zero
  obtain ⟨c, hc⟩ : ∃ c : L.cycles 0, L.iCycles 0 c = g ≫ (toSheaf X).map (P.ι.f 0) :=
    ⟨((L.sc 0).abCyclesIso.inv ⟨g ≫ (toSheaf X).map (P.ι.f 0), AddMonoidHom.mem_ker.2 hd⟩),
      ShortComplex.abCyclesIso_inv_apply_iCycles _ _⟩
  set α := ((NatIso.mapHomologicalComplex (supportedFreeCoyonedaIso R Z)
    (ComplexShape.up ℕ)).app P.cocomplex).hom
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality α 0) c
  have h₂ := Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app_apply
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) (ComplexShape.up ℕ) 0
    (((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex _).obj P.cocomplex)
    (HomologicalComplex.cyclesMap α 0 c)
  simp only [ConcreteCategory.comp_apply] at h₁
  rw [cohomologyWithSupportRightDerivedAddEquiv, AddEquiv.trans_apply, extAddEquiv_mk₀ Z P g c hc,
    P.toRightDerivedZero_eq]
  -- `homologyIso` is the composite of the map induced by `supportedFreeCoyonedaIso`,
  -- `mapHomologicalComplexCompHomologyFunctorIso` and `isoRightDerivedObj`.
  refine (congrArg ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
      (P.isoRightDerivedObj (sectionsWithSupportBaseFunctor R Z) 0).inv)
    ((congrArg ((Functor.mapHomologicalComplexCompHomologyFunctorIso
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) (ComplexShape.up ℕ) 0).hom.app
        (((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex _).obj P.cocomplex))
      h₁).trans h₂)).trans ?_
  -- `isoHomologyπ₀` is the class map in degree `0`, and `forget₂` does not change the maps.
  exact congrArg (fun z ↦ (P.isoRightDerivedObj (sectionsWithSupportBaseFunctor R Z) 0).inv
    ((((sectionsWithSupportBaseFunctor R Z).mapHomologicalComplex _).obj P.cocomplex).homologyπ 0
      z)) (mapCyclesIso_hom_cyclesMap_supportedFreeCoyonedaIso R Z P g c hc)

/-- **`cohomologyWithSupportRightDerivedAddEquiv` in degree `0`**: a class `x ∈ H⁰_Z(X, M)` is
sent to the image under the canonical map `Γ_Z(X, M) ⟶ R⁰ Γ_Z(X, -)(M)`
(`Functor.toRightDerivedZero`) of the global section supported in `Z` that corresponds to `x`
(`Scheme.Modules.cohomologyWithSupportZeroLinearEquiv`), seen as a global section of `H_Z(M)`
(`Scheme.Modules.supportedSubsheafGlobalSectionsLinearEquiv`). -/
theorem cohomologyWithSupportRightDerivedAddEquiv_zero_apply (x : M.cohomologyWithSupport Z ⊤ 0) :
    M.cohomologyWithSupportRightDerivedAddEquiv R Z 0 x =
      (sectionsWithSupportBaseFunctor R Z).toRightDerivedZero.app M
        ((M.supportedSubsheafGlobalSectionsLinearEquiv Z).symm
          (M.cohomologyWithSupportZeroLinearEquiv Z x)) := by
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [Ext.addEquiv₀_symm_apply, cohomologyWithSupportRightDerivedAddEquiv_mk₀]
  congr 1
  refine (LinearEquiv.eq_symm_apply (M.supportedSubsheafGlobalSectionsLinearEquiv Z)).2 ?_
  ext1
  rw [coe_supportedSubsheafGlobalSectionsLinearEquiv_apply,
    supportedSubsheafι_app_top_supportedFreeHomAddEquiv,
    coe_cohomologyWithSupportZeroLinearEquiv_apply, Sheaf.coe_supportedHZeroEquiv_apply,
    FreeSheafSections.coe_relativeHomEquiv_apply,
    FreeSheafSections.coe_relativeExtZeroEquiv_apply,
    ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Modules
