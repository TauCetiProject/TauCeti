/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.InjectiveResolution
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.HomologicalComplex
import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic

/-!
# The module presheaf of higher direct images

For a scheme morphism `f : X ⟶ Y`, deriving pushforward with values in presheaves of
`𝒪_Y`-modules gives a presheaf whose underlying abelian presheaf is
`U ↦ Hⁿ(f⁻¹ U, M)`. Its sheafification is `Rⁿ f_* M`, as a sheaf of modules.
Thus both the scalar actions and the restriction maps can be retained when computing
higher direct images from cohomology on inverse images of opens. In particular, this
provides the module-valued comparison needed to apply localization criteria for
quasi-coherence.

The comparison with sheafification is natural in the coefficient module, and so is the
resulting map from the presheaf to `Rⁿ f_* M` (`higherDirectImagePresheafToSheaf`); maps out of
`Rⁿ f_* M` are determined by their restrictions along it
(`higherDirectImagePresheafToSheaf_hom_ext`). See `HigherDirectImage/Zero.lean` for the
comparison with the ordinary direct image in degree zero. The comparison with cohomology
is natural in coefficient modules
(`higherDirectImagePresheafToPresheafIso_naturality`) and uses the flasque abelian
resolution underlying an injective resolution of modules.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Proposition 8.1.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Functor Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The presheaf of `𝒪_Y`-modules `U ↦ Hⁿ(f⁻¹ U, M)`, constructed by deriving
pushforward with values in presheaves of modules. Its restriction maps are semilinear
along restriction of functions on `Y`. -/
abbrev higherDirectImagePresheaf (n : ℕ) :
    X.Modules ⥤ Y.PresheafOfModules :=
  letI := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
  (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y).rightDerived n

private def pushforwardToPresheafSheafificationIso :
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y) ⋙
      PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj) ≅
      (𝟭 X.Modules) ⋙ Scheme.Modules.pushforward f :=
  let ε := asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ε ≪≫
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

private lemma pushforwardToPresheafSheafificationIso_hom_app (M : X.Modules) :
    (pushforwardToPresheafSheafificationIso f).hom.app M =
      (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit.app
        ((Scheme.Modules.pushforward f).obj M) := by
  let P := Scheme.Modules.pushforward f
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let ε := asIso adj.counit
  have hW : (P.isoWhiskerLeft ε).hom.app M = adj.counit.app (P.obj M) :=
    congrArg (fun t ↦ t.app M) (Functor.isoWhiskerLeft_hom P ε)
  dsimp only [pushforwardToPresheafSheafificationIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.rightUnitor_hom_app, Iso.symm_hom,
    Functor.leftUnitor_inv_app]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans hW)

/-- Sheafifying the module cohomology presheaf recovers the higher direct image,
naturally in the coefficient module, including its `𝒪_Y`-module structure. -/
def higherDirectImagePresheafSheafificationIso (n : ℕ) :
    let a : Y.PresheafOfModules ⥤ Y.Modules :=
      PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
    f.higherDirectImagePresheaf n ⋙ a ≅ f.higherDirectImage n := by
  letI := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
  let a : Y.PresheafOfModules ⥤ Y.Modules :=
    PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  letI : a.Additive :=
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).additive_of_preserves_binary_products
  letI : a.PreservesHomology := inferInstanceAs
    ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).PreservesHomology)
  exact Functor.rightDerivedCompIso
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y) a
    (𝟭 X.Modules) (Scheme.Modules.pushforward f)
    (pushforwardToPresheafSheafificationIso f) n ≪≫
    Functor.leftUnitor _

/-- In degree zero, the sheafification comparison sends the canonical derived map
to the canonical derived map on sheaves via the sheafification counit. -/
theorem map_toRightDerivedZero_comp_higherDirectImagePresheafSheafificationIso_hom (M : X.Modules) :
    let P := Scheme.Modules.pushforward f
    let F := P ⋙ Scheme.Modules.toPresheafOfModules Y
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
    let a : Y.PresheafOfModules ⥤ Y.Modules :=
      PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
    let : P.Additive := P.additive_of_preserves_binary_products
    let : F.Additive := F.additive_of_preserves_binary_products
    a.map (F.toRightDerivedZero.app M) ≫
      (f.higherDirectImagePresheafSheafificationIso 0).hom.app M =
        adj.counit.app (P.obj M) ≫ P.toRightDerivedZero.app M := by
  dsimp only
  let P := Scheme.Modules.pushforward f
  let F := P ⋙ Scheme.Modules.toPresheafOfModules Y
  let a : Y.PresheafOfModules ⥤ Y.Modules :=
    PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  let : P.Additive := P.additive_of_preserves_binary_products
  let : F.Additive := F.additive_of_preserves_binary_products
  let : a.Additive :=
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).additive_of_preserves_binary_products
  let : a.PreservesHomology := inferInstanceAs
    ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).PreservesHomology)
  have h0 := F.map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app a (𝟭 X.Modules) P
    (pushforwardToPresheafSheafificationIso f) M
  simp only [higherDirectImagePresheafSheafificationIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.leftUnitor_hom_app]
  exact h0.trans (congrArg (· ≫ P.toRightDerivedZero.app M)
    (pushforwardToPresheafSheafificationIso_hom_app f M))

/-- The map from the presheaf of modules `V ↦ Hⁿ(f⁻¹ V, M)` to its sheafification `Rⁿ f_* M`,
natural in `M`. -/
def higherDirectImagePresheafToSheaf (n : ℕ) :
    f.higherDirectImagePresheaf n ⟶ f.higherDirectImage n ⋙
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)) :=
  whiskerLeft (f.higherDirectImagePresheaf n)
      (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit ≫
    whiskerRight (f.higherDirectImagePresheafSheafificationIso n).hom
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj))

/-- The map from `V ↦ Hⁿ(f⁻¹ V, M)` to `Rⁿ f_* M` is the sheafification unit followed by the
identification of the sheafification with `Rⁿ f_* M`. -/
lemma higherDirectImagePresheafToSheaf_app (n : ℕ) (M : X.Modules) :
    (f.higherDirectImagePresheafToSheaf n).app M =
      (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app _ ≫
        (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map
          ((f.higherDirectImagePresheafSheafificationIso n).hom.app M) :=
  (rfl)

/-- After forgetting the module structure, the map from the cohomology presheaf to the
higher direct image becomes an isomorphism under sheafification. -/
theorem higherDirectImagePresheafToSheaf_mem_W (q : ℕ) (M : X.Modules) :
    (Opens.grothendieckTopology Y).W
      ((PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
        ((f.higherDirectImagePresheafToSheaf q).app M)) := by
  rw [f.higherDirectImagePresheafToSheaf_app, Functor.map_comp,
    PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  refine (Opens.grothendieckTopology Y).W.comp_mem _ _
    ((Opens.grothendieckTopology Y).W_toSheafify _) ?_
  let F := SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  let G := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let a := presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
  let e := (F ⋙ G ⋙ a).mapIso ((f.higherDirectImagePresheafSheafificationIso q).app M)
  exact ((Opens.grothendieckTopology Y).W_iff _).mpr (inferInstance : IsIso e.hom)

/-- Maps out of `Rⁿ f_* M` are determined by their restrictions to the presheaf
`V ↦ Hⁿ(f⁻¹ V, M)` along `higherDirectImagePresheafToSheaf`. -/
lemma higherDirectImagePresheafToSheaf_hom_ext {n : ℕ} {M : X.Modules} {S : Y.Modules}
    {α β : (f.higherDirectImage n).obj M ⟶ S}
    (h : ∀ (U : Y.Opens) (s : ((f.higherDirectImagePresheaf n).obj M).obj (.op U)),
      α.app U (((f.higherDirectImagePresheafToSheaf n).app M).app (.op U) s) =
        β.app U (((f.higherDirectImagePresheafToSheaf n).app M).app (.op U) s)) :
    α = β := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  -- Transposing `e ≫ γ` along the sheafification adjunction gives the restriction of `γ`.
  -- Chain with `Eq.trans`: it identifies `Y.Modules` with `SheafOfModules Y.ringCatSheaf` in the
  -- objects, which `rw` does not.
  have key (γ : (f.higherDirectImage n).obj M ⟶ S) :
      adj.homEquiv _ _ ((f.higherDirectImagePresheafSheafificationIso n).hom.app M ≫ γ) =
        (f.higherDirectImagePresheafToSheaf n).app M ≫
          (SheafOfModules.forget _ ⋙
            PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map γ :=
    (adj.homEquiv_unit _ _ _).trans ((congrArg _ (Functor.map_comp _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (f.higherDirectImagePresheafToSheaf_app n M).symm)))
  apply (cancel_epi ((f.higherDirectImagePresheafSheafificationIso n).hom.app M)).mp
  apply (adj.homEquiv _ _).injective
  refine (key α).trans (Eq.trans ?_ (key β).symm)
  ext ⟨U⟩ s
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  exact h U s

/-- Forgetting the module structure of the module cohomology presheaf gives the
usual cohomology presheaf `U ↦ Hⁿ(f⁻¹ U, M)`. This comparison respects restriction
in `U`. -/
def higherDirectImagePresheafToPresheafIso (M : X.Modules) (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj
        ((f.higherDirectImagePresheaf n).obj M) ≅
      (Opens.map f.base).op ⋙
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheaf n := by
  letI := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
  let P := injectiveResolution M
  let t := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let W := (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
    (Opens.map f.base).op
  exact t.mapIso (P.isoRightDerivedObj
      (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y) n) ≪≫
    (t.mapHomologicalComplexCompHomologyFunctorIso _ n).symm.app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((pushforwardSectionsComplexIso f).app P.cocomplex) ≪≫
    (W.mapHomologicalComplexCompHomologyFunctorIso _ n).app _ ≪≫
    W.mapIso (P.cohomologyPresheafIso n)

/-- The comparison of the higher direct image presheaf with cohomology on inverse
images of opens is natural in the coefficient sheaf. -/
@[reassoc]
lemma higherDirectImagePresheafToPresheafIso_naturality {M N : X.Modules} (φ : M ⟶ N)
    (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
        ((f.higherDirectImagePresheaf n).map φ) ≫
      (f.higherDirectImagePresheafToPresheafIso N n).hom =
    (f.higherDirectImagePresheafToPresheafIso M n).hom ≫
      whiskerLeft (Opens.map f.base).op
        ((Sheaf.cohomologyPresheafFunctor _ n).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)) := by
  let := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
  let P := injectiveResolution M
  let Q := injectiveResolution N
  let ψ := InjectiveResolution.desc φ Q P
  let F := Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y
  let t := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let W := (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
    (Opens.map f.base).op
  have h₁ := congrArg t.map (InjectiveResolution.isoRightDerivedObj_hom_naturality
    φ P Q ψ (InjectiveResolution.desc_commutes_zero φ Q P) F n)
  have h₂ := (t.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.naturality
    ((F.mapHomologicalComplex _).map ψ)
  have h₃ := congrArg (HomologicalComplex.homologyFunctor _ _ n).map
    ((pushforwardSectionsComplexIso f).hom.naturality ψ)
  have h₄ := (W.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.naturality
    (((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).map
      (((toSheaf X).mapHomologicalComplex _).map ψ))
  have h₅ := congrArg W.map (InjectiveResolution.cohomologyPresheafIso_naturality P Q φ ψ
    (InjectiveResolution.desc_commutes_zero φ Q P) n)
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₃ h₄ h₅
  -- Compose the five naturality squares without unfolding their objectwise isomorphisms.
  exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp
    ((CommSq.mk h₃).vert_comp ((CommSq.mk h₄).vert_comp (CommSq.mk h₅))))).w

/-- The comparison `higherDirectImagePresheafToPresheafIso` computed from the chosen injective
resolution `P` of `M`: the homology of `f_* P` as a presheaf of modules, read as a presheaf of
abelian groups, is the homology of the complex `Γ(f⁻¹ -, P)` of presheaves, which is the cohomology
presheaf of `M` on preimages. -/
lemma higherDirectImagePresheafToPresheafIso_def (M : X.Modules) (n : ℕ) :
    letI := Functor.additive_of_preserves_binary_products
      (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
    f.higherDirectImagePresheafToPresheafIso M n =
      (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).mapIso
          ((injectiveResolution M).isoRightDerivedObj
            (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y) n) ≪≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso
          (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj) _ n).symm.app _ ≪≫
        (HomologicalComplex.homologyFunctor _ _ n).mapIso
          ((pushforwardSectionsComplexIso f).app (injectiveResolution M).cocomplex) ≪≫
        (((whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
          (Opens.map f.base).op).mapHomologicalComplexCompHomologyFunctorIso _ n).app _ ≪≫
        ((whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj (Opens.map f.base).op).mapIso
          ((injectiveResolution M).cohomologyPresheafIso n) :=
  (rfl)

/-- The complex `f_* P` of presheaves of modules on `Y`, for the chosen injective resolution `P` of
`M`, whose homology is the presheaf `V ↦ Hⁿ(f⁻¹ V, M)`. -/
private abbrev modComplex (M : X.Modules) : CochainComplex Y.PresheafOfModules ℕ :=
  ((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex _).obj
    (injectiveResolution M).cocomplex

/-- The complex of abelian presheaves underlying the chosen injective resolution of `M`. -/
private abbrev abComplex (M : X.Modules) : CochainComplex (X.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
  ((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (((toSheaf X).mapHomologicalComplex _).obj (injectiveResolution M).cocomplex)

/-- Precomposition with taking preimages under `f`. -/
private abbrev preimageWhisker :
    (X.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Y.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj (Opens.map f.base).op

/-- The cycles of `f_* P`, without their scalars, are the cycles of `P` on preimages. -/
private abbrev cyclesComparison (M : X.Modules) (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj ((modComplex f M).cycles n) ⟶
      (preimageWhisker f).obj ((abComplex M).cycles n) :=
  (((modComplex f M).sc n).mapCyclesIso (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj)).inv ≫
    HomologicalComplex.cyclesMap
      ((pushforwardSectionsComplexIso f).hom.app (injectiveResolution M).cocomplex) n ≫
    (((abComplex M).sc n).mapCyclesIso (preimageWhisker f)).hom

/-- On homology classes, the comparison with cohomology is the class of the corresponding cycle of
the resolution. -/
private lemma homologyπ_comp_higherDirectImagePresheafToPresheafIso_hom (M : X.Modules) (n : ℕ) :
    letI := Functor.additive_of_preserves_binary_products
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y)
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map ((modComplex f M).homologyπ n) ≫
      (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
        ((injectiveResolution M).isoRightDerivedObj
          (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y) n).inv ≫
      (f.higherDirectImagePresheafToPresheafIso M n).hom =
    cyclesComparison f M n ≫ (preimageWhisker f).map
      ((abComplex M).homologyπ n ≫ ((injectiveResolution M).cohomologyPresheafIso n).hom) := by
  let := Functor.additive_of_preserves_binary_products
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y)
  let t := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let Kmod := modComplex f M
  let W := preimageWhisker f
  have hG : t.map ((injectiveResolution M).isoRightDerivedObj
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y) n).inv ≫
      (f.higherDirectImagePresheafToPresheafIso M n).hom =
      (t.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app Kmod ≫
      (HomologicalComplex.homologyFunctor _ _ n).map
        ((pushforwardSectionsComplexIso f).hom.app (injectiveResolution M).cocomplex) ≫
      (W.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _ ≫
      W.map ((injectiveResolution M).cohomologyPresheafIso n).hom := by
    rw [higherDirectImagePresheafToPresheafIso_def]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    exact (congrArg (· ≫ _) (t.map_id _)).trans (Category.id_comp _)
  rw [hG, t.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc]
  -- `pushforwardSectionsComplexIso` relates `t` applied to `f_* P` and `W` applied to `P` only up
  -- to unfolding `mapHomologicalComplex`, so the naturality rewrites need `erw`; the final `rfl`
  -- unfolds the abbreviation `cyclesComparison`.
  erw [HomologicalComplex.homologyπ_naturality_assoc,
    W.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app_assoc]
  rw [Functor.map_comp]
  rfl

/-- On cycles, the comparison of cycles followed by the inclusion of cycles of `P` is the inclusion
of cycles of `f_* P`. -/
private lemma cyclesComparison_comp_iCycles (M : X.Modules) (n : ℕ) :
    cyclesComparison f M n ≫ (preimageWhisker f).map ((abComplex M).iCycles n) =
      (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map ((modComplex f M).iCycles n) := by
  let t := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let Kmod := modComplex f M
  let Kab := abComplex M
  let W := preimageWhisker f
  have b2 : HomologicalComplex.cyclesMap
        ((pushforwardSectionsComplexIso f).hom.app (injectiveResolution M).cocomplex) n ≫
        ((W.mapHomologicalComplex _).obj Kab).iCycles n =
      ((t.mapHomologicalComplex _).obj Kmod).iCycles n :=
    (HomologicalComplex.cyclesMap_i _ n).trans
      ((congrArg (_ ≫ ·) (pushforwardSectionsComplexIso_hom_app_f f _ n)).trans
        (Category.comp_id _))
  -- Reassociate and apply `mapCyclesIso_hom_comp_map_iCycles`, `b2` and
  -- `mapCyclesIso_inv_comp_iCycles`. The objects between
  -- the factors agree only up to unfolding `mapHomologicalComplex` (the cycles of `t` applied to
  -- `f_* P` versus `W` applied to `P`), so `rw [Category.assoc]` fails with a motive type error and
  -- the chain is built by hand.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (W.mapCyclesIso_hom_comp_map_iCycles _ n Kab)))).trans ?_)
  exact (congrArg (((Kmod.sc n).mapCyclesIso t).inv ≫ ·) b2).trans
    (t.mapCyclesIso_inv_comp_iCycles _ n Kmod)

/-- **Classes of cycles.** Let `P` be the injective resolution of `M` used to construct the presheaf
`V ↦ Hⁿ(f⁻¹ V, M)`, so that its sections over `V` are the homology of the complex `Γ(f⁻¹ V, P)`.
The comparison with cohomology sends the homology class of a cycle `s ∈ Γ(f⁻¹ V, Pⁿ)` to the class
of `s` in `Hⁿ(f⁻¹ V, M)` (`CategoryTheory.Sheaf.H'.resolutionClass`). -/
lemma higherDirectImagePresheafToPresheafIso_hom_app_homologyπ (M : X.Modules) (n : ℕ)
    (V : Y.Opens)
    (z : ((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
        _).obj (injectiveResolution M).cocomplex).cycles n).obj (.op V)) :
    letI := Functor.additive_of_preserves_binary_products
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y)
    (f.higherDirectImagePresheafToPresheafIso M n).hom.app (.op V)
        (((injectiveResolution M).isoRightDerivedObj
          (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y) n).inv.app (.op V)
          (((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
            _).obj (injectiveResolution M).cocomplex).homologyπ n).app (.op V) z)) =
      CategoryTheory.Sheaf.H'.resolutionClass
        (K := ((toSheaf X).mapHomologicalComplex _).obj (injectiveResolution M).cocomplex)
        ((toSheaf X).map ((injectiveResolution M).ι.f 0))
        (CochainComplex.map_augmentation_comp_d (toSheaf X)
          (injectiveResolution M).ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact (toSheaf X) (injectiveResolution M).exact₀)
        (CochainComplex.map_exactAt_succ (toSheaf X) (injectiveResolution M).cocomplex_exactAt_succ)
        (f ⁻¹ᵁ V)
        (((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
          _).obj (injectiveResolution M).cocomplex).iCycles n).app (.op V) z) (by
          have h := ConcreteCategory.congr_hom
            (congrArg (fun φ ↦ PresheafOfModules.Hom.app φ (.op V))
            ((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
              _).obj (injectiveResolution M).cocomplex).iCycles_d n (n + 1))) z
          exact h) := by
  have e1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (homologyπ_comp_higherDirectImagePresheafToPresheafIso_hom f M n) (op V)) z
  have e2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cyclesComparison_comp_iCycles f M n) (op V)) z
  simp only [NatTrans.comp_app] at e1 e2
  -- The middle `rfl` only splits the composite `W.map (homologyπ ≫ cohomologyPresheafIso.hom)`
  -- evaluated at `op V`, which is evaluation at `op (f ⁻¹ᵁ V)`, into its two factors.
  refine e1.trans (Eq.trans (b := ((injectiveResolution M).cohomologyPresheafIso n).hom.app
    (op (f ⁻¹ᵁ V)) (((abComplex M).homologyπ n).app (op (f ⁻¹ᵁ V))
      ((cyclesComparison f M n).app (op V) z))) rfl ?_)
  rw [(injectiveResolution M).cohomologyPresheafIso_hom_app_homologyπ_apply]
  congr 1

/-- The identification of `V ↦ Hⁿ(f⁻¹ V, M)` with cohomology is natural in `M`, on elements. -/
lemma higherDirectImagePresheafToPresheafIso_hom_app_map {M N : X.Modules} (φ : M ⟶ N)
    (n : ℕ) (V : Y.Opens) (x : ((f.higherDirectImagePresheaf n).obj M).obj (.op V)) :
    (f.higherDirectImagePresheafToPresheafIso N n).hom.app (.op V)
        (((f.higherDirectImagePresheaf n).map φ).app (.op V) x) =
      Scheme.Modules.cohomologyOnMap φ n (f ⁻¹ᵁ V)
        ((f.higherDirectImagePresheafToPresheafIso M n).hom.app (.op V) x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.higherDirectImagePresheafToPresheafIso_naturality φ n) (.op V)) x

/-- The inverse identification of cohomology with `V ↦ Hⁿ(f⁻¹ V, M)` is natural in `M`, on
elements. -/
lemma higherDirectImagePresheafToPresheafIso_inv_app_cohomologyOnMap {M N : X.Modules}
    (φ : M ⟶ N) (n : ℕ) (V : Y.Opens) (x : Scheme.Modules.cohomologyOn M n (f ⁻¹ᵁ V)) :
    (f.higherDirectImagePresheafToPresheafIso N n).inv.app (.op V)
        (Scheme.Modules.cohomologyOnMap φ n _ x) =
      ((f.higherDirectImagePresheaf n).map φ).app (.op V)
        ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (.op V) x) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((f.higherDirectImagePresheafToPresheafIso N n).hom.app (.op V))).injective
  have h₁ := f.higherDirectImagePresheafToPresheafIso_hom_app_map φ n V
    ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (.op V) x)
  simp only [Iso.inv_hom_id_app_apply] at h₁ ⊢
  exact h₁.symm

/-- Sheafifying a cohomology class commutes with changing its coefficients. -/
lemma higherDirectImage_map_app_presheafToSheaf {M N : X.Modules}
    (a : M ⟶ N) (q : ℕ) (U : Y.Opens)
    (x : ((f.higherDirectImagePresheaf q).obj M).obj (.op U)) :
    ((f.higherDirectImage q).map a).app U
      (((f.higherDirectImagePresheafToSheaf q).app M).app (.op U) x) =
      ((f.higherDirectImagePresheafToSheaf q).app N).app (.op U)
        (((f.higherDirectImagePresheaf q).map a).app (.op U) x) :=
  (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app (.op U))
    ((f.higherDirectImagePresheafToSheaf q).naturality a)) x).symm

end AlgebraicGeometry.Scheme.Hom
