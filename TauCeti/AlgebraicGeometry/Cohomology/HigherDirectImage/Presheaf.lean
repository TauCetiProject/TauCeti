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
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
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
(`higherDirectImagePresheafToSheaf_hom_ext`). In degree
zero the presheaf is the underlying presheaf of the ordinary direct image. The
comparison with cohomology is natural in coefficient modules
(`higherDirectImagePresheafToPresheafIso_naturality`) and uses the flasque abelian
resolution underlying an injective resolution of modules. Any such resolution computes
the same comparison (`higherDirectImagePresheafToPresheafIso_eq_of_injectiveResolution`).

On each open `V`, `cohomologyOnToHigherDirectImage` sends a class on `f⁻¹ V` to the
corresponding section of the higher direct image over `V`. This map commutes with coefficient
maps and with restriction to smaller opens. Two maps out of the higher direct image that agree
on all these sections are equal (`cohomologyOnToHigherDirectImage_hom_ext`), and it is enough to
test on a basis of opens (`cohomologyOnToHigherDirectImage_hom_ext_of_isBasis`).

## References

* R. Hartshorne, *Algebraic Geometry*, III, Proposition 8.1.
* [The Stacks Project, Tag 01E4](https://stacks.math.columbia.edu/tag/01E4).
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Functor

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

/-- In degree zero the module cohomology presheaf is the underlying presheaf of
the ordinary pushforward. -/
def higherDirectImagePresheafZeroIso :
    f.higherDirectImagePresheaf 0 ≅
      Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y :=
  letI := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
  (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y).rightDerivedZeroIsoSelf

/-- The inverse presheaf comparison is the canonical map to the zeroth right derived functor. -/
theorem higherDirectImagePresheafZeroIso_inv_app (M : X.Modules) :
    let F := Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y
    letI := F.additive_of_preserves_binary_products
    f.higherDirectImagePresheafZeroIso.inv.app M = F.toRightDerivedZero.app M := by
  dsimp only
  rw [higherDirectImagePresheafZeroIso, Functor.rightDerivedZeroIsoSelf_inv]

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
    (SheafOfModules.presheafPushforwardSheafificationIso f.toRingCatSheafHom ≪≫
      (Functor.leftUnitor _).symm) n ≪≫
    Functor.leftUnitor _

/-- In degree zero, the sheafification comparison sends the canonical derived map
to the canonical derived map on sheaves via the sheafification counit. -/
@[reassoc]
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
    (SheafOfModules.presheafPushforwardSheafificationIso f.toRingCatSheafHom ≪≫
      (Functor.leftUnitor _).symm) M
  let e := SheafOfModules.presheafPushforwardSheafificationIso f.toRingCatSheafHom
  have he : (e ≪≫ (Functor.leftUnitor _).symm).hom.app M = e.hom.app M :=
    Category.comp_id _
  have hε : e.hom.app M =
      (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit.app (P.obj M) :=
    (SheafOfModules.presheafPushforwardSheafificationIso_hom_app f.toRingCatSheafHom M).trans
      (TauCeti.SheafOfModules.sheafificationIso_hom _ _)
  simp only [higherDirectImagePresheafSheafificationIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.leftUnitor_hom_app]
  exact h0.trans (congrArg (· ≫ P.toRightDerivedZero.app M) (he.trans hε))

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
    (h : (f.higherDirectImagePresheafToSheaf n).app M ≫
        (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map α =
      (f.higherDirectImagePresheafToSheaf n).app M ≫
        (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map
          β) :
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
  exact (cancel_epi ((f.higherDirectImagePresheafSheafificationIso n).hom.app M)).mp
    ((adj.homEquiv _ _).injective ((key α).trans (h.trans (key β).symm)))

/-- The comparison on presheaves computed using an injective resolution of the coefficients. -/
private def higherDirectImagePresheafToPresheafIsoOfResolution {M : X.Modules}
    (P : InjectiveResolution M) (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj
        ((f.higherDirectImagePresheaf n).obj M) ≅
      (Opens.map f.base).op ⋙
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheaf n := by
  letI := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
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

/-- A map of coefficient modules gives a commutative square for the comparisons computed
using any injective resolutions of the two modules. -/
private lemma higherDirectImagePresheafToPresheafIsoOfResolution_naturality
    {M N : X.Modules} (φ : M ⟶ N)
    (P : InjectiveResolution M) (Q : InjectiveResolution N) (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
        ((f.higherDirectImagePresheaf n).map φ) ≫
      (higherDirectImagePresheafToPresheafIsoOfResolution f Q n).hom =
    (higherDirectImagePresheafToPresheafIsoOfResolution f P n).hom ≫
      whiskerLeft (Opens.map f.base).op
        ((Sheaf.cohomologyPresheafFunctor _ n).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)) := by
  let := Functor.additive_of_preserves_binary_products
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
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

/-- Forgetting the module structure of the module cohomology presheaf gives the
usual cohomology presheaf `U ↦ Hⁿ(f⁻¹ U, M)`. This comparison respects restriction
in `U`. -/
def higherDirectImagePresheafToPresheafIso (M : X.Modules) (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj
        ((f.higherDirectImagePresheaf n).obj M) ≅
      (Opens.map f.base).op ⋙
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheaf n :=
  higherDirectImagePresheafToPresheafIsoOfResolution f (injectiveResolution M) n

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
        ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)) :=
  -- By definition, both comparisons use the chosen injective resolutions.
  higherDirectImagePresheafToPresheafIsoOfResolution_naturality f φ
    (injectiveResolution M) (injectiveResolution N) n

/-- The comparison `higherDirectImagePresheafToPresheafIso` computed from any injective
resolution `I` of `M`. The homology of `f_* I` as a presheaf of modules, read as a presheaf of
abelian groups, is the homology of the complex `Γ(f⁻¹ -, I)` of presheaves, which is the cohomology
presheaf of `M` on preimages. -/
lemma higherDirectImagePresheafToPresheafIso_eq_of_injectiveResolution {M : X.Modules}
    (I : InjectiveResolution M) (n : ℕ) :
    letI := Functor.additive_of_preserves_binary_products
      (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y)
    f.higherDirectImagePresheafToPresheafIso M n =
      (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).mapIso
          (I.isoRightDerivedObj
            (Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y) n) ≪≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso
          (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj) _ n).symm.app _ ≪≫
        (HomologicalComplex.homologyFunctor _ _ n).mapIso
          ((pushforwardSectionsComplexIso f).app I.cocomplex) ≪≫
        (((whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
          (Opens.map f.base).op).mapHomologicalComplexCompHomologyFunctorIso _ n).app _ ≪≫
        ((whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj (Opens.map f.base).op).mapIso
          (I.cohomologyPresheafIso n) := by
  apply Iso.ext
  let F := f.higherDirectImagePresheaf n ⋙ PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let G : X.Modules ⥤ _ :=
    SheafOfModules.toSheaf X.ringCatSheaf ⋙ Sheaf.cohomologyPresheafFunctor _ n ⋙
      (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj (Opens.map f.base).op
  -- The outer maps in the comparison square are the two presheaf functors on the identity.
  have h : F.map (𝟙 M) ≫ (higherDirectImagePresheafToPresheafIsoOfResolution f I n).hom =
      (f.higherDirectImagePresheafToPresheafIso M n).hom ≫ G.map (𝟙 M) :=
    higherDirectImagePresheafToPresheafIsoOfResolution_naturality f (𝟙 M)
      (injectiveResolution M) I n
  rw [F.map_id, G.map_id, Category.id_comp] at h
  -- The composite in the goal is the definition of the comparison computed from `I`.
  exact (h.trans (Category.comp_id _)).symm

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

/-- The canonical additive map from cohomology on `f⁻¹ V` to sections of the higher direct
image over `V`, induced by sheafification. -/
def cohomologyOnToHigherDirectImage (A : X.Modules) (n : ℕ) (V : Y.Opens) :
    Scheme.Modules.cohomologyOn A n (f ⁻¹ᵁ V) →+ Γ((f.higherDirectImage n).obj A, V) :=
  (((f.higherDirectImagePresheafToSheaf n).app A).app (.op V)).hom.toAddMonoidHom.comp
    ((f.higherDirectImagePresheafToPresheafIso A n).inv.app (.op V)).hom

/-- A class on the inverse image of `V` gives the section obtained by applying the
presheaf comparison followed by the sheafification map. -/
lemma cohomologyOnToHigherDirectImage_apply (A : X.Modules) (n : ℕ) (V : Y.Opens)
    (c : Scheme.Modules.cohomologyOn A n (f ⁻¹ᵁ V)) :
    f.cohomologyOnToHigherDirectImage A n V c =
      ((f.higherDirectImagePresheafToSheaf n).app A).app (.op V)
        ((f.higherDirectImagePresheafToPresheafIso A n).inv.app (.op V) c) :=
  AddMonoidHom.comp_apply _ _ _

/-- The class corresponding to a section of the presheaf `V ↦ Hⁿ(f⁻¹ V, A)` gives the image of
that section under the sheafification map. -/
-- Apply before simp normalizes the cohomology presheaf section type.
@[simp↓]
lemma cohomologyOnToHigherDirectImage_higherDirectImagePresheafToPresheafIso_hom_app
    (A : X.Modules) (n : ℕ) (V : Y.Opens)
    (x : ((f.higherDirectImagePresheaf n).obj A).obj (.op V)) :
    f.cohomologyOnToHigherDirectImage A n V
        ((f.higherDirectImagePresheafToPresheafIso A n).hom.app (.op V) x) =
      ((f.higherDirectImagePresheafToSheaf n).app A).app (.op V) x := by
  rw [cohomologyOnToHigherDirectImage_apply]
  -- A section of the presheaf of modules is a section of its underlying abelian presheaf.
  exact congrArg (((f.higherDirectImagePresheafToSheaf n).app A).app (.op V))
    (Iso.hom_inv_id_app_apply (f.higherDirectImagePresheafToPresheafIso A n) (.op V) x :)

/-- Two maps out of `Rⁿ f_* M` are equal if they agree on the sections that come from cohomology
classes on the preimages of all opens. -/
lemma cohomologyOnToHigherDirectImage_hom_ext {n : ℕ} {M : X.Modules} {S : Y.Modules}
    {α β : (f.higherDirectImage n).obj M ⟶ S}
    (h : ∀ (V : Y.Opens) (c : Scheme.Modules.cohomologyOn M n (f ⁻¹ᵁ V)),
      α.app V (f.cohomologyOnToHigherDirectImage M n V c) =
        β.app V (f.cohomologyOnToHigherDirectImage M n V c)) :
    α = β := by
  apply f.higherDirectImagePresheafToSheaf_hom_ext
  ext V x
  have hx := h V.unop ((f.higherDirectImagePresheafToPresheafIso M n).hom.app V x)
  rw [cohomologyOnToHigherDirectImage_higherDirectImagePresheafToPresheafIso_hom_app] at hx
  -- Restricting scalars along the identity leaves the maps on sections unchanged.
  exact hx

/-- Let the opens `B i` form a basis of the topology of `Y`. Two maps out of `Rⁿ f_* M` are equal
if they agree on the sections that come from cohomology classes on the preimages of the `B i`. -/
lemma cohomologyOnToHigherDirectImage_hom_ext_of_isBasis {ι : Type*} {B : ι → Y.Opens}
    (hB : Opens.IsBasis (Set.range B)) {n : ℕ} {M : X.Modules} {S : Y.Modules}
    {α β : (f.higherDirectImage n).obj M ⟶ S}
    (h : ∀ (i : ι) (c : Scheme.Modules.cohomologyOn M n (f ⁻¹ᵁ B i)),
      α.app (B i) (f.cohomologyOnToHigherDirectImage M n (B i) c) =
        β.app (B i) (f.cohomologyOnToHigherDirectImage M n (B i) c)) :
    α = β := by
  let g := (f.higherDirectImagePresheafToPresheafIso M n).inv ≫
    (PresheafOfModules.toPresheaf _).map ((f.higherDirectImagePresheafToSheaf n).app M)
  -- By definition `g` sends a class `c` to `f.cohomologyOnToHigherDirectImage M n V c`.
  have hg : g ≫ α.mapPresheaf = g ≫ β.mapPresheaf :=
    TopCat.Sheaf.hom_ext _ ⟨S.presheaf, S.isSheaf⟩ hB fun i ↦
      ConcreteCategory.hom_ext _ _ fun c ↦ h i c
  exact f.cohomologyOnToHigherDirectImage_hom_ext fun V c ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hg (.op V)) c

/-- Changing coefficients commutes with sending a class over `f⁻¹ V` to a section of the
higher direct image over `V`. -/
@[simp]
lemma cohomologyOnToHigherDirectImage_cohomologyOnMap {M N : X.Modules} (φ : M ⟶ N)
    (n : ℕ) (V : Y.Opens) (c : Scheme.Modules.cohomologyOn M n (f ⁻¹ᵁ V)) :
    f.cohomologyOnToHigherDirectImage N n V (Scheme.Modules.cohomologyOnMap φ n _ c) =
      ((f.higherDirectImage n).map φ).app V (f.cohomologyOnToHigherDirectImage M n V c) := by
  rw [cohomologyOnToHigherDirectImage_apply, cohomologyOnToHigherDirectImage_apply,
    higherDirectImagePresheafToPresheafIso_inv_app_cohomologyOnMap]
  -- A section of the presheaf of modules is a section of its underlying abelian presheaf.
  exact (f.higherDirectImage_map_app_presheafToSheaf φ n V _).symm

/-- Restricting a class from `f⁻¹ U` to `f⁻¹ V` restricts its section of the higher direct
image from `U` to `V`. -/
@[simp]
lemma cohomologyOnToHigherDirectImage_cohomologyOnRes (M : X.Modules) (n : ℕ)
    {U V : Y.Opens} (hVU : V ≤ U) (c : Scheme.Modules.cohomologyOn M n (f ⁻¹ᵁ U)) :
    f.cohomologyOnToHigherDirectImage M n V
        (Scheme.Modules.cohomologyOnRes M n (f.preimage_mono hVU) c) =
      ((f.higherDirectImage n).obj M).presheaf.map (homOfLE hVU).op
        (f.cohomologyOnToHigherDirectImage M n U c) := by
  rw [cohomologyOnToHigherDirectImage_apply, cohomologyOnToHigherDirectImage_apply]
  -- By definition `cohomologyOnRes` is the restriction map of the cohomology presheaf.
  exact (congrArg _ (NatTrans.naturality_apply
    (f.higherDirectImagePresheafToPresheafIso M n).inv (homOfLE hVU).op c)).trans
      (PresheafOfModules.naturality_apply
        ((f.higherDirectImagePresheafToSheaf n).app M) (homOfLE hVU).op _)

end AlgebraicGeometry.Scheme.Hom
