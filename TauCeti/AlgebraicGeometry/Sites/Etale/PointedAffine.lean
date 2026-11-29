/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.RingTheory.StrictHenselization.Algebra

import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Affine pointed neighbourhoods of an étale geometric point

Taking spectra identifies pointed étale algebras with an initial subcategory of the geometric
neighbourhood category of a point on an affine scheme. Thus the algebraic neighbourhood diagram
used for strict henselization also computes the geometric stalk. Its spectrum is the inverse
limit of the pointed affine neighbourhoods, and base change gives the corresponding limit
over the source of a morphism.

## Main declarations

* TauCeti.StrictHenselization.neighbourhoodSpec gives the initial functor.
* TauCeti.StrictHenselization.neighbourhoodLimitConeIsLimit identifies the geometric limit.
* TauCeti.StrictHenselization.pushforwardNeighbourhoodColimitIso computes direct-image stalks
  from the affine neighbourhoods.

## References

* [Stacks Project, Lemma 59.33.1](https://stacks.math.columbia.edu/tag/04HX)
* [Stacks Project, Section 59.53](https://stacks.math.columbia.edu/tag/03Q7)
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace TauCeti.StrictHenselization

universe u

variable (R Ω : Type u) [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

private abbrev geometricPoint := Scheme.pointSmallEtale (Spec.algebraMap R Ω)

private def neighbourhoodSpecObj (B : Neighbourhood R Ω) :
    (geometricPoint R Ω).fiber.Elements :=
  Functor.elementsMk _ (Scheme.Etale.mk (Spec.algebraMap R B.obj.left))
    (Over.homMk (Spec.map (CommRingCat.ofHom B.point.toRingHom)) (by
      -- The structure map of `Etale.mk` is the spectrum of the algebra map.
      change Spec.map (CommRingCat.ofHom B.point.toRingHom) ≫ Spec.algebraMap R B.obj.left =
        Spec.algebraMap R Ω
      simp only [Spec.algebraMap, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext B.point.commutes))))

private def neighbourhoodSpecMap {B C : (Neighbourhood R Ω)ᵒᵖ} (f : B ⟶ C) :
    neighbourhoodSpecObj R Ω B.unop ⟶ neighbourhoodSpecObj R Ω C.unop := by
  let φ := f.unop.hom.left.hom
  let g := (etaleSpecAlgebraMapHomEquiv R B.unop.obj.left C.unop.obj.left).symm φ
  refine Functor.Elements.homMk g ?_
  apply Over.OverMorphism.ext
  -- The fibre action of the point postcomposes its over-morphism with the étale map.
  change Spec.map (CommRingCat.ofHom B.unop.point.toRingHom) ≫ g.left =
    Spec.map (CommRingCat.ofHom C.unop.point.toRingHom)
  rw [etaleSpecAlgebraMapHomEquiv_symm_apply_left]
  exact (Spec.map_comp (CommRingCat.ofHom φ.toRingHom)
    (CommRingCat.ofHom B.unop.point.toRingHom)).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
        (Neighbourhood.point_hom_apply f.unop))))

private lemma neighbourhoodSpecMap_left {B C : (Neighbourhood R Ω)ᵒᵖ} (f : B ⟶ C) :
    (neighbourhoodSpecMap R Ω f).hom.left =
      Spec.map (CommRingCat.ofHom f.unop.hom.left.hom.toRingHom) :=
  etaleSpecAlgebraMapHomEquiv_symm_apply_left _ _ _ _

/-- Taking spectra sends a pointed étale algebra to a geometric étale neighbourhood. -/
def neighbourhoodSpec : (Neighbourhood R Ω)ᵒᵖ ⥤
    (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber.Elements where
  obj B := neighbourhoodSpecObj R Ω B.unop
  map f := neighbourhoodSpecMap R Ω f
  map_id B := by
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    rw [neighbourhoodSpecMap_left]
    exact Spec.map_id _
  map_comp f g := by
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    -- Composition in the category of elements and then in the étale over-category
    -- composes the underlying scheme morphisms.
    change (neighbourhoodSpecMap R Ω (f ≫ g)).hom.left =
      (neighbourhoodSpecMap R Ω f).hom.left ≫ (neighbourhoodSpecMap R Ω g).hom.left
    rw [neighbourhoodSpecMap_left, neighbourhoodSpecMap_left, neighbourhoodSpecMap_left]
    exact Spec.map_comp (CommRingCat.ofHom g.unop.hom.left.hom.toRingHom)
      (CommRingCat.ofHom f.unop.hom.left.hom.toRingHom)

private theorem neighbourhoodSpec_map_left_eq {B C : (Neighbourhood R Ω)ᵒᵖ} (f : B ⟶ C) :
    ((neighbourhoodSpec R Ω).map f).hom.left =
      Spec.map (CommRingCat.ofHom f.unop.hom.left.hom.toRingHom) :=
  neighbourhoodSpecMap_left R Ω f

/-- A pointed algebra gives the corresponding étale spectrum morphism. -/
theorem neighbourhoodSpec_obj_obj (B : Neighbourhood R Ω) :
    ((neighbourhoodSpec R Ω).obj (op B)).obj =
      Scheme.Etale.mk (Spec.algebraMap R B.obj.left) :=
  (rfl)

/-- After identifying the affine étale object, its supplied geometric point is the
spectrum of the algebra pointing. -/
@[simp↓]
theorem neighbourhoodSpec_obj_val_left (B : Neighbourhood R Ω) :
    ((neighbourhoodSpec R Ω).obj (op B)).val.left ≫
        eqToHom (congrArg (fun U : (Spec (.of R)).Etale ↦ U.left)
          (neighbourhoodSpec_obj_obj R Ω B)) =
      Spec.map (CommRingCat.ofHom B.point.toRingHom) :=
  Category.comp_id _

/-- A pointed refinement acts by the spectrum map on underlying schemes. -/
theorem neighbourhoodSpec_map_left {B C : (Neighbourhood R Ω)ᵒᵖ} (f : B ⟶ C) :
    HEq ((neighbourhoodSpec R Ω).map f).hom.left
      (Spec.map (CommRingCat.ofHom f.unop.hom.left.hom.toRingHom)) :=
  heq_of_eq (neighbourhoodSpec_map_left_eq R Ω f)

instance : (neighbourhoodSpec R Ω).Faithful where
  map_injective {B C} {f g} h := by
    apply Quiver.Hom.unop_inj
    apply Neighbourhood.hom_ext
    apply AlgHom.toRingHom_injective
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective
      ((neighbourhoodSpec_map_left_eq R Ω f).symm.trans <|
        (congrArg (fun k ↦ k.hom.left) h).trans (neighbourhoodSpec_map_left_eq R Ω g)))

instance : (neighbourhoodSpec R Ω).Full where
  map_surjective {B C} g := by
    let φ := etaleSpecAlgebraMapHomEquiv R B.unop.obj.left C.unop.obj.left g.hom
    have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) = g.hom.left :=
      spec_map_etaleSpecAlgebraMapHomEquiv g.hom
    have h : B.unop.point.comp φ = C.unop.point := by
      have he := congrArg Over.Hom.left g.map_val
      apply AlgHom.toRingHom_injective
      exact congrArg CommRingCat.Hom.hom
        (Spec.map_injective ((Spec.map_comp (CommRingCat.ofHom φ.toRingHom)
          (CommRingCat.ofHom B.unop.point.toRingHom)).trans (hφ ▸ he)))
    refine ⟨(Neighbourhood.homMk' φ h).op, ?_⟩
    apply Functor.Elements.hom_ext
    apply MorphismProperty.Over.Hom.ext
    rw [neighbourhoodSpec_map_left_eq, Quiver.Hom.unop_op, Neighbourhood.homMk'_hom_left_hom]
    exact hφ

private theorem exists_affine_pointedNeighbourhood (U : (geometricPoint R Ω).fiber.Elements) :
    ∃ B, Nonempty ((neighbourhoodSpec R Ω).obj B ⟶ U) := by
  let v : Spec (.of Ω) ⟶ U.obj.left := U.val.left
  have hv : v ≫ U.obj.hom = Spec.algebraMap R Ω := Over.w U.val
  obtain ⟨B, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := v default) (U := ⊤) (by simp)
  have hRange : Set.range v ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x default]
  let s := IsOpenImmersion.lift j v hRange
  have hs : s ≫ j = v := IsOpenImmersion.lift_fac j v hRange
  obtain ⟨f, hf⟩ := Spec.map_surjective (j ≫ U.obj.hom)
  let : Algebra R B := f.hom.toAlgebra
  let : Etale U.obj.hom := U.obj.prop
  have hEt : Etale (j ≫ U.obj.hom) := inferInstance
  have hEt' : Etale (Spec.map f) := hf.symm ▸ hEt
  have : Algebra.Etale R B := RingHom.etale_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt')
  obtain ⟨a, ha⟩ := Spec.map_surjective s
  have hfa : f ≫ a = CommRingCat.ofHom (algebraMap R Ω) := Spec.map_injective (by
    rw [Spec.map_comp, hf, ha, ← Category.assoc, hs]
    exact hv)
  let b : B →ₐ[R] Ω :=
    { toRingHom := a.hom
      commutes' := fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hfa) r }
  refine ⟨op (Neighbourhood.mk' B b), ⟨?_⟩⟩
  refine Functor.Elements.homMk (MorphismProperty.Over.homMk j hf.symm) ?_
  apply Over.OverMorphism.ext
  -- The source value of the geometric point is the spectrum of the chosen algebra pointing.
  change Spec.map (CommRingCat.ofHom (Neighbourhood.mk' B b).point.toRingHom) ≫ j = v
  rw [Neighbourhood.point_mk']
  exact (congrArg (· ≫ j) ha).trans hs

/-- Algebraic pointed neighbourhoods refine every geometric étale neighbourhood. Thus they
can be used to compute all geometric stalks over the affine base. -/
instance : (neighbourhoodSpec R Ω).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _
    (exists_affine_pointedNeighbourhood R Ω)

/-- The opposite affine neighbourhood functor, indexed by the algebras themselves. -/
abbrev neighbourhoodSpecOp : Neighbourhood R Ω ⥤
    (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber.Elementsᵒᵖ :=
  (opOpEquivalence (Neighbourhood R Ω)).inverse ⋙ (neighbourhoodSpec R Ω).op

/-- The affine geometric neighbourhoods viewed as schemes over the base. -/
abbrev neighbourhoodOverDiagram : (Neighbourhood R Ω)ᵒᵖ ⥤ Over (Spec (.of R)) :=
  neighbourhoodSpec R Ω ⋙
    Functor.Elements.π (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber ⋙
    Scheme.Etale.forget _

/-- The canonical whole-diagram colimit agrees with the strict henselization algebra. -/
private def colimitIsoAlgebra : colimit (algebraFunctor R Ω) ≅ algebra R Ω :=
  (Functor.Final.colimitIso (equivSmallModel (Neighbourhood R Ω)).inverse
    (algebraFunctor R Ω)).symm ≪≫ (algebraIsoColimitDiagram R Ω).symm

omit [IsSepClosed Ω] in
private theorem colimit_ι_comp_colimitIsoAlgebra_hom (B : Neighbourhood R Ω) :
    colimit.ι (algebraFunctor R Ω) B ≫ (colimitIsoAlgebra R Ω).hom =
      CommAlgCat.ofHom (stage R Ω B) := by
  let E := equivSmallModel (Neighbourhood R Ω)
  let e := E.unitIso.app B
  have hW : (algebraFunctor R Ω).map e.hom ≫
      colimit.ι (algebraFunctor R Ω) (E.inverse.obj (E.functor.obj B)) =
        colimit.ι (algebraFunctor R Ω) B :=
    colimit.w (algebraFunctor R Ω) e.hom
  have hI : colimit.ι (algebraFunctor R Ω) (E.inverse.obj (E.functor.obj B)) ≫
      (Functor.Final.colimitIso E.inverse (algebraFunctor R Ω)).inv =
        colimit.ι (diagram R Ω) (E.functor.obj B) :=
    Functor.Final.ι_colimitIso_inv E.inverse (algebraFunctor R Ω) (E.functor.obj B)
  have hl : colimit.ι (algebraFunctor R Ω) (E.inverse.obj (E.functor.obj B)) ≫
      (colimitIsoAlgebra R Ω).hom =
        colimit.ι (diagram R Ω) (E.functor.obj B) ≫ (algebraIsoColimitDiagram R Ω).inv := by
    simp only [colimitIsoAlgebra, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
    exact congrArg (· ≫ (algebraIsoColimitDiagram R Ω).inv) hI
  rw [← hW, Category.assoc, hl]
  have h := algebraIsoColimitDiagram_inv_comp_ι R Ω (E.functor.obj B)
  have hstage := stage_naturality R Ω e.hom
  apply CommAlgCat.hom_ext
  rw [CommAlgCat.hom_comp, CommAlgCat.hom_comp, CommAlgCat.ofHom_hom, h]
  exact hstage

private def neighbourhoodOverIso :
    (algebraFunctor R Ω).op ⋙ algSpec (.of R) ≅ neighbourhoodOverDiagram R Ω := by
  let e (B : (Neighbourhood R Ω)ᵒᵖ) :
      ((algebraFunctor R Ω).op ⋙ algSpec (.of R)).obj B ≅
        (neighbourhoodOverDiagram R Ω).obj B :=
    TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk (R := CommRingCat.of R) B.unop.obj.left
  refine NatIso.ofComponents e (fun {B C} f ↦ ?_)
  apply Over.OverMorphism.ext
  have h₁ : (e B).hom.left = 𝟙 _ :=
    TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk_hom_left
  have h₂ : (e C).hom.left = 𝟙 _ :=
    TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk_hom_left
  have hm : (((algebraFunctor R Ω).op ⋙ algSpec (.of R)).map f).left =
      Spec.map (CommRingCat.ofHom f.unop.hom.left.hom.toRingHom) := rfl
  have hg : ((neighbourhoodOverDiagram R Ω).map f).left =
      Spec.map (CommRingCat.ofHom f.unop.hom.left.hom.toRingHom) :=
    neighbourhoodSpec_map_left_eq R Ω f
  exact (congrArg₂ (· ≫ ·) hm h₂).trans
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg₂ (· ≫ ·) h₁ hg).symm))

private def neighbourhoodCanonicalLimitCone : Cone (neighbourhoodOverDiagram R Ω) :=
  (Cone.postcompose (neighbourhoodOverIso R Ω).hom).obj
    ((algSpec (.of R)).mapCone (colimit.cocone (algebraFunctor R Ω)).op)

private def neighbourhoodCanonicalPointIso :
    (neighbourhoodCanonicalLimitCone R Ω).pt ≅ (algSpec (.of R)).obj (op (algebra R Ω)) :=
  (algSpec (.of R)).mapIso (colimitIsoAlgebra R Ω).symm.op

/-- The spectrum of the pointed étale algebra colimit maps compatibly to its geometric
étale neighbourhoods. The cone is taken over the affine base. -/
def neighbourhoodLimitCone : Cone (neighbourhoodOverDiagram R Ω) :=
  (neighbourhoodCanonicalLimitCone R Ω).extend (neighbourhoodCanonicalPointIso R Ω).inv

/-- The spectrum of the pointed étale algebra colimit is the inverse limit of the pointed
affine étale neighbourhoods over the affine base. -/
def neighbourhoodLimitConeIsLimit : IsLimit (neighbourhoodLimitCone R Ω) := by
  have : PreservesLimitsOfSize.{u, u + 1} (algSpec (CommRingCat.of R)) :=
    AlgebraicGeometry.preservesLimitsOfSize_algSpec
  let h := (IsLimit.postcomposeHomEquiv (neighbourhoodOverIso R Ω) _).symm
    (isLimitOfPreserves (algSpec (.of R)) (colimit.isColimit (algebraFunctor R Ω)).op)
  exact h.ofIsoLimit ((neighbourhoodCanonicalLimitCone R Ω).extendIso
    (neighbourhoodCanonicalPointIso R Ω))

/-- The limit is the spectrum of the pointed algebra colimit over the original base. -/
def neighbourhoodLimitConePointIso :
    (neighbourhoodLimitCone R Ω).pt ≅ Over.mk (Spec.algebraMap R (algebra R Ω)) :=
  TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk (R := CommRingCat.of R) (algebra R Ω)

/-- The leg to a pointed algebra is induced by its canonical map to the colimit algebra. -/
theorem neighbourhoodLimitCone_π_app_left (B : Neighbourhood R Ω) :
    HEq ((neighbourhoodLimitCone R Ω).π.app (op B)).left
      (Spec.map (CommRingCat.ofHom (stage R Ω B).toRingHom)) := by
  apply heq_of_eq
  -- Expand the cone extension and the diagram comparison before applying the underlying
  -- scheme functor. The two maps in the affine algebra diagram then compose contravariantly.
  change (((algSpec (.of R)).map (colimitIsoAlgebra R Ω).hom.op ≫
    (algSpec (.of R)).map (colimit.ι (algebraFunctor R Ω) B).op) ≫
      (TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk (R := CommRingCat.of R)
        B.obj.left).hom).left = _
  rw [← Functor.map_comp, ← op_comp, colimit_ι_comp_colimitIsoAlgebra_hom]
  simp only [Over.comp_left, TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk_hom_left]
  rfl

/-- Pulling the neighbourhood cone back along a scheme morphism gives the system of
étale neighbourhoods of the source used by direct image. -/
def pullbackNeighbourhoodLimitCone {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    Cone (neighbourhoodOverDiagram R Ω ⋙ Over.pullback f) :=
  (Over.pullback f).mapCone (neighbourhoodLimitCone R Ω)

/-- The pullback of the pointed étale neighbourhood system has the base-changed limit. -/
def pullbackNeighbourhoodLimitConeIsLimit {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    IsLimit (pullbackNeighbourhoodLimitCone R Ω f) :=
  isLimitOfPreserves (Over.pullback f) (neighbourhoodLimitConeIsLimit R Ω)

/-- The base-changed limit is the strict-henselization fibre, presented as a scheme over
the source. -/
def pullbackNeighbourhoodLimitConePointIso {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    (pullbackNeighbourhoodLimitCone R Ω f).pt ≅
      Over.mk (pullback.snd (Spec.algebraMap R (algebra R Ω)) f) :=
  (Over.pullback f).mapIso (neighbourhoodLimitConePointIso R Ω)

section Stalk

variable {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]

/-- The restriction of a small étale presheaf to pointed affine étale neighbourhoods. -/
abbrev neighbourhoodDiagram (P : (Spec (.of R)).Etaleᵒᵖ ⥤ A) : Neighbourhood R Ω ⥤ A :=
  neighbourhoodSpecOp R Ω ⋙
    (Functor.Elements.π (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber).op ⋙ P

/-- The stalk of a small étale presheaf over an affine scheme is computed by the colimit
over its pointed étale algebras. -/
def neighbourhoodColimitIso (P : (Spec (.of R)).Etaleᵒᵖ ⥤ A) :
    colimit (neighbourhoodDiagram R Ω P) ≅
      (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).presheafFiber.obj P :=
  Functor.Final.colimitIso (neighbourhoodSpecOp R Ω) _

/-- The colimit comparison sends a section at a pointed algebra to its germ. -/
@[reassoc]
theorem ι_neighbourhoodColimitIso_hom (P : (Spec (.of R)).Etaleᵒᵖ ⥤ A)
    (B : Neighbourhood R Ω) :
    colimit.ι (neighbourhoodDiagram R Ω P) B ≫ (neighbourhoodColimitIso R Ω P).hom =
      (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).toPresheafFiber
        ((neighbourhoodSpec R Ω).obj (op B)).obj
        ((neighbourhoodSpec R Ω).obj (op B)).val P :=
  Functor.Final.ι_colimitIso_hom (neighbourhoodSpecOp R Ω) _ B

omit [HasColimitsOfSize.{u, u} A] in
/-- At a pointed algebra, the direct-image diagram evaluates the sheaf on the
scheme obtained by base change along its étale spectrum morphism. -/
theorem pushforwardNeighbourhoodDiagram_obj {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (F : Sheaf (Scheme.smallEtaleTopology X) A) (B : Neighbourhood R Ω) :
    (neighbourhoodDiagram R Ω ((f.smallEtalePushforward A).obj F).obj).obj B =
      F.obj.obj (op (f.smallEtaleBaseChange.obj
        (Scheme.Etale.mk (Spec.algebraMap R B.obj.left)))) := by
  exact congrArg (fun U ↦ F.obj.obj (op (f.smallEtaleBaseChange.obj U)))
    (neighbourhoodSpec_obj_obj R Ω B)

/-- The stalk of the direct image over an affine base is the colimit of sections over the
base changes to the pointed affine étale neighbourhoods. -/
def pushforwardNeighbourhoodColimitIso {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (F : Sheaf (Scheme.smallEtaleTopology X) A) :
    colimit (neighbourhoodDiagram R Ω ((f.smallEtalePushforward A).obj F).obj) ≅
      (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).sheafFiber.obj
        ((f.smallEtalePushforward A).obj F) :=
  neighbourhoodColimitIso R Ω _

end Stalk

end TauCeti.StrictHenselization
