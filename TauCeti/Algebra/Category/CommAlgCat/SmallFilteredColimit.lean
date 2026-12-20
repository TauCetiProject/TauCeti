/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Final
public import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
public import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Small filtered colimits of commutative algebras

An essentially small algebra-valued diagram whose base ring is small in the algebra universe has a
colimit algebra with canonical stage maps and a descent map for each cocone. More generally, the
legs of any colimit cocone generate its apex (`adjoin_range_ι_eq_top_of_isColimit`), so algebra
maps out of any colimit into a target in any universe are determined stagewise
(`hom_ext_of_isColimit`, `hom_ext`). When the indexing category is also filtered, every element of
the colimit comes from some stage and every finite family comes from a common stage. A compatible
family of stage maps into a target in any universe descends to the colimit algebra, and any
colimit cocone on the diagram inherits this descent via its canonical isomorphism with the colimit
algebra. These interfaces are shared by the henselization, strict-henselization, and ind-étale
lifting constructions.
-/

public section

open CategoryTheory Limits

universe u u' v v' w

namespace TauCeti.SmallFilteredAlgebraColimit

variable {Base : Type u} [CommRing Base]
variable {Index : Type v} [Category.{v'} Index]
variable (functor : Index ⥤ CommAlgCat.{u'} Base)

/-- The legs of any colimit cocone generate the colimit algebra. -/
theorem adjoin_range_ι_eq_top_of_isColimit {functor : Index ⥤ CommAlgCat.{u'} Base}
    {cocone : Cocone functor} (hc : IsColimit cocone) :
    Algebra.adjoin Base (A := cocone.pt)
      (Set.range fun p : Σ object, functor.obj object => (cocone.ι.app p.1).hom p.2) = ⊤ := by
  set S := Algebra.adjoin Base (A := cocone.pt)
    (Set.range fun p : Σ object, functor.obj object => (cocone.ι.app p.1).hom p.2)
  -- The legs factor through `S`, giving a cocone with apex `S` whose descent is a section of the
  -- inclusion `S ⟶ cocone.pt`.
  let subCocone : Cocone functor :=
    { pt := CommAlgCat.of Base S
      ι :=
        { app object := CommAlgCat.ofHom
            (((cocone.ι.app object).hom : functor.obj object →ₐ[Base] cocone.pt).codRestrict S
              fun element ↦ Algebra.subset_adjoin ⟨⟨object, element⟩, rfl⟩)
          naturality {first second} morphism := by
            ext element
            apply Subtype.ext
            have hleg := congrArg (fun k ↦ k.hom element) (cocone.w morphism)
            simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
              CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply,
              AlgHom.coe_codRestrict] using hleg } }
  have hsection : CommAlgCat.ofHom (S.val.comp (hc.desc subCocone).hom) = 𝟙 cocone.pt := by
    refine hc.hom_ext fun object ↦ ?_
    ext element
    have hfac := congrArg (fun k ↦ k.hom element) (hc.fac subCocone object)
    simpa only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, CommAlgCat.hom_id, AlgHom.comp_apply,
      AlgHom.id_apply, AlgHom.coe_codRestrict, Subalgebra.coe_val, subCocone] using
      congrArg Subtype.val hfac
  refine top_unique fun element _ ↦ ?_
  have h : (((hc.desc subCocone).hom element : S) : cocone.pt) = element := by
    have := congrArg CommAlgCat.Hom.hom hsection
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_id] at this
    exact DFunLike.congr_fun this element
  rw [← h]
  exact ((hc.desc subCocone).hom element).property

/-- Algebra maps out of any colimit cocone apex into a target in any universe agree when they agree
on each stage. -/
theorem hom_ext_of_isColimit {functor : Index ⥤ CommAlgCat.{u'} Base}
    {cocone : Cocone functor} (hc : IsColimit cocone)
    {Target : Type w} [Semiring Target] [Algebra Base Target]
    {first second : cocone.pt →ₐ[Base] Target}
    (hequal : ∀ object, first.comp (cocone.ι.app object).hom =
      second.comp (cocone.ι.app object).hom) :
    first = second :=
  AlgHom.ext_of_adjoin_eq_top (adjoin_range_ι_eq_top_of_isColimit hc) <| by
    rintro _ ⟨⟨object, value⟩, rfl⟩
    exact DFunLike.congr_fun (hequal object) value

variable [EssentiallySmall.{u'} Index]

/-- The restriction of the diagram to a small model of the indexing category. -/
noncomputable abbrev diagram : SmallModel.{u'} Index ⥤ CommAlgCat.{u'} Base :=
  (equivSmallModel.{u'} Index).inverse ⋙ functor

/-- The forgetful functor preserves colimits indexed by an essentially small filtered category. -/
private theorem preservesColimitsOfShape_forget [IsFiltered Index] :
    PreservesColimitsOfShape Index (forget (CommAlgCat.{u'} Base)) :=
  let equivalence := equivSmallModel.{u'} Index
  let _ : IsFiltered (SmallModel.{u'} Index) := IsFiltered.of_equivalence equivalence
  preservesColimitsOfShape_of_equiv equivalence.symm _

variable [Small.{u'} Base]

/-- Essentially small diagrams of commutative algebras have colimits whenever the base ring is
small in the algebra universe. -/
noncomputable instance : HasColimit functor :=
  have : HasColimits (CommAlgCat.{u'} Base) :=
    Adjunction.has_colimits_of_equivalence
      (CommAlgCat.restrictScalarsEquivalenceOfRingEquiv.{u'}
        (Shrink.ringEquiv.{u'} Base)).functor
  have := hasColimitsOfShape_of_essentiallySmall.{u'} Index (CommAlgCat.{u'} Base)
  inferInstance

/-- The colimit algebra of an essentially small diagram. -/
noncomputable def algebra : CommAlgCat.{u'} Base := colimit functor

/-- The canonical algebra map from the value of the diagram at an index object to the colimit
algebra. -/
noncomputable def stage (object : Index) :
    functor.obj object →ₐ[Base] algebra functor :=
  (colimit.ι functor object).hom

/-- The chosen colimit computes the algebra attached to the essentially small diagram. -/
theorem algebra_eq_colimit : algebra functor = colimit functor := (rfl)

/-- Under the chosen-colimit identification, its injection is the canonical stage map. -/
@[reassoc]
theorem colimit_ι_comp_eqToHom_algebra_eq_colimit (object : Index) :
    colimit.ι functor object ≫ eqToHom (algebra_eq_colimit functor).symm =
      CommAlgCat.ofHom (stage functor object) :=
  Category.comp_id _

/-- Stage maps commute with morphisms of the indexing category. -/
@[simp]
theorem stage_naturality {first second : Index} (morphism : first ⟶ second) :
    (stage functor second).comp (functor.map morphism).hom = stage functor first := by
  have hleg := congrArg CommAlgCat.Hom.hom (colimit.w functor morphism)
  rw [CommAlgCat.hom_comp] at hleg
  exact hleg

/-- Elementwise form of `stage_naturality`. -/
@[simp]
theorem stage_map_apply {first second : Index} (morphism : first ⟶ second)
    (element : functor.obj first) :
    stage functor second (functor.map morphism element) = stage functor first element :=
  DFunLike.congr_fun (stage_naturality functor morphism) element

/-- A cocone on the indexing category descends to the colimit. -/
noncomputable def desc (cocone : Cocone functor) :
    algebra functor →ₐ[Base] cocone.pt :=
  (colimit.desc functor cocone).hom

/-- Descending a cocone agrees with its map at every stage. -/
@[simp]
theorem desc_comp_stage (cocone : Cocone functor) (object : Index) :
    (desc functor cocone).comp (stage functor object) = (cocone.ι.app object).hom := by
  have hleg := congrArg CommAlgCat.Hom.hom (colimit.ι_desc cocone object)
  rw [CommAlgCat.hom_comp] at hleg
  exact hleg

/-- Elementwise form of `desc_comp_stage`. -/
@[simp]
theorem desc_stage_apply (cocone : Cocone functor) (object : Index)
    (element : functor.obj object) :
    desc functor cocone (stage functor object element) = (cocone.ι.app object).hom element :=
  DFunLike.congr_fun (desc_comp_stage functor cocone object) element

/-- The colimit over the whole indexing category is the colimit over its small model. -/
noncomputable def algebraIsoColimitDiagram : algebra functor ≅ colimit (diagram functor) :=
  (Functor.Final.colimitIso (equivSmallModel.{u'} Index).inverse functor).symm

/-- The comparison with the small-model colimit is compatible with the stage maps. -/
@[simp]
theorem algebraIsoColimitDiagram_inv_comp_ι (smallObject : SmallModel.{u'} Index) :
    (algebraIsoColimitDiagram functor).inv.hom.comp (colimit.ι (diagram functor) smallObject).hom =
      stage functor ((equivSmallModel.{u'} Index).inverse.obj smallObject) := by
  have hleg := congrArg CommAlgCat.Hom.hom
    (Functor.Final.ι_colimitIso_hom (equivSmallModel.{u'} Index).inverse functor smallObject)
  rw [CommAlgCat.hom_comp] at hleg
  exact hleg

/-- Each colimit element is represented by an element of a stage. -/
theorem exists_stage_eq [IsFiltered Index] (element : algebra functor) :
    ∃ (object : Index) (value : functor.obj object),
      stage functor object value = element :=
  have := preservesColimitsOfShape_forget (Base := Base) (Index := Index)
  Concrete.colimit_exists_rep functor element

/-- Finitely many elements of a filtered colimit of algebras come from one stage. -/
theorem exists_stage_family [IsFiltered Index] {ι : Type*} [Finite ι]
    (elements : ι → algebra functor) :
    ∃ (object : Index) (values : ι → functor.obj object),
      ∀ i, stage functor object (values i) = elements i :=
  have := preservesColimitsOfShape_forget (Base := Base) (Index := Index)
  Concrete.isColimit_exists_rep_fin functor (colimit.isColimit functor) elements

/-- The stage maps generate the colimit algebra. -/
theorem adjoin_range_stage_eq_top :
    Algebra.adjoin Base (Set.range fun p : Σ object, functor.obj object =>
      stage functor p.1 p.2) = ⊤ :=
  adjoin_range_ι_eq_top_of_isColimit (colimit.isColimit functor)

/-- Algebra maps out of the colimit into a target in any universe agree when they agree on each
stage. -/
@[ext]
theorem hom_ext {Target : Type w}
    [Semiring Target] [Algebra Base Target]
    {first second : algebra functor →ₐ[Base] Target}
    (hequal : ∀ object, first.comp (stage functor object) =
      second.comp (stage functor object)) :
    first = second :=
  hom_ext_of_isColimit (colimit.isColimit functor) hequal

section DescOfCompatible

variable {Target : Type w} [CommRing Target] [Algebra Base Target]

/-- The `Base`-subalgebra of `Target` generated by the images of a family of stage maps over the
small model of the indexing category. It is `u'`-small and contains the image of every stage map
of a compatible family. -/
private noncomputable abbrev familyRange (stageMap : ∀ object, functor.obj object →ₐ[Base] Target) :
    Subalgebra Base Target :=
  Algebra.adjoin Base (Set.range fun p : Σ j, (diagram functor).obj j ↦
    stageMap ((equivSmallModel.{u'} Index).inverse.obj p.1) p.2)

omit [Small.{u'} Base] in
private theorem stageMap_mem (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first)
    (object : Index) (element : functor.obj object) :
    stageMap object element ∈ familyRange functor stageMap := by
  let equivalence := equivSmallModel.{u'} Index
  have hmem : stageMap (equivalence.inverse.obj (equivalence.functor.obj object))
      ((functor.map (equivalence.unitIso.hom.app object)).hom element) ∈
        familyRange functor stageMap :=
    Algebra.subset_adjoin ⟨⟨equivalence.functor.obj object,
      (functor.map (equivalence.unitIso.hom.app object)).hom element⟩, rfl⟩
  -- The target of the equivalence unit is only definitionally
  -- `equivalence.inverse.obj (equivalence.functor.obj object)`.
  convert hmem using 1
  exact (DFunLike.congr_fun (hcompat (equivalence.unitIso.hom.app object)) element).symm

/-- The cocone on the diagram given by a compatible family of stage maps, with apex a small model
of the subalgebra they generate. -/
private noncomputable def familyCocone (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) :
    Cocone functor where
  pt := CommAlgCat.of Base (Shrink.{u'} (familyRange functor stageMap))
  ι :=
    { app object := CommAlgCat.ofHom <|
        (Shrink.algEquiv Base (familyRange functor stageMap)).symm.toAlgHom.comp <|
          (stageMap object).codRestrict _ (stageMap_mem functor stageMap hcompat object)
      naturality {first second} morphism := by
        ext element
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply]
        congr 1
        exact Subtype.ext (DFunLike.congr_fun (hcompat morphism) element) }

/-- The map from the colimit to the small model of `familyRange` induced by `familyCocone`. -/
private noncomputable def descRange (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) :
    algebra functor →ₐ[Base] Shrink.{u'} (familyRange functor stageMap) :=
  desc functor (familyCocone functor stageMap hcompat)

/-- The leg of `familyCocone` at an object, evaluated at an element, is the image of the stage map
in the small model of `familyRange`. -/
private theorem familyCocone_ι_app_apply (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first)
    (object : Index) (element : functor.obj object) :
    ((familyCocone functor stageMap hcompat).ι.app object).hom element =
      (Shrink.algEquiv Base (familyRange functor stageMap)).symm
        ⟨stageMap object element, stageMap_mem functor stageMap hcompat object element⟩ :=
  (rfl)

private theorem descRange_stage_apply (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first)
    (object : Index) (element : functor.obj object) :
    descRange functor stageMap hcompat (stage functor object element) =
      (Shrink.algEquiv Base (familyRange functor stageMap)).symm
        ⟨stageMap object element, stageMap_mem functor stageMap hcompat object element⟩ :=
  (desc_stage_apply functor (familyCocone functor stageMap hcompat) object element).trans
    (familyCocone_ι_app_apply functor stageMap hcompat object element)

/-- A compatible family of algebra maps from the stages into a target in any universe descends to
the colimit algebra. The colimit lives in the algebra universe `u'`, so the cocone is built on a
`u'`-small model of the subalgebra of `Target` generated by the images of the stages. -/
noncomputable def descOfCompatible (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) :
    algebra functor →ₐ[Base] Target :=
  ((familyRange functor stageMap).val.comp
    (Shrink.algEquiv.{u'} Base (familyRange functor stageMap)).toAlgHom).comp
    (descRange functor stageMap hcompat)

/-- The descent of a compatible family restricts to the family at every stage. -/
@[simp]
theorem descOfCompatible_comp_stage (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) (object : Index) :
    (descOfCompatible functor stageMap hcompat).comp (stage functor object) = stageMap object := by
  ext element
  simp [descOfCompatible, descRange_stage_apply]

/-- Elementwise form of `descOfCompatible_comp_stage`. -/
@[simp]
theorem descOfCompatible_stage_apply (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) (object : Index)
    (element : functor.obj object) :
    descOfCompatible functor stageMap hcompat (stage functor object element) =
      stageMap object element :=
  DFunLike.congr_fun (descOfCompatible_comp_stage functor stageMap hcompat object) element

end DescOfCompatible

section IsColimit

variable {functor} {cocone : Cocone functor}

/-- The canonical `Base`-algebra isomorphism identifying the apex of any colimit cocone of
`functor` with `algebra functor`. -/
noncomputable def coconePointAlgEquiv (hc : IsColimit cocone) :
    cocone.pt ≃ₐ[Base] algebra functor :=
  CommAlgCat.algEquivOfIso (hc.coconePointUniqueUpToIso (colimit.isColimit functor))

/-- `coconePointAlgEquiv` commutes with the cocone legs and canonical stage maps. -/
@[simp]
theorem coconePointAlgEquiv_comp_ι (hc : IsColimit cocone) (object : Index) :
    (coconePointAlgEquiv hc).toAlgHom.comp (cocone.ι.app object).hom =
      stage functor object := by
  have h := congrArg CommAlgCat.Hom.hom
    (hc.comp_coconePointUniqueUpToIso_hom (colimit.isColimit functor) object)
  rwa [CommAlgCat.hom_comp] at h

/-- Elementwise form of `coconePointAlgEquiv_comp_ι`. -/
@[simp]
theorem coconePointAlgEquiv_ι_apply (hc : IsColimit cocone) (object : Index)
    (element : functor.obj object) :
    dsimp% coconePointAlgEquiv hc ((cocone.ι.app object).hom element) =
      stage functor object element :=
  DFunLike.congr_fun (coconePointAlgEquiv_comp_ι hc object) element

/-- The inverse of `coconePointAlgEquiv` sends the canonical stage maps to the cocone legs. -/
@[simp]
theorem coconePointAlgEquiv_symm_comp_stage (hc : IsColimit cocone) (object : Index) :
    (coconePointAlgEquiv hc).symm.toAlgHom.comp (stage functor object) =
      (cocone.ι.app object).hom := by
  ext element
  exact (coconePointAlgEquiv hc).symm_apply_eq.mpr
    (coconePointAlgEquiv_ι_apply hc object element).symm

/-- Elementwise form of `coconePointAlgEquiv_symm_comp_stage`. -/
@[simp]
theorem coconePointAlgEquiv_symm_stage_apply (hc : IsColimit cocone) (object : Index)
    (element : functor.obj object) :
    (coconePointAlgEquiv hc).symm (stage functor object element) =
      cocone.ι.app object element :=
  DFunLike.congr_fun (coconePointAlgEquiv_symm_comp_stage hc object) element

/-- A compatible family of algebra maps from the stages into a target in any universe descends to
the apex of any colimit cocone. -/
noncomputable def descOfCompatibleOfIsColimit (hc : IsColimit cocone) {Target : Type w}
    [CommRing Target] [Algebra Base Target]
    (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) :
    cocone.pt →ₐ[Base] Target :=
  (descOfCompatible functor stageMap hcompat).comp (coconePointAlgEquiv hc).toAlgHom

/-- `descOfCompatibleOfIsColimit` restricts to the given map at every stage. -/
@[simp]
theorem descOfCompatibleOfIsColimit_comp_ι (hc : IsColimit cocone) {Target : Type w}
    [CommRing Target] [Algebra Base Target]
    (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) (object : Index) :
    (descOfCompatibleOfIsColimit hc stageMap hcompat).comp (cocone.ι.app object).hom =
      stageMap object := by
  rw [descOfCompatibleOfIsColimit, AlgHom.comp_assoc, coconePointAlgEquiv_comp_ι,
    descOfCompatible_comp_stage]

/-- Elementwise form of `descOfCompatibleOfIsColimit_comp_ι`. -/
@[simp]
theorem descOfCompatibleOfIsColimit_ι_apply (hc : IsColimit cocone) {Target : Type w}
    [CommRing Target] [Algebra Base Target]
    (stageMap : ∀ object, functor.obj object →ₐ[Base] Target)
    (hcompat : ∀ {first second : Index} (morphism : first ⟶ second),
      (stageMap second).comp (functor.map morphism).hom = stageMap first) (object : Index)
    (element : functor.obj object) :
    dsimp% descOfCompatibleOfIsColimit hc stageMap hcompat ((cocone.ι.app object).hom element) =
      stageMap object element :=
  DFunLike.congr_fun (descOfCompatibleOfIsColimit_comp_ι hc stageMap hcompat object) element

end IsColimit

end TauCeti.SmallFilteredAlgebraColimit
