/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ProSimplicialSet.LocalSystem
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Final
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Coherence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.NatTrans

/-!
# Local systems on a fixed diagram of simplicial sets

On an explicit diagram we can compute pullback along a level map and reindexing on
representatives, even when the index category is larger than the simplicial sets.
We compose the pseudofunctors separately to use the strong transformations induced
by level maps. The filtered colimit of maps on common refinements is computed by
`FilteredTwoColimit.homEquiv`. For a small cofiltered presentation, `OnDiagram.presentationEquiv`
identifies the resulting category with `TauCeti.ProSSet.LocalSystem` on the pro-object.
Under this equivalence, level maps and reindexing act by pullback along the corresponding
pro-morphisms. Evaluating a pullback computes the fibre at the image vertices.

`OnDiagram.fromReindex` takes systems on a restriction back to the original diagram
and is an equivalence for initial indexing functors. On connected levels, evaluation
at compatible vertices is faithful and reflects isomorphisms.

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, §§4–6.
-/

public section

noncomputable section

open CategoryTheory Opposite CategoryTheory.Bicategory
open scoped Simplicial
open TauCeti.CategoryTheory FilteredTwoColimit

universe v w u t s

namespace TauCeti.ProSSet.LocalSystem

variable {I : Type t} [Category.{s} I] (F : I ⥤ SSet.{u}) (D : Type w) [Category.{v} D]

/-- The diagram of pullback functors on local systems indexed by the opposite of `I`. -/
abbrev diagram :=
  F.op.toPseudofunctor.comp (levelLocalSystems.{v, w, u} D).toPseudofunctor'

/-- Local systems with values in `D` on the pro-space presented by `F`. Objects remember
their stage, and pulling back to a later stage gives a canonically isomorphic object
via `FilteredTwoColimit.ιCompIso`. -/
abbrev OnDiagram : Type _ := FilteredTwoColimit (diagram F D)

namespace OnDiagram

section Presentation

variable {I : Type u} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SSet.{u})

/-- Promoting the composite or composing the promoted functors gives the same
category of local systems on the presentation. -/
theorem presentation_eq :
    Cat.of (OnDiagram F D) = Cat.of (Pro.TwoColimit (levelLocalSystems D) F) :=
  congrArg (fun P ↦ Cat.of (FilteredTwoColimit P))
    (F.op.toPseudofunctor_comp_toPseudofunctor' (levelLocalSystems D))

/-- For a small cofiltered presentation `F`, the category `OnDiagram F D` is equivalent
to the category `LocalSystem D (Pro.mk F)` of local systems on the pro-object. -/
def presentationEquiv : OnDiagram F D ≌ LocalSystem D (Pro.mk F) :=
  (Cat.equivOfIso (eqToIso (presentation_eq D F))).trans (mkEquiv F)

/-- The forward functor transports to the composite diagram and applies `mkEquiv`. -/
theorem presentationEquiv_functor :
    (presentationEquiv D F).functor =
      (eqToHom (presentation_eq D F)).toFunctor ⋙ (mkEquiv (D := D) F).functor := (rfl)

/-- The inverse functor transports back after applying the inverse of `mkEquiv`. -/
theorem presentationEquiv_inverse :
    (presentationEquiv D F).inverse =
      (mkEquiv (D := D) F).inverse ⋙ (eqToHom (presentation_eq D F).symm).toFunctor := (rfl)

end Presentation

variable [IsCofilteredOrEmpty I]

/-- A local system on a level gives one on the pro-space. -/
abbrev ofStage (i : I) : (FundamentalGroupoid |F.obj i| ⥤ D) ⥤ OnDiagram F D :=
  ι (diagram F D) (op i)

/-- Two maps at a stage define the same map on the pro-space exactly when they agree
on all fibres after pullback to some later stage. -/
theorem ofStage_map_eq_iff {i : I} {L M : FundamentalGroupoid |F.obj i| ⥤ D}
    {f g : L ⟶ M} :
    (ofStage F D i).map f = (ofStage F D i).map g ↔
      ∃ (j : I) (a : j ⟶ i), ∀ y : FundamentalGroupoid |F.obj j|,
        f.app ((FundamentalGroupoid.map (SSet.toTop.map (F.map a)).hom).obj y) =
          g.app ((FundamentalGroupoid.map (SSet.toTop.map (F.map a)).hom).obj y) := by
  constructor
  · intro h
    obtain ⟨k, a, ha⟩ := ι_map_eq_ι_map_iff.mp h
    exact ⟨k.unop, a.unop, fun y ↦ NatTrans.congr_app ha y⟩
  · rintro ⟨j, a, ha⟩
    exact ι_map_eq_ι_map_iff.mpr ⟨op j, a.op, NatTrans.ext (funext ha)⟩

section Pullback

open scoped Pseudofunctor.StrongTrans

variable {F G K : I ⥤ SSet.{u}}

/-- Pullback along a level map of simplicial diagrams. The naturality squares of the
level map identify the pullbacks on different representatives. -/
@[expose] def pullback (f : F ⟶ G) : OnDiagram G D ⥤ OnDiagram F D :=
  FilteredTwoColimit.map ((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f))

/-- Pullback precomposes a representative with the induced fundamental groupoid functor. -/
@[simp] theorem pullback_obj (f : F ⟶ G) (L : OnDiagram G D) :
    (pullback D f).obj L = (ofStage F D L.stage.unop).obj
      (FundamentalGroupoid.map (SSet.toTop.map (f.app L.stage.unop)).hom ⋙ L.obj) := (rfl)

/-- On maps at a single stage, pullback is whiskering with the induced functor. -/
@[simp] theorem pullback_map_ofStage_map (f : F ⟶ G) (i : I)
    {L M : FundamentalGroupoid |G.obj i| ⥤ D} (φ : L ⟶ M) :
    (pullback D f).map ((ofStage G D i).map φ) = (ofStage F D i).map
      (Functor.whiskerLeft (FundamentalGroupoid.map (SSet.toTop.map (f.app i)).hom) φ) :=
  map_map_ι_map (j := op i) ((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f)) φ

/-- On a change of stage, pullback first applies the naturality square of the level map. -/
@[simp] theorem pullback_map_ιCompIso_hom_app (f : F ⟶ G) {i j : Iᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |G.obj i.unop| ⥤ D) :
    (pullback D f).map ((ιCompIso (F := diagram G D) a).hom.app L) =
      (ofStage F D j.unop).map
        ((((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f)).naturality
          a.toLoc).hom.toNatTrans.app L) ≫
        (ιCompIso (F := diagram F D) a).hom.app
          (FundamentalGroupoid.map (SSet.toTop.map (f.app i.unop)).hom ⋙ L) :=
  map_map_ιCompIso_hom_app ((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f)) a L

/-- Pullback carries the reverse change of stage through the inverse naturality square. -/
@[simp] theorem pullback_map_ιCompIso_inv_app (f : F ⟶ G) {i j : Iᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |G.obj i.unop| ⥤ D) :
    (pullback D f).map ((ιCompIso (F := diagram G D) a).inv.app L) =
      (ιCompIso (F := diagram F D) a).inv.app
          (FundamentalGroupoid.map (SSet.toTop.map (f.app i.unop)).hom ⋙ L) ≫
        (ofStage F D j.unop).map
          ((((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f)).naturality
            a.toLoc).inv.toNatTrans.app L) :=
  map_map_ιCompIso_inv_app ((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f)) a L

omit [IsCofilteredOrEmpty I] in
private theorem pullback_naturality_eqToHom (f : F ⟶ G) {i j : Iᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |G.obj i.unop| ⥤ D) :
    ∃ h, ((((levelLocalSystems D).toPseudofunctor'.mapNatTrans (NatTrans.op f)).naturality
      a.toLoc).hom.toNatTrans.app L) = eqToHom h := by
  have h := (levelLocalSystems D).map_commSq (CommSq.mk ((NatTrans.op f).naturality a))
  refine ⟨congrArg (fun b ↦ b.toFunctor.obj L) h.w, ?_⟩
  rw [Pseudofunctor.mapNatTrans_naturality, Pseudofunctor.isoMapOfCommSq]
  simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
    Functor.toPseudofunctor'_mapComp]
  erw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom]
  erw [eqToIso.inv, eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_trans]
  exact Cat.eqToHom_app _ _ h.w L

/-- Pullback by the identity is naturally isomorphic to the identity. -/
def pullbackIdIso (F : I ⥤ SSet.{u}) : pullback D (𝟙 F) ≅ 𝟭 (OnDiagram F D) :=
  FilteredTwoColimit.mapIso ((levelLocalSystems D).toPseudofunctor'.mapNatTransId F.op) ≪≫
    eqToIso (FilteredTwoColimit.map_id _)

/-- The forward identity comparison is induced by the identity constraint at the
representative's stage. -/
@[simp] theorem pullbackIdIso_hom_app (F : I ⥤ SSet.{u}) (L : OnDiagram F D) :
    (pullbackIdIso D F).hom.app L =
      (ofStage F D L.stage.unop).map
        ((((levelLocalSystems D).toPseudofunctor'.mapNatTransId F.op).hom.as.app
          (.mk L.stage)).toNatTrans.app L.obj) := by
  unfold pullbackIdIso
  erw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  erw [eqToHom_refl, Category.comp_id]
  exact mapIso_hom_app _ L

/-- The inverse identity comparison is induced by the identity constraint at the
representative's stage. -/
@[simp] theorem pullbackIdIso_inv_app (F : I ⥤ SSet.{u}) (L : OnDiagram F D) :
    (pullbackIdIso D F).inv.app L =
      (ofStage F D L.stage.unop).map
        ((((levelLocalSystems D).toPseudofunctor'.mapNatTransId F.op).inv.as.app
          (.mk L.stage)).toNatTrans.app L.obj) := by
  unfold pullbackIdIso
  erw [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app]
  erw [eqToHom_refl, Category.id_comp]
  exact mapIso_inv_app _ L

/-- Pullback along a composite is naturally isomorphic to successive pullbacks. -/
def pullbackCompIso (f : F ⟶ G) (g : G ⟶ K) :
    pullback D (f ≫ g) ≅ pullback D g ⋙ pullback D f :=
  FilteredTwoColimit.mapIso
    ((levelLocalSystems D).toPseudofunctor'.mapNatTransComp (NatTrans.op g) (NatTrans.op f)) ≪≫
      eqToIso (FilteredTwoColimit.map_comp _ _)

/-- The forward composition comparison is induced by the composition constraint at the
representative's stage. -/
@[simp] theorem pullbackCompIso_hom_app (f : F ⟶ G) (g : G ⟶ K) (L : OnDiagram K D) :
    (pullbackCompIso D f g).hom.app L =
      (ofStage F D L.stage.unop).map
        ((((levelLocalSystems D).toPseudofunctor'.mapNatTransComp
          (NatTrans.op g) (NatTrans.op f)).hom.as.app
          (.mk L.stage)).toNatTrans.app L.obj) := by
  unfold pullbackCompIso
  erw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  erw [eqToHom_refl, Category.comp_id]
  exact mapIso_hom_app _ L

/-- The inverse composition comparison is induced by the composition constraint at the
representative's stage. -/
@[simp] theorem pullbackCompIso_inv_app (f : F ⟶ G) (g : G ⟶ K) (L : OnDiagram K D) :
    (pullbackCompIso D f g).inv.app L =
      (ofStage F D L.stage.unop).map
        ((((levelLocalSystems D).toPseudofunctor'.mapNatTransComp
          (NatTrans.op g) (NatTrans.op f)).inv.as.app
          (.mk L.stage)).toNatTrans.app L.obj) := by
  unfold pullbackCompIso
  erw [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app]
  erw [eqToHom_refl, Category.id_comp]
  exact mapIso_inv_app _ L

end Pullback

section Reindex

variable {J : Type*} [Category* J] [IsCofilteredOrEmpty J] (H : J ⥤ I)

/-- Regard a local system on the restriction along `H` as one on `F`, by using its
representative at the image stage. -/
@[expose] def fromReindex : OnDiagram (H ⋙ F) D ⥤ OnDiagram F D :=
  FilteredTwoColimit.map (Pseudofunctor.pullbackCompHom H.op F.op
    (levelLocalSystems D).toPseudofunctor') ⋙
  desc (restrictionCocone (diagram F D) H.op)

/-- On objects, passing from a restriction retains the given local system at its image stage. -/
@[simp] theorem fromReindex_obj (L : OnDiagram (H ⋙ F) D) :
    (fromReindex F D H).obj L = (ofStage F D (H.obj L.stage.unop)).obj L.obj := (rfl)

/-- Passing from a restriction sends maps at a stage to the same maps at its image. -/
@[simp] theorem fromReindex_map_ofStage_map (j : J)
    {L M : FundamentalGroupoid |F.obj (H.obj j)| ⥤ D} (f : L ⟶ M) :
    (fromReindex F D H).map ((ofStage (H ⋙ F) D j).map f) =
      (ofStage F D (H.obj j)).map f := by
  unfold fromReindex ofStage
  erw [Functor.comp_map, map_map_ι_map, Functor.comp_map, desc_map_ι_map]
  rfl

/-- Restriction to a cofinal inverse system gives an equivalent category of local systems. -/
instance isEquivalence_fromReindex [H.Initial] : (fromReindex F D H).IsEquivalence := by
  have := isEquivalence_map (Pseudofunctor.pullbackCompHom H.op F.op
    (levelLocalSystems D).toPseudofunctor') fun j ↦
      inferInstanceAs (𝟭 ((diagram F D).obj (.mk (H.op.obj j)))).IsEquivalence
  unfold fromReindex
  infer_instance

/-- Passing to the original diagram preserves the comparison with a later representative. -/
@[simp] theorem fromReindex_map_ιCompIso_hom_app {i j : Jᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |F.obj (H.obj i.unop)| ⥤ D) :
    (fromReindex F D H).map ((ιCompIso (F := diagram (H ⋙ F) D) a).hom.app L) =
      (ιCompIso (F := diagram F D) (H.op.map a)).hom.app L := by
  unfold fromReindex
  erw [Functor.comp_map, map_map_ιCompIso_hom_app,
    Pseudofunctor.pullbackCompHom_naturality_hom_app, CategoryTheory.Functor.map_id,
    Category.id_comp, desc_map_ιCompIso_hom_app]
  rfl

/-- Passing to the original diagram preserves the inverse stage comparison. -/
@[simp] theorem fromReindex_map_ιCompIso_inv_app {i j : Jᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |F.obj (H.obj i.unop)| ⥤ D) :
    (fromReindex F D H).map ((ιCompIso (F := diagram (H ⋙ F) D) a).inv.app L) =
      (ιCompIso (F := diagram F D) (H.op.map a)).inv.app L := by
  have h : (fromReindex F D H).mapIso ((ιCompIso (F := diagram (H ⋙ F) D) a).app L) =
      (ιCompIso (F := diagram F D) (H.op.map a)).app L :=
    Iso.ext (fromReindex_map_ιCompIso_hom_app F D H a L)
  exact congrArg Iso.inv h

/-- Pullback along a level map commutes with changing the indexing category. -/
def pullbackReindexIso {F G : I ⥤ SSet.{u}} (f : F ⟶ G) :
    pullback D (Functor.whiskerLeft H f) ⋙ fromReindex F D H ≅
      fromReindex G D H ⋙ pullback D f :=
  isoOfStages (fun _ ↦ Iso.refl _) (by
    intro i L M φ
    dsimp only [Iso.refl, Functor.comp_map]
    erw [Category.comp_id, Category.id_comp, pullback_map_ofStage_map D (H.whiskerLeft f) i.unop φ,
      fromReindex_map_ofStage_map _ D H i.unop, fromReindex_map_ofStage_map G D H i.unop φ,
      pullback_map_ofStage_map D f]
    rfl) (by
    intro i j c X
    dsimp only [Iso.refl, Functor.comp_map]
    erw [Category.comp_id, Category.id_comp, fromReindex_map_ιCompIso_hom_app G D H c X]
    erw [pullback_map_ιCompIso_hom_app D (H.whiskerLeft f) c X, Functor.map_comp,
      fromReindex_map_ofStage_map F D H j.unop, fromReindex_map_ιCompIso_hom_app F D H c,
      pullback_map_ιCompIso_hom_app D f (H.op.map c) X]
    rfl)

/-- The forward reindexing comparison is the identity on representatives. -/
@[simp] theorem pullbackReindexIso_hom_app {F G : I ⥤ SSet.{u}} (f : F ⟶ G)
    (L : OnDiagram (H ⋙ G) D) :
    (pullbackReindexIso D H f).hom.app L =
      𝟙 ((fromReindex G D H ⋙ pullback D f).obj L) := by
  unfold pullbackReindexIso
  generalize_proofs _ _ hstage hcomp
  erw [isoOfStages_hom_app _ hstage hcomp]
  rfl

/-- The inverse reindexing comparison is the identity on representatives. -/
@[simp] theorem pullbackReindexIso_inv_app {F G : I ⥤ SSet.{u}} (f : F ⟶ G)
    (L : OnDiagram (H ⋙ G) D) :
    (pullbackReindexIso D H f).inv.app L =
      𝟙 ((fromReindex G D H ⋙ pullback D f).obj L) := by
  unfold pullbackReindexIso
  generalize_proofs _ _ hstage hcomp
  erw [isoOfStages_inv_app _ hstage hcomp]
  rfl

end Reindex

section Evaluation

variable {F : I ⥤ SSet.{u}} (x : Vertices F)

/-- The point of the fundamental groupoid at each stage specified by a pro-vertex. -/
abbrev point (i : Iᵒᵖ) : FundamentalGroupoid |F.obj i.unop| :=
  .mk (SSet.toTopPoint (x.val i.unop))

omit [IsCofilteredOrEmpty I] in
/-- Compatibility of the selected objects of the fundamental groupoids. -/
@[simp] theorem map_point {i j : Iᵒᵖ} (a : i ⟶ j) :
    (FundamentalGroupoid.map (SSet.toTop.map (F.map a.unop)).hom).obj (point x j) =
      point x i := by
  exact congrArg FundamentalGroupoid.mk ((SSet.toTop_map_toTopPoint _ _).trans
    (congrArg SSet.toTopPoint (Vertices.map_val x a.unop)))

/-- Evaluation at compatible vertices forms a cocone on the pullback diagram. -/
-- The comparison and fibre equations need the legs to be definitionally evaluation functors.
@[expose] def evaluationCocone :
    Cocone (diagram F D) D where
  app i := (CategoryTheory.evaluation _ D).obj (point x i)
  iso {i j} a := (CategoryTheory.evaluation _ D).mapIso (eqToIso (map_point x a))
  iso_comp_hom_app a b ab h L := by
    subst ab
    rw [Pseudofunctor.compIso_hom_eq_mapComp, Pseudofunctor.comp_mapComp_eq_mapComp']
    simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
      Functor.toPseudofunctor'_mapComp]
    erw [eqToIso_trans]
    simp only [eqToIso.hom, Cat.Hom₂.eqToHom_toNatTrans]
    dsimp only [CategoryTheory.evaluation, Functor.mapIso, eqToIso]
    -- The two applications pass through Cat and the category of functors on the groupoid.
    erw [eqToHom_app, eqToHom_app]
    erw [eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
    rfl

omit [IsCofilteredOrEmpty I] in
/-- Each leg evaluates at the selected vertex of its stage. -/
@[simp] theorem evaluationCocone_app (i : Iᵒᵖ) :
    (evaluationCocone D x).app i = (CategoryTheory.evaluation _ D).obj (point x i) := (rfl)

omit [IsCofilteredOrEmpty I] in
/-- The cocone comparison transports evaluation along the equality of selected points. -/
@[simp] theorem evaluationCocone_iso {i j : Iᵒᵖ} (a : i ⟶ j) :
    (evaluationCocone D x).iso a =
      (CategoryTheory.evaluation _ D).mapIso (eqToIso (map_point x a)) := (rfl)

/-- The fibre of a local system at a compatible family of vertices. -/
@[expose] def fiber : OnDiagram F D ⥤ D :=
  desc (evaluationCocone D x)

/-- On an object given at a stage the fibre is the ordinary evaluation there. -/
@[simp] theorem fiber_obj (L : OnDiagram F D) :
    (fiber D x).obj L = L.obj.obj (point x L.stage) := (rfl)

/-- On a morphism at one stage the fibre map is its component at the chosen point. -/
@[simp] theorem fiber_map_ofStage_map (i : I) {L M : FundamentalGroupoid |F.obj i| ⥤ D}
    (f : L ⟶ M) :
    (fiber D x).map ((ofStage F D i).map f) = f.app (point x (op i)) :=
  desc_map_ι_map (evaluationCocone D x) f

/-- The fibre of a stage comparison transports along compatibility of the vertices. -/
@[simp] theorem fiber_map_ιCompIso_hom_app {i j : Iᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |F.obj i.unop| ⥤ D) :
    (fiber D x).map ((ιCompIso (F := diagram F D) a).hom.app L) =
      L.map (eqToHom (map_point x a)) :=
  desc_map_ιCompIso_hom_app (evaluationCocone D x) a L

/-- The fibre of the inverse comparison transports along the reverse equality of points. -/
@[simp] theorem fiber_map_ιCompIso_inv_app {i j : Iᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |F.obj i.unop| ⥤ D) :
    (fiber D x).map ((ιCompIso (F := diagram F D) a).inv.app L) =
      L.map (eqToHom (map_point x a).symm) :=
  desc_map_ιCompIso_inv_app (evaluationCocone D x) a L

/-- On a representative at a common refinement, the fibre map is evaluation there,
with the two identifications coming from compatibility of the vertices. -/
@[simp] theorem fiber_map_homMk {L M : OnDiagram F D} {k : Iᵒᵖ}
    (a : L.stage ⟶ k) (b : M.stage ⟶ k)
    (φ : ((diagram F D).map a.toLoc).toFunctor.obj L.obj ⟶
      ((diagram F D).map b.toLoc).toFunctor.obj M.obj) :
    (fiber D x).map (homMk (X := L) (Y := M) a b φ) =
      L.obj.map (eqToHom (map_point x a).symm) ≫ φ.app (point x k) ≫
        M.obj.map (eqToHom (map_point x b)) :=
  desc_map_homMk (evaluationCocone D x) a b φ

section LevelMap

variable {G : I ⥤ SSet.{u}} (f : F ⟶ G)

omit [IsCofilteredOrEmpty I] in
/-- A level map takes each selected point to the point of the image vertex. -/
@[simp] theorem map_point_app (i : Iᵒᵖ) :
    (FundamentalGroupoid.map (SSet.toTop.map (f.app i.unop)).hom).obj (point x i) =
      point (F := G) ((Functor.sectionsFunctor I).map
        (Functor.whiskerRight f (SSet.evaluation.obj (op ⦋0⦌))) x) i :=
  congrArg FundamentalGroupoid.mk (SSet.toTop_map_toTopPoint _ _)

/-- Pulling back a system and evaluating it computes its fibre at the image vertices. -/
def pullbackCompFiberIso :
    pullback D f ⋙ fiber D x ≅ fiber D (F := G) ((Functor.sectionsFunctor I).map
      (Functor.whiskerRight f (SSet.evaluation.obj (op ⦋0⦌))) x) :=
  isoOfStages (fun L ↦ L.obj.mapIso (eqToIso (map_point_app x f L.stage))) (by
    intro i L M φ
    dsimp only [Functor.comp_map, Functor.mapIso, eqToIso]
    erw [pullback_map_ofStage_map D f i.unop φ, fiber_map_ofStage_map, fiber_map_ofStage_map]
    exact (φ.naturality _).symm) (by
    intro i j a L
    dsimp only [Functor.comp_map, Functor.mapIso, eqToIso]
    erw [pullback_map_ιCompIso_hom_app D f a L, Functor.map_comp,
      fiber_map_ofStage_map, fiber_map_ιCompIso_hom_app, fiber_map_ιCompIso_hom_app]
    obtain ⟨h, e⟩ := pullback_naturality_eqToHom D f a L
    erw [e, eqToHom_app, Functor.comp_map]
    repeat erw [eqToHom_map]
    repeat erw [eqToHom_trans])

/-- The component is transport by the equality of the realized vertices. -/
@[simp] theorem pullbackCompFiberIso_hom_app (L : OnDiagram G D) :
    (pullbackCompFiberIso D x f).hom.app L = L.obj.map (eqToHom (map_point_app x f L.stage)) := by
  unfold pullbackCompFiberIso
  generalize_proofs
  erw [isoOfStages_hom_app]
  · rfl
  · assumption

/-- The inverse component transports along the reverse equality of realized vertices. -/
@[simp] theorem pullbackCompFiberIso_inv_app (L : OnDiagram G D) :
    (pullbackCompFiberIso D x f).inv.app L =
      L.obj.map (eqToHom (map_point_app x f L.stage).symm) := by
  unfold pullbackCompFiberIso
  generalize_proofs
  erw [isoOfStages_inv_app]
  · rfl
  · assumption

end LevelMap

/-- Evaluating after returning from a restriction evaluates at the restricted vertices. -/
def fromReindexCompFiberIso {J : Type*} [Category* J] [IsCofilteredOrEmpty J] (H : J ⥤ I) :
    fromReindex F D H ⋙ fiber D x ≅ fiber D (F := H ⋙ F) (H.sectionsPrecomp x) :=
  isoOfStages (fun _ ↦ Iso.refl _) (by
    intro i L M φ
    dsimp only [Iso.refl, Functor.comp_map]
    erw [Category.comp_id, Category.id_comp, fromReindex_map_ofStage_map F D H i.unop φ,
      fiber_map_ofStage_map, fiber_map_ofStage_map]
    rfl) (by
    intro i j a L
    dsimp only [Iso.refl, Functor.comp_map]
    erw [Category.comp_id, Category.id_comp, fromReindex_map_ιCompIso_hom_app F D H a L,
      fiber_map_ιCompIso_hom_app, fiber_map_ιCompIso_hom_app]
    rfl)

/-- The reindexing comparison acts by the identity on every fibre. -/
@[simp] theorem fromReindexCompFiberIso_hom_app {J : Type*} [Category* J]
    [IsCofilteredOrEmpty J] (H : J ⥤ I) (L : OnDiagram (H ⋙ F) D) :
    (fromReindexCompFiberIso D x H).hom.app L = 𝟙 (L.obj.obj (point x (H.op.obj L.stage))) := by
  unfold fromReindexCompFiberIso
  generalize_proofs _ _ hstage hcomp
  erw [isoOfStages_hom_app _ hstage hcomp]
  rfl

/-- The inverse reindexing comparison also acts by the identity on every fibre. -/
@[simp] theorem fromReindexCompFiberIso_inv_app {J : Type*} [Category* J]
    [IsCofilteredOrEmpty J] (H : J ⥤ I) (L : OnDiagram (H ⋙ F) D) :
    (fromReindexCompFiberIso D x H).inv.app L = 𝟙 (L.obj.obj (point x (H.op.obj L.stage))) := by
  unfold fromReindexCompFiberIso
  generalize_proofs _ _ hstage hcomp
  erw [isoOfStages_inv_app _ hstage hcomp]
  rfl

omit [IsCofilteredOrEmpty I] in
private theorem nonempty_point_iso (i : Iᵒᵖ) [(F.obj i.unop).IsPreconnected]
    (y : FundamentalGroupoid |F.obj i.unop|) :
    Nonempty (point x i ≅ y) := by
  obtain ⟨p⟩ := (F.obj i.unop).joined_toTop (point x i).as y.as
  exact ⟨asIso (Path.Homotopic.Quotient.mk p : point x i ⟶ y)⟩

variable [∀ i, (F.obj i).IsPreconnected]

/-- On connected levels, transport from the selected vertex determines every
component of a morphism of local systems. -/
instance faithful_fiber : (fiber D x).Faithful := by
  apply faithful_desc
  intro i
  constructor
  intro L M f g h
  apply NatTrans.ext
  funext y
  obtain ⟨e⟩ := nonempty_point_iso x i y
  exact NatTrans.app_eq_of_iso f g e h

/-- A map of local systems on a diagram of connected simplicial sets is invertible
as soon as its fibre map at a compatible vertex is invertible. -/
instance reflectsIsomorphisms_fiber : (fiber D x).ReflectsIsomorphisms where
  reflects {L M} f hf := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [fiber, desc_map_homMk, isIso_comp_left_iff, isIso_comp_right_iff] at hf
    have : IsIso φ := by
      refine (NatTrans.isIso_iff_isIso_app φ).mpr ?_
      intro y
      obtain ⟨e⟩ := nonempty_point_iso x k y
      exact (NatTrans.isIso_app_iff_of_iso φ e).mp hf
    rw [homMk_eq_ιCompIso_comp]
    infer_instance

end Evaluation

section Presentation

variable {I : Type u} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SSet.{u})

private abbrev transport :=
  (eqToHom (presentation_eq D F)).toFunctor

private theorem ofStage_comp_transport (i : I) :
    ofStage F D i ⋙ transport D F = Pro.TwoColimit.ι (levelLocalSystems D) F i := by
  have aux {P Q : LocallyDiscrete Iᵒᵖ ⥤ᵖ Cat.{max u v, max u w v}} (h : P = Q) :
      HEq (ι P (op i) ⋙ (eqToHom (congrArg
        (fun R ↦ Cat.of (FilteredTwoColimit R)) h)).toFunctor) (ι Q (op i)) := by
    subst Q
    exact heq_of_eq (Functor.comp_id _)
  exact eq_of_heq (aux (F.op.toPseudofunctor_comp_toPseudofunctor' (levelLocalSystems D)))

/-- The presentation equivalence sends the stage inclusion to the corresponding inclusion
followed by the equivalence for the pro-object. -/
@[simp] theorem ofStage_comp_presentationEquiv (i : I) :
    ofStage F D i ⋙ (presentationEquiv D F).functor =
      Pro.TwoColimit.ι (levelLocalSystems D) F i ⋙ (mkEquiv F).functor :=
  congrArg (· ⋙ (mkEquiv F).functor) (ofStage_comp_transport D F i)

/-- A representative goes to the corresponding object of the pro-object's local systems. -/
@[simp] theorem presentationEquiv_functor_obj_ofStage_obj (i : I)
    (L : FundamentalGroupoid |F.obj i| ⥤ D) :
    (presentationEquiv D F).functor.obj ((ofStage F D i).obj L) =
      (mkEquiv F).functor.obj ((Pro.TwoColimit.ι (levelLocalSystems D) F i).obj L) :=
  Functor.congr_obj (ofStage_comp_presentationEquiv D F i) L

/-- On a stage morphism the presentation equivalence applies the same stage inclusion,
with the endpoints identified by the object formula. -/
@[simp] theorem presentationEquiv_functor_map_ofStage_map (i : I)
    {L M : FundamentalGroupoid |F.obj i| ⥤ D} (φ : L ⟶ M) :
    (presentationEquiv D F).functor.map ((ofStage F D i).map φ) =
      eqToHom (presentationEquiv_functor_obj_ofStage_obj D F i L) ≫
        (mkEquiv F).functor.map ((Pro.TwoColimit.ι (levelLocalSystems D) F i).map φ) ≫
        eqToHom (presentationEquiv_functor_obj_ofStage_obj D F i M).symm :=
  Functor.congr_hom (ofStage_comp_presentationEquiv D F i) φ

private theorem isCanonical_transport_map {i j : Iᵒᵖ} (a : i ⟶ j)
    (L : FundamentalGroupoid |F.obj i.unop| ⥤ D) :
    IsCanonical ((transport D F).map ((ιCompIso (F := diagram F D) a).hom.app L)) := by
  have aux {P : LocallyDiscrete Iᵒᵖ ⥤ᵖ Cat.{max u v, max u w v}}
      {K : Iᵒᵖ ⥤ Cat.{max u v, max u w v}} (h : P = K.toPseudofunctor')
      (X : P.obj (.mk i)) :
      IsCanonical ((eqToHom (congrArg (fun R ↦ Cat.of (FilteredTwoColimit R)) h)).toFunctor.map
        ((ιCompIso (F := P) a).hom.app X)) := by
    subst P
    exact isCanonical_ιCompIso_hom_app a X
  exact aux (F.op.toPseudofunctor_comp_toPseudofunctor' (levelLocalSystems D)) L

variable {J : Type u} [SmallCategory J] [IsCofiltered J]
  {F : I ⥤ SSet.{u}} {G : J ⥤ SSet.{u}}

-- Keep the stage identifications abstract so the proof can eliminate both equalities
-- before applying the pullback formula, without reducing casts between colimits.
private def stageComparison (p : Pro.mk F ⟶ Pro.mk G) {i : I} {j : J}
    (g : F.obj i ⟶ G.obj j) (hg : Pro.π F i ≫ Pro.const.map g = p ≫ Pro.π G j)
    {A B : (FundamentalGroupoid |G.obj j| ⥤ D) ⥤ Pro.TwoColimit (levelLocalSystems D) F}
    (hA : A = Pro.TwoColimit.ι (levelLocalSystems D) G j ⋙ Pro.TwoColimit.pullback _ p)
    (hB : B = Pro.TwoColimit.stageMapFunctor (Ψ := levelLocalSystems D) g) :
    { e : A ≅ B // ∀ L, IsCanonical (e.hom.app L) } := by
  subst A B
  exact ⟨Pro.TwoColimit.ιCompPullbackIso p g hg,
    Pro.TwoColimit.isCanonical_ιCompPullbackIso_hom_app (Ψ := levelLocalSystems D) p g hg⟩

-- Naturality for changes of stage follows from uniqueness of parallel canonical maps.
private def isoOfCanonicalStages (A B : OnDiagram G D ⥤ Pro.TwoColimit (levelLocalSystems D) F)
    (e : ∀ j, { c : ofStage G D j ⋙ A ≅ ofStage G D j ⋙ B //
      ∀ L, IsCanonical (c.hom.app L) })
    (hA : ∀ {i j : Jᵒᵖ} (a : i ⟶ j) L, IsCanonical (A.map
      ((ιCompIso (F := diagram G D) a).hom.app L)))
    (hB : ∀ {i j : Jᵒᵖ} (a : i ⟶ j) L, IsCanonical (B.map
      ((ιCompIso (F := diagram G D) a).hom.app L))) :
    { c : A ≅ B // ∀ L, IsCanonical (c.hom.app L) } := by
  refine ⟨isoOfStages (fun L ↦ (e L.stage.unop).val.app L.obj)
    (fun i _ _ φ ↦ (e i.unop).val.hom.naturality φ)
    (fun {i j} a L ↦ IsCanonical.eq
      ((hA a L).comp ((e i.unop).property L)) (((e j.unop).property _).comp (hB a L))), ?_⟩
  intro L
  rw [isoOfStages_hom_app]
  exact (e L.stage.unop).property L.obj

private def presentationComparison (p : Pro.mk F ⟶ Pro.mk G)
    (T : OnDiagram G D ⥤ OnDiagram F D)
    (k : J → I) (g : ∀ j, F.obj (k j) ⟶ G.obj j)
    (hg : ∀ j, Pro.π F (k j) ≫ Pro.const.map (g j) = p ≫ Pro.π G j)
    (hs : ∀ j, ofStage G D j ⋙ T ⋙ transport D F =
      Pro.TwoColimit.stageMapFunctor (Ψ := levelLocalSystems D) (g j))
    (hT : ∀ {i j : Jᵒᵖ} (a : i ⟶ j) L, IsCanonical ((T ⋙ transport D F).map
      ((ιCompIso (F := diagram G D) a).hom.app L))) :
    { c : transport D G ⋙ Pro.TwoColimit.pullback _ p ≅ T ⋙ transport D F //
      ∀ L, IsCanonical (c.hom.app L) } := by
  refine isoOfCanonicalStages D _ _ (fun j ↦ ?_) (fun a L ↦ ?_) hT
  · exact stageComparison D p (g j) (hg j)
      (congrArg (· ⋙ Pro.TwoColimit.pullback _ p) (ofStage_comp_transport D G j)) (hs j)
  · exact Pro.TwoColimit.isCanonical_pullback_map p (isCanonical_transport_map D G a L)

-- Pass from the given presentations to the chosen presentations of the pro-objects.
-- Existence suffices since parallel canonical maps are equal. This also keeps the
-- component proofs independent of reductions through the presentation equalities.
private theorem exists_toProComparison (p : Pro.mk F ⟶ Pro.mk G)
    (T : OnDiagram G D ⥤ OnDiagram F D)
    (c : { e : transport D G ⋙ Pro.TwoColimit.pullback _ p ≅ T ⋙ transport D F //
      ∀ L, IsCanonical (e.hom.app L) }) :
    ∃ e : T ⋙ (presentationEquiv D F).functor ≅
        (presentationEquiv D G).functor ⋙ LocalSystem.pullback p,
      ∀ L, IsCanonical (e.hom.app L) := by
  rw [presentationEquiv_functor, presentationEquiv_functor, mkEquiv_functor, mkEquiv_functor,
    LocalSystem.pullback_eq]
  refine ⟨Functor.isoWhiskerRight c.val.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (transport D G)
      ((Pro.TwoColimit.pullbackComp (Pro.mk F).mkDiagramIso.hom p).symm ≪≫
        Pro.TwoColimit.pullbackCongr (by simp) ≪≫ Pro.TwoColimit.pullbackComp
          ((Pro.mk F).mkDiagramIso.hom ≫ p ≫ (Pro.mk G).mkDiagramIso.inv)
          (Pro.mk G).mkDiagramIso.hom) ≪≫ (Functor.associator _ _ _).symm, ?_⟩
  intro L
  have hc := IsCanonical.inv (e := c.val.app L) (c.property L)
  have hp := IsCanonical.inv (e := (Pro.TwoColimit.pullbackComp (Ψ := levelLocalSystems D)
    (Pro.mk F).mkDiagramIso.hom p).app ((transport D G).obj L))
    (Pro.TwoColimit.isCanonical_pullbackComp_hom_app _ _ _)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Iso.symm_hom, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  exact (Pro.TwoColimit.isCanonical_pullback_map _ hc).comp (hp.comp
    ((Pro.TwoColimit.isCanonical_pullbackCongr_hom_app _ _).comp
      (Pro.TwoColimit.isCanonical_pullbackComp_hom_app _ _ _)))

private theorem isCanonical_transport_map_ofStage_comp {i : I}
    {L M : FundamentalGroupoid |F.obj i| ⥤ D} {X : OnDiagram F D} (h : L = M)
    (φ : (ofStage F D i).obj M ⟶ X) (hφ : IsCanonical ((transport D F).map φ)) :
    IsCanonical ((transport D F).map ((ofStage F D i).map (eqToHom h) ≫ φ)) := by
  subst M
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hφ

private theorem isCanonical_transport_map_pullback {G : I ⥤ SSet.{u}} (f : F ⟶ G)
    {i j : Iᵒᵖ} (a : i ⟶ j) (L : FundamentalGroupoid |G.obj i.unop| ⥤ D) :
    IsCanonical ((pullback D f ⋙ transport D F).map
      ((ιCompIso (F := diagram G D) a).hom.app L)) := by
  obtain ⟨h, e⟩ := pullback_naturality_eqToHom D f a L
  erw [Functor.comp_map, pullback_map_ιCompIso_hom_app D f a L, e]
  exact isCanonical_transport_map_ofStage_comp D (i := j.unop) h _
    (isCanonical_transport_map D F a
      (FundamentalGroupoid.map (SSet.toTop.map (f.app i.unop)).hom ⋙ L))

private theorem exists_pullbackCompPresentationEquivIso {G : I ⥤ SSet.{u}} (f : F ⟶ G) :
    ∃ e : pullback D f ⋙ (presentationEquiv D F).functor ≅
      (presentationEquiv D G).functor ⋙ LocalSystem.pullback (Pro.lim.map f),
      ∀ L, IsCanonical (e.hom.app L) := by
  apply exists_toProComparison
  refine presentationComparison D (Pro.lim.map f) (pullback D f) id f.app
    (fun i ↦ (Pro.lim_map_π f i).symm) ?_ ?_
  · intro i
    unfold Pro.TwoColimit.stageMapFunctor
    erw [← ofStage_comp_transport D F i]
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro L M φ
    dsimp only [Functor.comp_map]
    erw [pullback_map_ofStage_map D f i φ, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  · exact fun a L ↦ isCanonical_transport_map_pullback D f a L

/-- Pullback along a level map agrees under the presentation equivalences with pullback
along the induced pro-morphism. -/
def pullbackCompPresentationEquivIso {G : I ⥤ SSet.{u}} (f : F ⟶ G) :
    pullback D f ⋙ (presentationEquiv D F).functor ≅
      (presentationEquiv D G).functor ⋙ LocalSystem.pullback (Pro.lim.map f) :=
  (exists_pullbackCompPresentationEquivIso D f).choose

/-- The presentation comparison for pullback along a level map has canonical components. -/
@[simp, grind ←]
theorem isCanonical_pullbackCompPresentationEquivIso_hom_app {G : I ⥤ SSet.{u}} (f : F ⟶ G)
    (L : OnDiagram G D) :
    IsCanonical ((pullbackCompPresentationEquivIso D f).hom.app L) :=
  (exists_pullbackCompPresentationEquivIso D f).choose_spec L

private theorem exists_fromReindexCompPresentationEquivIso (F : I ⥤ SSet.{u}) (H : J ⥤ I) :
    ∃ e : fromReindex F D H ⋙ (presentationEquiv D F).functor ≅
      (presentationEquiv D (H ⋙ F)).functor ⋙ LocalSystem.pullback (Pro.reindex H F),
      ∀ L, IsCanonical (e.hom.app L) := by
  apply exists_toProComparison
  refine presentationComparison D (Pro.reindex H F) (fromReindex F D H) H.obj (fun _ ↦ 𝟙 _)
    (fun j ↦ by rw [Pro.const.map_id, Category.comp_id, Pro.reindex_π]) ?_ ?_
  · intro j
    unfold Pro.TwoColimit.stageMapFunctor
    erw [op_id, CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_comp,
      ← ofStage_comp_transport D F]
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro L M φ
    dsimp only [Functor.comp_map]
    erw [fromReindex_map_ofStage_map F D H j φ, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  · intro i j a L
    erw [Functor.comp_map, fromReindex_map_ιCompIso_hom_app F D H a L]
    exact isCanonical_transport_map D F _ _

/-- Returning from a restriction agrees under the presentation equivalences with
pullback along the reindexing morphism of pro-objects. -/
def fromReindexCompPresentationEquivIso (F : I ⥤ SSet.{u}) (H : J ⥤ I) :
    fromReindex F D H ⋙ (presentationEquiv D F).functor ≅
      (presentationEquiv D (H ⋙ F)).functor ⋙ LocalSystem.pullback (Pro.reindex H F) :=
  (exists_fromReindexCompPresentationEquivIso D F H).choose

/-- The presentation comparison for reindexing has canonical components. -/
@[simp, grind ←]
theorem isCanonical_fromReindexCompPresentationEquivIso_hom_app (F : I ⥤ SSet.{u}) (H : J ⥤ I)
    (L : OnDiagram (H ⋙ F) D) :
    IsCanonical ((fromReindexCompPresentationEquivIso D F H).hom.app L) :=
  (exists_fromReindexCompPresentationEquivIso D F H).choose_spec L

end Presentation

end OnDiagram

section Fiber

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {F : I ⥤ SSet.{u}} (x : Vertices F)

/-- The fibre of a local system on the pro-object at a compatible family of vertices
of the given presentation. -/
-- Exposed so the component formulas for ofStageCompFiberIso have matching endpoints.
@[expose] def fiber : LocalSystem D (Pro.mk F) ⥤ D :=
  (OnDiagram.presentationEquiv D F).inverse ⋙ OnDiagram.fiber D x

/-- The fibre evaluates the representative returned by the presentation equivalence. -/
theorem fiber_eq :
    fiber D x = (OnDiagram.presentationEquiv D F).inverse ⋙ OnDiagram.fiber D x := (rfl)

/-- For systems coming from stage `i`, the fibre on the pro-object is naturally
isomorphic to evaluation at the selected vertex of that stage. -/
def ofStageCompFiberIso (i : I) :
    OnDiagram.ofStage F D i ⋙ (OnDiagram.presentationEquiv D F).functor ⋙ fiber D x ≅
      (CategoryTheory.evaluation _ D).obj (OnDiagram.point x (op i)) :=
  Functor.isoWhiskerLeft (OnDiagram.ofStage F D i)
    ((OnDiagram.presentationEquiv D F).funInvIdAssoc (OnDiagram.fiber D x)) ≪≫
      ιCompDescIso (OnDiagram.evaluationCocone D x) (op i)

/-- The stage comparison evaluates the inverse unit at the representative. -/
@[simp] theorem ofStageCompFiberIso_hom_app (i : I) (L : FundamentalGroupoid |F.obj i| ⥤ D) :
    (ofStageCompFiberIso D x i).hom.app L =
      (OnDiagram.fiber D x).map ((OnDiagram.presentationEquiv D F).unitInv.app
        ((OnDiagram.ofStage F D i).obj L)) := by
  unfold ofStageCompFiberIso fiber
  -- Keep the presentation equivalence abstract while identifying the stage endpoints.
  generalize OnDiagram.presentationEquiv D F = e
  erw [Iso.trans_hom, NatTrans.comp_app, ιCompDescIso_hom_app, Category.comp_id]
  exact CategoryTheory.Equivalence.funInvIdAssoc_hom_app e
    (OnDiagram.fiber D x) ((OnDiagram.ofStage F D i).obj L)

/-- The inverse stage comparison evaluates the unit at the representative. -/
@[simp] theorem ofStageCompFiberIso_inv_app (i : I) (L : FundamentalGroupoid |F.obj i| ⥤ D) :
    (ofStageCompFiberIso D x i).inv.app L =
      (OnDiagram.fiber D x).map ((OnDiagram.presentationEquiv D F).unit.app
        ((OnDiagram.ofStage F D i).obj L)) := by
  unfold ofStageCompFiberIso fiber
  generalize OnDiagram.presentationEquiv D F = e
  erw [Iso.trans_inv, NatTrans.comp_app, ιCompDescIso_inv_app, Category.id_comp]
  exact CategoryTheory.Equivalence.funInvIdAssoc_inv_app e
    (OnDiagram.fiber D x) ((OnDiagram.ofStage F D i).obj L)

/-- Pullback along the pro-morphism induced by a level map computes the fibre at
the image of the compatible vertices. -/
@[simps! hom_app inv_app]
def pullbackCompFiberIso {G : I ⥤ SSet.{u}} (f : F ⟶ G) :
    pullback (Pro.lim.map f) ⋙ fiber D x ≅ fiber D (F := G) ((Functor.sectionsFunctor I).map
      (Functor.whiskerRight f (SSet.evaluation.obj (op ⦋0⦌))) x) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (CatCommSq.vInv (OnDiagram.pullback D f)
      (OnDiagram.presentationEquiv D G) (OnDiagram.presentationEquiv D F)
      (pullback (Pro.lim.map f)) ⟨OnDiagram.pullbackCompPresentationEquivIso D f⟩).iso
      (OnDiagram.fiber D x) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (OnDiagram.presentationEquiv D G).inverse
      (OnDiagram.pullbackCompFiberIso D x f)

/-- Pullback along the reindexing morphism computes the fibre at the restricted vertices. -/
@[simps! hom_app inv_app]
def reindexCompFiberIso {J : Type u} [SmallCategory J] [IsCofiltered J] (H : J ⥤ I) :
    pullback (Pro.reindex H F) ⋙ fiber D x ≅ fiber D (F := H ⋙ F) (H.sectionsPrecomp x) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (CatCommSq.vInv (OnDiagram.fromReindex F D H)
      (OnDiagram.presentationEquiv D (H ⋙ F)) (OnDiagram.presentationEquiv D F)
      (pullback (Pro.reindex H F)) ⟨OnDiagram.fromReindexCompPresentationEquivIso D F H⟩).iso
      (OnDiagram.fiber D x) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft
      (OnDiagram.presentationEquiv D (H ⋙ F)).inverse (OnDiagram.fromReindexCompFiberIso D x H)

variable [∀ i, (F.obj i).IsPreconnected]

/-- The fibre at a compatible vertex detects equality of maps on connected levels. -/
instance faithful_fiber : (fiber D x).Faithful := by
  unfold fiber
  infer_instance

/-- The fibre at a compatible vertex detects isomorphisms on connected levels. -/
instance reflectsIsomorphisms_fiber : (fiber D x).ReflectsIsomorphisms := by
  unfold fiber
  infer_instance

end Fiber

end TauCeti.ProSSet.LocalSystem
