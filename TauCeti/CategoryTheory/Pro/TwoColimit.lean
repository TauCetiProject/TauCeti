/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Hom
public import TauCeti.CategoryTheory.Pro.Reindex
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Strict

/-!
# Presheaves of categories on pro-objects

Let `Ψ : Cᵒᵖ ⥤ Cat` be a strict presheaf of categories on `C`, and let `F : I ⥤ C` be a small
cofiltered diagram presenting the pro-object `Pro.mk F`. The category
`TauCeti.Pro.TwoColimit Ψ F` is the filtered 2-colimit of the categories `Ψ (F i)` along the
transition functors `Ψ (F a)`: an object is an object of `Ψ (F i)` at some stage `i`, and a
morphism is a morphism at a common later stage, up to equality at a still later stage. For
instance, when `Ψ X` is the category of local systems on `X`, this is the category of local systems
on the pro-object, given at one level and identified with its pullbacks to later levels.

The construction is contravariantly functorial in morphisms of pro-objects, not only in levelwise
maps of diagrams. A morphism `f : Pro.mk F ⟶ Pro.mk F'` has, for each stage `j` of `F'`, a stage
map `g : F.obj i ⟶ F'.obj j` representing the coordinate `f ≫ π F' j`, unique up to the transition
maps of `F`. The pullback functor `TauCeti.Pro.TwoColimit.pullback Ψ f` sends the stage `j` of
`F'` through `Ψ g` to the stage `i` of `F` (`TauCeti.Pro.TwoColimit.ιCompPullbackIso`). It is
independent of the representatives, because all the identifications between them are canonical in
the sense of `TauCeti.CategoryTheory.FilteredTwoColimit.IsCanonical`. Pullback is compatible with
identities and composition up to natural isomorphism, so an isomorphism of pro-objects induces an
equivalence of the 2-colimits (`TauCeti.Pro.TwoColimit.equivOfIso`): the category depends only on
the pro-object, not on its presentation. For the constant diagram on `A` the category is `Ψ A`
(`TauCeti.Pro.TwoColimit.constEquiv`).

## Main definitions

* `TauCeti.Pro.TwoColimit Ψ F`: the 2-colimit of `Ψ` along a presentation `F`.
* `TauCeti.Pro.TwoColimit.ι Ψ F i`: the functor from the stage `i`.
* `TauCeti.Pro.TwoColimit.stageMapIso`: the functors `Ψ T ⥤ TwoColimit Ψ F` given by two stage
  maps that represent the same morphism `Pro.mk F ⟶ Pro.const.obj T` are isomorphic.
* `TauCeti.Pro.TwoColimit.pullback Ψ f`: pullback along a morphism of pro-objects.
* `TauCeti.Pro.TwoColimit.pullbackId`, `TauCeti.Pro.TwoColimit.pullbackComp`: its
  compatibility with identities and composition.
* `TauCeti.Pro.TwoColimit.equivOfIso`: the equivalence induced by an isomorphism of pro-objects.
* `TauCeti.Pro.TwoColimit.constEquiv`: the 2-colimit of a constant diagram, whose inverse is
  realized by every stage functor (`TauCeti.Pro.TwoColimit.ιIsoConstEquivInverse`).

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, Trans. Amer. Math.
  Soc. 353 (2001), §§4–6, for local systems on pro-spaces.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7, for filtered 2-colimits of categories.
-/

public section

noncomputable section

universe v₂ u₂ v₁ u₁

namespace TauCeti.Pro

open _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open TauCeti.CategoryTheory TauCeti.CategoryTheory.FilteredTwoColimit

variable {C : Type u₁} [Category.{v₁} C] (Ψ : Cᵒᵖ ⥤ Cat.{v₂, u₂})
variable {I : Type v₁} [SmallCategory I] [IsCofiltered I]
  {J : Type v₁} [SmallCategory J] [IsCofiltered J]
  {L : Type v₁} [SmallCategory L] [IsCofiltered L]

/-- The 2-colimit of a presheaf of categories `Ψ` along a cofiltered diagram `F`: the filtered
2-colimit of the categories `Ψ (F i)` along the functors `Ψ (F a)`. It depends only on the
pro-object `Pro.mk F` up to equivalence (`TauCeti.Pro.TwoColimit.equivOfIso`). -/
abbrev TwoColimit (F : I ⥤ C) : Type _ :=
  FilteredTwoColimit (F.op ⋙ Ψ).toPseudofunctor'

namespace TwoColimit

/-- The functor from the category at the stage `i` to the 2-colimit. -/
abbrev ι (F : I ⥤ C) (i : I) : Ψ.obj (op (F.obj i)) ⥤ TwoColimit Ψ F :=
  FilteredTwoColimit.ι (F.op ⋙ Ψ).toPseudofunctor' (op i)

variable {Ψ}

/-- The functor `Ψ T ⥤ TwoColimit Ψ F` given by a stage map `F.obj i ⟶ T`, through `Ψ` and the
stage `i`. -/
abbrev stageMapFunctor {F : I ⥤ C} {T : C} {i : I} (g : F.obj i ⟶ T) :
    Ψ.obj (op T) ⥤ TwoColimit Ψ F :=
  (Ψ.map g.op).toFunctor ⋙ ι Ψ F i

/-- The isomorphism between the functors given by two stage maps that agree at a common earlier
stage `k`. -/
private def stageMapIsoOfEq {F : I ⥤ C} {T : C} {i i' k : I} (g : F.obj i ⟶ T) (g' : F.obj i' ⟶ T)
    (c : k ⟶ i) (c' : k ⟶ i') (hc : F.map c ≫ g = F.map c' ≫ g') :
    stageMapFunctor (Ψ := Ψ) g ≅ stageMapFunctor g' :=
  isoWhiskerLeft _ (ιCompIso (F := (F.op ⋙ Ψ).toPseudofunctor') c.op).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      -- The functor of a composite in `Cat` is the composite functor (`Cat.Hom.comp_toFunctor`,
      -- which holds by definition), so `Ψ.map_comp` gives equations of composite functors.
      isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor
        (by rw [← Ψ.map_comp, ← Ψ.map_comp, ← op_comp, ← op_comp, hc] :
          Ψ.map g.op ≫ Ψ.map (F.map c).op = Ψ.map g'.op ≫ Ψ.map (F.map c').op))) (ι Ψ F k) ≪≫
        Functor.associator _ _ _ ≪≫
          isoWhiskerLeft _ (ιCompIso (F := (F.op ⋙ Ψ).toPseudofunctor') c'.op)

/-- The components of `stageMapIsoOfEq` are canonical. -/
private theorem isCanonical_stageMapIsoOfEq_hom_app {F : I ⥤ C} {T : C} {i i' k : I}
    (g : F.obj i ⟶ T) (g' : F.obj i' ⟶ T) (c : k ⟶ i) (c' : k ⟶ i')
    (hc : F.map c ≫ g = F.map c' ≫ g') (A : Ψ.obj (op T)) :
    IsCanonical ((stageMapIsoOfEq g g' c c' hc).hom.app A) :=
  -- The components of a composite of whiskered isomorphisms are, by definition, the composites
  -- of the components; those of the associators are identities.
  (isCanonical_ιCompIso_inv_app _ _).comp ((isCanonical_id _).comp
    ((isCanonical_ι_map_eqToHom_app (K := F.op ⋙ Ψ) (j := op k)
      (h := by rw [← Ψ.map_comp, ← Ψ.map_comp, ← op_comp, ← op_comp, hc]) A).comp
        ((isCanonical_id _).comp (isCanonical_ιCompIso_hom_app _ _))))

/-- **Independence of the stage.** Two stage maps `g : F.obj i ⟶ T` and `g' : F.obj i' ⟶ T` that
represent the same morphism `Pro.mk F ⟶ Pro.const.obj T` induce isomorphic functors
`Ψ T ⥤ TwoColimit Ψ F`. The isomorphism is canonical
(`TauCeti.Pro.TwoColimit.isCanonical_stageMapIso_hom_app`). -/
def stageMapIso {F : I ⥤ C} {T : C} {i i' : I} (g : F.obj i ⟶ T) (g' : F.obj i' ⟶ T)
    (h : π F i ≫ const.map g = π F i' ≫ const.map g') :
    stageMapFunctor (Ψ := Ψ) g ≅ stageMapFunctor g' :=
  stageMapIsoOfEq g g' _ _
    ((π_comp_const_map_eq_iff F g g').1 h).choose_spec.choose_spec.choose_spec

/-- The components of `TauCeti.Pro.TwoColimit.stageMapIso` are canonical. -/
@[simp, grind ←]
theorem isCanonical_stageMapIso_hom_app {F : I ⥤ C} {T : C} {i i' : I} (g : F.obj i ⟶ T)
    (g' : F.obj i' ⟶ T) (h : π F i ≫ const.map g = π F i' ≫ const.map g')
    (A : Ψ.obj (op T)) : IsCanonical ((stageMapIso g g' h).hom.app A) :=
  isCanonical_stageMapIsoOfEq_hom_app _ _ _ _ _ _

/-- The stage functor at `i` is the functor given by the identity of `F.obj i`. -/
def ιIsoStageMapFunctor (F : I ⥤ C) (i : I) :
    ι Ψ F i ≅ stageMapFunctor (Ψ := Ψ) (𝟙 (F.obj i)) :=
  eqToIso (by
    unfold stageMapFunctor
    rw [op_id, Ψ.map_id, Cat.Hom.id_toFunctor, Functor.id_comp])

/-- The components of `TauCeti.Pro.TwoColimit.ιIsoStageMapFunctor` are canonical. -/
@[simp, grind ←]
theorem isCanonical_ιIsoStageMapFunctor_hom_app (F : I ⥤ C) (i : I) (A : Ψ.obj (op (F.obj i))) :
    IsCanonical ((ιIsoStageMapFunctor (Ψ := Ψ) F i).hom.app A) := by
  rw [ιIsoStageMapFunctor, eqToIso.hom, eqToHom_app]
  exact isCanonical_eqToHom _

/-- The functor given by a composite of a stage map and a map of targets. -/
private def stageMapFunctorCompIso {F : I ⥤ C} {T T' : C} {i : I} (g : F.obj i ⟶ T) (t : T ⟶ T') :
    (Ψ.map t.op).toFunctor ⋙ stageMapFunctor (Ψ := Ψ) g ≅ stageMapFunctor (g ≫ t) :=
  -- As in `stageMapIsoOfEq`, `Ψ.map_comp` is an equation of composite functors.
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor (Ψ.map_comp t.op g.op).symm)) _

/-- The components of `stageMapFunctorCompIso` are canonical. -/
private theorem isCanonical_stageMapFunctorCompIso_hom_app {F : I ⥤ C} {T T' : C} {i : I}
    (g : F.obj i ⟶ T) (t : T ⟶ T') (A : Ψ.obj (op T')) :
    IsCanonical ((stageMapFunctorCompIso (Ψ := Ψ) g t).hom.app A) :=
  -- As in `isCanonical_stageMapIsoOfEq_hom_app`, the components are given by definition.
  (isCanonical_id _).comp (isCanonical_ι_map_eqToHom_app (K := F.op ⋙ Ψ) (j := op i)
    (h := congrArg Cat.Hom.toFunctor (Ψ.map_comp t.op g.op).symm) A)

/-- The image under a functor given by a stage map of an identity of objects is canonical. -/
@[grind ←]
theorem isCanonical_stageMapFunctor_map_eqToHom {F : I ⥤ C} {T : C} {i : I} (g : F.obj i ⟶ T)
    {A B : Ψ.obj (op T)} {h : A = B} :
    IsCanonical ((stageMapFunctor (Ψ := Ψ) g).map (eqToHom h)) := by
  rw [eqToHom_map]
  exact isCanonical_eqToHom _

section Pullback

variable {F : I ⥤ C} {F' : J ⥤ C} {F'' : L ⥤ C}

/-- A stage of `F` at which the coordinate `f ≫ π F' j` of `f` is represented. -/
private def repStage (f : mk F ⟶ mk F') (j : J) : I :=
  (exists_π_comp_const_map_eq F (f ≫ π F' j)).choose

/-- A stage map representing the coordinate `f ≫ π F' j` of `f`. -/
private def rep (f : mk F ⟶ mk F') (j : J) : F.obj (repStage f j) ⟶ F'.obj j :=
  (exists_π_comp_const_map_eq F (f ≫ π F' j)).choose_spec.choose

private theorem π_comp_const_map_rep (f : mk F ⟶ mk F') (j : J) :
    π F (repStage f j) ≫ const.map (rep f j) = f ≫ π F' j :=
  (exists_π_comp_const_map_eq F (f ≫ π F' j)).choose_spec.choose_spec

/-- The representatives of two coordinates of `f` are compatible with the transition maps of
`F'`. -/
private theorem π_comp_const_map_rep_comp (f : mk F ⟶ mk F') {j j' : J} (a : j' ⟶ j) :
    π F (repStage f j') ≫ const.map (rep f j' ≫ F'.map a) =
      π F (repStage f j) ≫ const.map (rep f j) := by
  rw [const.map_comp, ← Category.assoc, π_comp_const_map_rep, Category.assoc, π_naturality,
    π_comp_const_map_rep]

variable (Ψ) in
/-- The pseudo-cocone defining pullback along a morphism of pro-objects: the stage `j` of `F'`
goes to `TwoColimit Ψ F` through a stage map representing the coordinate `f ≫ π F' j`. -/
private def pullbackCocone (f : mk F ⟶ mk F') :
    Cocone (F'.op ⋙ Ψ).toPseudofunctor' (TwoColimit Ψ F) where
  app j := stageMapFunctor (rep f j.unop)
  iso {j j'} a := stageMapFunctorCompIso (rep f j'.unop) (F'.map a.unop) ≪≫
    stageMapIso _ _ (π_comp_const_map_rep_comp f a.unop)
  iso_comp_hom_app a b ab h X := by
    refine IsCanonical.eq ?_ ?_
    · exact (isCanonical_stageMapFunctorCompIso_hom_app _ _ _).comp
        (isCanonical_stageMapIso_hom_app _ _ _ _)
    · rw [toPseudofunctor'_compIso_hom]
      exact (isCanonical_stageMapFunctor_map_eqToHom _).comp
        (((isCanonical_stageMapFunctorCompIso_hom_app _ _ _).comp
          (isCanonical_stageMapIso_hom_app _ _ _ _)).comp
            ((isCanonical_stageMapFunctorCompIso_hom_app _ _ _).comp
              (isCanonical_stageMapIso_hom_app _ _ _ _)))

/-- The comparison isomorphisms of the pseudo-cocone defining pullback are canonical. -/
private theorem isCanonical_pullbackCocone_iso_hom_app (f : mk F ⟶ mk F') {j j' : Jᵒᵖ}
    (a : j ⟶ j') (A : Ψ.obj (op (F'.obj j.unop))) :
    IsCanonical (((pullbackCocone Ψ f).iso a).hom.app A) :=
  (isCanonical_stageMapFunctorCompIso_hom_app _ _ _).comp
    (isCanonical_stageMapIso_hom_app _ _ _ _)

variable (Ψ) in
/-- **Pullback along a morphism of pro-objects.** The functor `TwoColimit Ψ F' ⥤ TwoColimit Ψ F`
induced by `f : Pro.mk F ⟶ Pro.mk F'`. On the stage `j` of `F'` it is `Ψ g` followed by the stage
`i` of `F`, for any stage map `g : F.obj i ⟶ F'.obj j` representing `f ≫ π F' j`
(`TauCeti.Pro.TwoColimit.ιCompPullbackIso`). -/
def pullback (f : mk F ⟶ mk F') : TwoColimit Ψ F' ⥤ TwoColimit Ψ F :=
  desc (pullbackCocone Ψ f)

/-- Pullback sends canonical morphisms to canonical morphisms. -/
@[simp, grind ←]
theorem isCanonical_pullback_map (f : mk F ⟶ mk F') {X Y : TwoColimit Ψ F'} {φ : X ⟶ Y}
    (hφ : IsCanonical φ) : IsCanonical ((pullback Ψ f).map φ) := by
  obtain ⟨k, a, b, h, rfl⟩ := (isCanonical_iff φ).1 hφ
  rw [pullback, desc_map_homMk]
  exact (IsCanonical.inv (e := ((pullbackCocone Ψ f).iso a).app X.obj)
    (isCanonical_pullbackCocone_iso_hom_app f a X.obj)).comp
      ((isCanonical_stageMapFunctor_map_eqToHom _).comp
        (isCanonical_pullbackCocone_iso_hom_app f b Y.obj))

/-- The components of the restriction of pullback to a stage are canonical. -/
private theorem isCanonical_ιCompDescIso_hom_app (f : mk F ⟶ mk F') (j : Jᵒᵖ)
    (A : Ψ.obj (op (F'.obj j.unop))) :
    IsCanonical ((ιCompDescIso (pullbackCocone Ψ f) j).hom.app A) :=
  (congrArg IsCanonical (ιCompDescIso_hom_app (pullbackCocone Ψ f) j A)).mpr (isCanonical_id _)

/-- **Pullback on a stage.** On the stage `j` of `F'`, pullback along `f` is `Ψ g` followed by the
stage `i` of `F`, for every stage map `g : F.obj i ⟶ F'.obj j` that represents the coordinate
`f ≫ π F' j` of `f`. -/
def ιCompPullbackIso (f : mk F ⟶ mk F') {j : J} {i : I} (g : F.obj i ⟶ F'.obj j)
    (hg : π F i ≫ const.map g = f ≫ π F' j) :
    ι Ψ F' j ⋙ pullback Ψ f ≅ stageMapFunctor (Ψ := Ψ) g :=
  ιCompDescIso (pullbackCocone Ψ f) (op j) ≪≫
    stageMapIso _ _ ((π_comp_const_map_rep f j).trans hg.symm)

/-- The components of `TauCeti.Pro.TwoColimit.ιCompPullbackIso` are canonical. -/
@[simp, grind ←]
theorem isCanonical_ιCompPullbackIso_hom_app (f : mk F ⟶ mk F') {j : J} {i : I}
    (g : F.obj i ⟶ F'.obj j) (hg : π F i ≫ const.map g = f ≫ π F' j)
    (A : Ψ.obj (op (F'.obj j))) :
    IsCanonical ((ιCompPullbackIso f g hg).hom.app A) :=
  (isCanonical_ιCompDescIso_hom_app f (op j) A).comp (isCanonical_stageMapIso_hom_app _ _ _ _)

variable (Ψ F) in
/-- Pullback along the identity is the identity functor. -/
def pullbackId : pullback Ψ (𝟙 (mk F)) ≅ 𝟭 (TwoColimit Ψ F) :=
  (descUniqueIso (pullbackCocone Ψ (𝟙 (mk F))) (𝟭 _)
    (fun j ↦ ιIsoStageMapFunctor F j.unop ≪≫
      stageMapIso _ _ (by rw [const.map_id, Category.comp_id, π_comp_const_map_rep,
        Category.id_comp]))
    (fun _ _ a X ↦ IsCanonical.eq
      ((isCanonical_ιCompIso_hom_app _ _).comp
        ((isCanonical_ιIsoStageMapFunctor_hom_app _ _ _).comp
          (isCanonical_stageMapIso_hom_app _ _ _ _)))
      (((isCanonical_ιIsoStageMapFunctor_hom_app _ _ _).comp
        (isCanonical_stageMapIso_hom_app _ _ _ _)).comp
          (isCanonical_pullbackCocone_iso_hom_app _ a X)))).symm

/-- The value of the pullback of a composite on a stage, as a composite of pullbacks. -/
private def ιCompPullbackCompIso (f : mk F ⟶ mk F') (f' : mk F' ⟶ mk F'') (k : L) :
    ι Ψ F'' k ⋙ pullback Ψ f' ⋙ pullback Ψ f ≅ (pullbackCocone Ψ (f ≫ f')).app (op k) :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (ιCompDescIso _ (op k)) _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (ιCompDescIso _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor
          (Ψ.map_comp (rep f' k).op (rep f (repStage f' k)).op).symm)) _ ≪≫
          stageMapIso (rep f (repStage f' k) ≫ rep f' k) _ (by
            rw [const.map_comp, ← Category.assoc, π_comp_const_map_rep, Category.assoc,
              π_comp_const_map_rep, π_comp_const_map_rep, Category.assoc])

private theorem isCanonical_ιCompPullbackCompIso_hom_app (f : mk F ⟶ mk F')
    (f' : mk F' ⟶ mk F'') (k : L) (A : Ψ.obj (op (F''.obj k))) :
    IsCanonical ((ιCompPullbackCompIso f f' k).hom.app A) :=
  -- The components of the associators and of `ιCompDescIso` are identities.
  (isCanonical_id _).comp
    ((isCanonical_pullback_map f (isCanonical_ιCompDescIso_hom_app _ _ _)).comp
      ((isCanonical_id _).comp ((isCanonical_ιCompDescIso_hom_app _ _ _).comp
      ((isCanonical_id _).comp ((isCanonical_ι_map_eqToHom_app (K := F.op ⋙ Ψ)
        (j := op (repStage f (repStage f' k)))
        (h := congrArg Cat.Hom.toFunctor (Ψ.map_comp _ _).symm) A).comp
          (isCanonical_stageMapIso_hom_app _ _ _ _))))))

/-- Pullback along a composite is the composite of the pullbacks. -/
def pullbackComp (f : mk F ⟶ mk F') (f' : mk F' ⟶ mk F'') :
    pullback Ψ (f ≫ f') ≅ pullback Ψ f' ⋙ pullback Ψ f :=
  (descUniqueIso (pullbackCocone Ψ (f ≫ f')) (pullback Ψ f' ⋙ pullback Ψ f)
    (fun k ↦ ιCompPullbackCompIso f f' k.unop)
    (fun _ _ a X ↦ IsCanonical.eq
      ((isCanonical_pullback_map f
        (isCanonical_pullback_map f' (isCanonical_ιCompIso_hom_app _ _))).comp
          (isCanonical_ιCompPullbackCompIso_hom_app _ _ _ _))
      ((isCanonical_ιCompPullbackCompIso_hom_app _ _ _ _).comp
        (isCanonical_pullbackCocone_iso_hom_app _ a X)))).symm

/-- The components of `TauCeti.Pro.TwoColimit.pullbackId` are canonical. -/
@[simp, grind ←]
theorem isCanonical_pullbackId_hom_app (X : TwoColimit Ψ F) :
    IsCanonical ((pullbackId Ψ F).hom.app X) := by
  obtain ⟨i, A⟩ := X
  rw [pullbackId, Iso.symm_hom]
  refine (congrArg IsCanonical (descUniqueIso_inv_app _ _ _ _ A)).mpr (IsCanonical.inv
    (e := (ιIsoStageMapFunctor F i.unop ≪≫ stageMapIso _ _ _).app A) ?_)
  exact (isCanonical_ιIsoStageMapFunctor_hom_app _ _ _).comp
    (isCanonical_stageMapIso_hom_app _ _ _ _)

/-- The components of `TauCeti.Pro.TwoColimit.pullbackComp` are canonical. -/
@[simp, grind ←]
theorem isCanonical_pullbackComp_hom_app (f : mk F ⟶ mk F') (f' : mk F' ⟶ mk F'')
    (X : TwoColimit Ψ F'') : IsCanonical ((pullbackComp f f').hom.app X) := by
  obtain ⟨k, A⟩ := X
  rw [pullbackComp, Iso.symm_hom]
  exact (congrArg IsCanonical (descUniqueIso_inv_app _ _ _ _ A)).mpr
    (IsCanonical.inv (e := (ιCompPullbackCompIso f f' k.unop).app A)
      (isCanonical_ιCompPullbackCompIso_hom_app _ _ _ _))

/-- Pullback along equal morphisms gives isomorphic functors. -/
def pullbackCongr {f f' : mk F ⟶ mk F'} (h : f = f') : pullback Ψ f ≅ pullback Ψ f' :=
  eqToIso (congrArg (pullback Ψ) h)

/-- The components of `TauCeti.Pro.TwoColimit.pullbackCongr` are canonical. -/
@[simp, grind ←]
theorem isCanonical_pullbackCongr_hom_app {f f' : mk F ⟶ mk F'} (h : f = f')
    (X : TwoColimit Ψ F') : IsCanonical ((pullbackCongr (Ψ := Ψ) h).hom.app X) := by
  rw [pullbackCongr, eqToIso.hom, eqToHom_app]
  exact isCanonical_eqToHom _

variable (Ψ) in
/-- **Invariance under isomorphism.** An isomorphism `Pro.mk F ≅ Pro.mk F'` of pro-objects
induces an equivalence `TwoColimit Ψ F' ≌ TwoColimit Ψ F`, given by pullback. -/
def equivOfIso (e : mk F ≅ mk F') : TwoColimit Ψ F' ≌ TwoColimit Ψ F :=
  .mk (pullback Ψ e.hom) (pullback Ψ e.inv)
    ((pullbackId Ψ F').symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫ pullbackComp e.inv e.hom)
    ((pullbackComp e.hom e.inv).symm ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId Ψ F)

/-- The functor of `TauCeti.Pro.TwoColimit.equivOfIso` is pullback along the isomorphism. -/
@[simp]
theorem equivOfIso_functor (e : mk F ≅ mk F') : (equivOfIso Ψ e).functor = pullback Ψ e.hom :=
  (rfl)

/-- The inverse of `TauCeti.Pro.TwoColimit.equivOfIso` is pullback along the inverse
isomorphism. -/
@[simp]
theorem equivOfIso_inverse (e : mk F ≅ mk F') : (equivOfIso Ψ e).inverse = pullback Ψ e.inv :=
  (rfl)

/-- Pullback along an isomorphism of pro-objects is an equivalence. -/
instance isEquivalence_pullback (f : mk F ⟶ mk F') [IsIso f] : (pullback Ψ f).IsEquivalence :=
  (equivOfIso Ψ (asIso f)).isEquivalence_functor

/-- Pullback along the morphism induced by a natural transformation `a : F ⟶ G` is, on the stage
`i`, the functor `Ψ (a.app i)` followed by the stage `i`. -/
def ιCompPullbackLimMapIso {G : I ⥤ C} (a : F ⟶ G) (i : I) :
    ι Ψ G i ⋙ pullback Ψ (lim.map a) ≅ stageMapFunctor (Ψ := Ψ) (a.app i) :=
  ιCompPullbackIso _ (a.app i) (lim_map_π a i).symm

/-- Pullback along the reindexing comparison `Pro.mk F ⟶ Pro.mk (G ⋙ F)` identifies the stage
`k` of `G ⋙ F` with the stage `G.obj k` of `F`. -/
def ιCompPullbackReindexIso (G : J ⥤ I) (F : I ⥤ C) (k : J) :
    ι Ψ (G ⋙ F) k ⋙ pullback Ψ (reindex G F) ≅ ι Ψ F (G.obj k) :=
  ιCompPullbackIso (reindex G F) (F' := G ⋙ F) (j := k) (i := G.obj k) (𝟙 (F.obj (G.obj k)))
    (by rw [const.map_id, Category.comp_id, reindex_π]) ≪≫
      (ιIsoStageMapFunctor (Ψ := Ψ) F (G.obj k)).symm

end Pullback

section Const

variable (Ψ)

/-- The stage functors of the constant diagram are equivalences. -/
instance isEquivalence_ι_const (A : C) (i : I) :
    (ι Ψ ((Functor.const I).obj A) i).IsEquivalence :=
  isEquivalence_ι (op i) fun _ _ ↦ by
    -- The transition functors of the constant diagram are `Ψ (𝟙 A)`. The goal is restated with
    -- `change`, not reached by rewriting: rewriting `toPseudofunctor'_map` and `Functor.const` in
    -- the morphism leaves its source and target as objects of `toPseudofunctor'`, which are only
    -- definitionally `Ψ.obj (op A)`, so the rewritten goal is not type-correct.
    change (Ψ.map (𝟙 (op A))).toFunctor.IsEquivalence
    rw [Ψ.map_id, Cat.Hom.id_toFunctor]
    infer_instance

/-- The 2-colimit of `Ψ` along a constant diagram with value `A` is `Ψ A`. -/
def constEquiv (A : C) : TwoColimit Ψ ((Functor.const I).obj A) ≌ Ψ.obj (op A) :=
  (ι Ψ ((Functor.const I).obj A) (IsCofiltered.nonempty (C := I)).some).asEquivalence.symm

/-- Every stage functor of the constant diagram realizes the inverse of
`TauCeti.Pro.TwoColimit.constEquiv`. The isomorphism is canonical
(`TauCeti.Pro.TwoColimit.isCanonical_ιIsoConstEquivInverse_hom_app`). -/
def ιIsoConstEquivInverse (A : C) (i : I) :
    ι Ψ ((Functor.const I).obj A) i ≅ (constEquiv Ψ A).inverse :=
  ιIsoStageMapFunctor _ i ≪≫
    -- In the constant diagram every transition map is `𝟙 A`, so the stage maps `𝟙 A` at `i` and
    -- at the chosen stage agree, by `rfl`, at any common earlier stage.
    stageMapIso (F := (Functor.const I).obj A) (T := A) (i := i)
      (i' := (IsCofiltered.nonempty (C := I)).some) (𝟙 A) (𝟙 A)
      ((π_comp_const_map_eq_iff _ _ _).2 ⟨IsCofiltered.min i _, IsCofiltered.minToLeft i _,
        IsCofiltered.minToRight i _, rfl⟩) ≪≫
    (ιIsoStageMapFunctor (Ψ := Ψ) ((Functor.const I).obj A)
      (IsCofiltered.nonempty (C := I)).some).symm ≪≫
    -- The inverse of `constEquiv` is, by definition, the stage functor at the chosen stage.
    (Iso.refl _ : _ ≅ (constEquiv Ψ A).inverse)

/-- The components of `TauCeti.Pro.TwoColimit.ιIsoConstEquivInverse` are canonical. -/
@[simp, grind ←]
theorem isCanonical_ιIsoConstEquivInverse_hom_app (A : C) (i : I) (X : Ψ.obj (op A)) :
    IsCanonical ((ιIsoConstEquivInverse Ψ A i).hom.app X) :=
  (isCanonical_ιIsoStageMapFunctor_hom_app ((Functor.const I).obj A) i X).comp
    ((isCanonical_stageMapIso_hom_app _ _ _ X).comp
      ((IsCanonical.inv (e := (ιIsoStageMapFunctor (Ψ := Ψ) ((Functor.const I).obj A)
        (IsCofiltered.nonempty (C := I)).some).app X)
        (isCanonical_ιIsoStageMapFunctor_hom_app ((Functor.const I).obj A) _ X)).comp
          (isCanonical_id _)))

end Const

end TwoColimit

end TauCeti.Pro
