/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone.Functor
public import TauCeti.CategoryTheory.Shift.Translation
import TauCeti.CategoryTheory.Functor.ReflectsIso.Evaluation

/-!
# The filtered derived category

For an abelian category `C`, a *filtered object* of the derived category is an object of the
derived category `DF(C) = D(ℤᵒᵖ ⥤ C)` of `ℤᵒᵖ`-indexed diagrams `⋯ → F^(i+1) → F^i → ⋯` in `C`
(`TauCeti.FilteredDerivedCategory C`). Its morphisms are maps of diagrams up to levelwise
quasi-isomorphism, with all their commutativity data; a diagram of objects and morphisms in the
triangulated category `D(C)` does not encode the same information. Decreasing filtrations, such as
the Hodge filtration of a de Rham complex, are objects of this category, and for `C` the category
of modules over a ring `A` it is the filtered derived category `DF(A)`.

Evaluation at `i` is exact, so it induces the triangulated functor
`TauCeti.FilteredDerivedCategory.filtrationAt C i : DF(C) ⥤ D(C)`, `F ↦ F^i`, and the transition
maps of the diagram induce natural transformations
`TauCeti.FilteredDerivedCategory.transition C h : F^j ⟶ F^i` for `i ≤ j`. A morphism of filtered
objects is an isomorphism exactly when each `F^i` is
(`TauCeti.FilteredDerivedCategory.isIso_iff_forall_isIso_filtrationAt_map`).

The quotient `F^i / F^j` for `i ≤ j` is the cofibre of `F^j → F^i`. It is the functor
`TauCeti.FilteredDerivedCategory.quotient C h : DF(C) ⥤ D(C)`, the derived mapping cone
(`CategoryTheory.NatTrans.derivedMappingCone`) of the transition map between the evaluation
functors; together with `TauCeti.FilteredDerivedCategory.toQuotient C h : F^i ⟶ F^i / F^j` and the
connecting morphism `TauCeti.FilteredDerivedCategory.quotientδ C h : F^i / F^j ⟶ F^j⟦1⟧` it forms
the triangle `F^j → F^i → F^i / F^j → F^j⟦1⟧`
(`TauCeti.FilteredDerivedCategory.quotientTriangle C h`), which is distinguished
(`TauCeti.FilteredDerivedCategory.quotientTriangle_obj_distinguished`). These are abbreviations, so
the general results on derived mapping cones apply to them; for instance, on the class of a complex
of diagrams the triangle is the mapping cone triangle of the transition map
(`CategoryTheory.NatTrans.derivedMappingConeTriangleObjQIso`). The graded piece
`gr^i F = cofib(F^(i+1) → F^i)` is the case `j = i + 1`
(`TauCeti.FilteredDerivedCategory.gr C i`). The quotient vanishes exactly when the transition map
is an isomorphism (`TauCeti.FilteredDerivedCategory.isZero_quotient_obj_iff`). For
a diagram placed in a single degree this happens exactly when the transition of the diagram is an
isomorphism (`TauCeti.FilteredDerivedCategory.isZero_quotient_singleFunctor_obj_iff`), so for
instance every graded piece of a constant filtration vanishes. The quotients are triangulated
functors, and for `i ≤ i'` and `j ≤ j'` the transition maps of the stages induce the transition maps
`F^i' / F^j' ⟶ F^i / F^j` of the quotients
(`TauCeti.FilteredDerivedCategory.quotientTransition`).

Reindexing along `i ↦ i + n` gives the filtration shift
`TauCeti.FilteredDerivedCategory.filteredShift C n : DF(C) ⥤ DF(C)`, `(F{n})^i = F^(i+n)`
(`TauCeti.FilteredDerivedCategory.filteredShiftCompFiltrationAtIso`), which shifts the quotients
and graded pieces by the same convention
(`TauCeti.FilteredDerivedCategory.filteredShiftCompQuotientIso`,
`TauCeti.FilteredDerivedCategory.filteredShiftCompGrIso`). These isomorphisms are compatible with
the transition maps, the projections to the quotients and the connecting morphisms.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral p-adic Hodge
  theory*, Publ. Math. IHÉS 129 (2019), §5.1, for the conventions `gr^i = cofib(F^(i+1) → F^i)`.
* O. Gwilliam and D. Pavlov, *Enhancing the filtered derived category*, J. Pure Appl. Algebra 222
  (2018), Definitions 2.1–2.3.
* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, Remark 2.4, for the derived
  category of the functor category as a model.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated CochainComplex

universe w w' v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The **filtered derived category** of an abelian category `C`: the derived category of the
`ℤᵒᵖ`-indexed diagrams `⋯ → F^(i+1) → F^i → ⋯` in `C`, that is of decreasingly filtered objects. -/
abbrev FilteredDerivedCategory [HasDerivedCategory.{w} (ℤᵒᵖ ⥤ C)] :=
  DerivedCategory (ℤᵒᵖ ⥤ C)

namespace FilteredDerivedCategory

section Filtration

variable [HasDerivedCategory.{w} (ℤᵒᵖ ⥤ C)] [HasDerivedCategory.{w'} C]

/-- The `i`-th stage `F ↦ F^i` of filtered objects, the triangulated functor induced by the exact
evaluation functor at `i`. -/
noncomputable abbrev filtrationAt (i : ℤ) : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  ((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategory

/-- The transition maps `F^j ⟶ F^i` of filtered objects, for `i ≤ j`. -/
noncomputable abbrev transition {i j : ℤ} (h : i ≤ j) : filtrationAt C j ⟶ filtrationAt C i :=
  NatTrans.mapDerivedCategory ((evaluation ℤᵒᵖ C).map (homOfLE h).op)

/-- The transition map from a stage to itself is the identity. -/
@[simp]
lemma transition_refl (i : ℤ) : transition C (le_refl i) = 𝟙 _ := by
  simp [transition]

/-- The transition maps compose. -/
@[reassoc (attr := simp)]
lemma transition_comp {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
    transition C hjk ≫ transition C hij = transition C (hij.trans hjk) := by
  simp only [transition, ← NatTrans.mapDerivedCategory_comp, ← Functor.map_comp, ← op_comp]
  -- Morphisms of the preorder category `ℤ` are equal as soon as they have the same source and
  -- target.
  rfl

/-- The stages `F ↦ F^i` jointly reflect isomorphisms. -/
lemma jointlyReflectIsomorphisms_filtrationAt :
    JointlyReflectIsomorphisms (fun i : ℤ ↦ filtrationAt C i) :=
  -- The family of evaluations is indexed by `ℤᵒᵖ`, and that of the stages by `ℤ`.
  ⟨fun f _ ↦ (jointlyReflectIsomorphisms_evaluation ℤᵒᵖ C).mapDerivedCategory.isIso_iff f |>.2
    fun i ↦ inferInstanceAs (IsIso ((filtrationAt C i.unop).map f))⟩

variable {C} in
/-- A morphism of filtered objects is an isomorphism exactly when it is an isomorphism on every
stage `F^i`. -/
lemma isIso_iff_forall_isIso_filtrationAt_map {F G : FilteredDerivedCategory C} (f : F ⟶ G) :
    IsIso f ↔ ∀ i, IsIso ((filtrationAt C i).map f) :=
  (jointlyReflectIsomorphisms_filtrationAt C).isIso_iff f

end Filtration

section Quotient

variable [HasDerivedCategory.{w} (ℤᵒᵖ ⥤ C)] [HasDerivedCategory.{w'} C] {i j : ℤ} (h : i ≤ j)

/-- The quotient `F^i / F^j = cofib(F^j → F^i)` of a filtered object, for `i ≤ j`: the derived
mapping cone of the transition map between the evaluation functors. -/
noncomputable abbrev quotient : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  NatTrans.derivedMappingCone ((evaluation ℤᵒᵖ C).map (homOfLE h).op)

/-- The projection `F^i ⟶ F^i / F^j`. -/
noncomputable abbrev toQuotient : filtrationAt C i ⟶ quotient C h :=
  NatTrans.derivedMappingConeInr ((evaluation ℤᵒᵖ C).map (homOfLE h).op)

/-- The connecting morphism `F^i / F^j ⟶ F^j⟦1⟧`. -/
noncomputable abbrev quotientδ : quotient C h ⟶ filtrationAt C j ⋙ shiftFunctor _ (1 : ℤ) :=
  NatTrans.derivedMappingConeδ ((evaluation ℤᵒᵖ C).map (homOfLE h).op)

/-- The triangle `F^j ⟶ F^i ⟶ F^i / F^j ⟶ F^j⟦1⟧` of a filtered object, for `i ≤ j`. It is
distinguished (`TauCeti.FilteredDerivedCategory.quotientTriangle_obj_distinguished`). -/
noncomputable abbrev quotientTriangle :
    FilteredDerivedCategory C ⥤ Triangle (DerivedCategory C) :=
  NatTrans.derivedMappingConeTriangle ((evaluation ℤᵒᵖ C).map (homOfLE h).op)

/-- The graded piece `gr^i F = cofib(F^(i+1) → F^i)` of a filtered object. -/
noncomputable abbrev gr (i : ℤ) : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  quotient C (Int.le_add_one (le_refl i))

section Transition

variable {i' j' : ℤ} (h' : i' ≤ j') (hi : i ≤ i') (hj : j ≤ j')

/-- The transition maps `F^i' / F^j' ⟶ F^i / F^j` of the quotients of a filtered object, for
`i ≤ i'` and `j ≤ j'`: the morphism of derived mapping cones induced by the transition maps of the
stages. The maps `F^i / F^k ⟶ F^i / F^j` and `F^j / F^k ⟶ F^i / F^k` for `i ≤ j ≤ k` are the cases
where one of the two inequalities is an equality. -/
noncomputable abbrev quotientTransition : quotient C h' ⟶ quotient C h :=
  NatTrans.derivedMappingConeMap ((evaluation ℤᵒᵖ C).map (homOfLE hj).op)
    ((evaluation ℤᵒᵖ C).map (homOfLE hi).op)
    -- Both composites are the image of the unique morphism `op j' ⟶ op i` of `ℤᵒᵖ`.
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (Subsingleton.elim _ _))

/-- The transition map from a quotient to itself is the identity. -/
@[simp]
lemma quotientTransition_refl :
    quotientTransition C h h (le_refl i) (le_refl j) = 𝟙 (quotient C h) := by
  simp [quotientTransition]

/-- The transition maps of the quotients compose. -/
@[reassoc (attr := simp high)]
lemma quotientTransition_comp {i'' j'' : ℤ} (h'' : i'' ≤ j'') (hi' : i' ≤ i'') (hj' : j' ≤ j'') :
    quotientTransition C h' h'' hi' hj' ≫ quotientTransition C h h' hi hj =
      quotientTransition C h h'' (hi.trans hi') (hj.trans hj') := by
  simp only [quotientTransition, NatTrans.derivedMappingConeMap_comp, ← Functor.map_comp, ← op_comp,
    homOfLE_comp]

/-- The projections to the quotients are compatible with the transition maps. -/
@[reassoc]
lemma toQuotient_comp_quotientTransition :
    toQuotient C h' ≫ quotientTransition C h h' hi hj = transition C hi ≫ toQuotient C h :=
  NatTrans.derivedMappingConeInr_comp_derivedMappingConeMap ..

/-- The connecting morphisms of the quotients are compatible with the transition maps. -/
@[reassoc]
lemma quotientTransition_comp_quotientδ :
    quotientTransition C h h' hi hj ≫ quotientδ C h =
      quotientδ C h' ≫ Functor.whiskerRight (transition C hj) (shiftFunctor _ (1 : ℤ)) :=
  NatTrans.derivedMappingConeMap_comp_derivedMappingConeδ ..

end Transition

variable {C}

/-- The triangle `F^j ⟶ F^i ⟶ F^i / F^j ⟶ F^j⟦1⟧` of a filtered object is distinguished. -/
theorem quotientTriangle_obj_distinguished (F : FilteredDerivedCategory C) :
    (quotientTriangle C h).obj F ∈ distTriang _ :=
  NatTrans.derivedMappingConeTriangle_obj_distinguished _ F

/-- The quotient `F^i / F^j` vanishes exactly when the transition map `F^j ⟶ F^i` is an
isomorphism. -/
lemma isZero_quotient_obj_iff (F : FilteredDerivedCategory C) :
    IsZero ((quotient C h).obj F) ↔ IsIso ((transition C h).app F) :=
  NatTrans.isZero_derivedMappingCone_obj_iff _ F

/-- For a diagram `X` placed in degree `n`, the quotient `F^i / F^j` vanishes exactly when the
transition map `X^j ⟶ X^i` of the diagram is an isomorphism. -/
lemma isZero_quotient_singleFunctor_obj_iff (X : ℤᵒᵖ ⥤ C) (n : ℤ) :
    IsZero ((quotient C h).obj ((DerivedCategory.singleFunctor (ℤᵒᵖ ⥤ C) n).obj X)) ↔
      IsIso (X.map (homOfLE h).op) := by
  rw [NatTrans.isZero_derivedMappingCone_obj_singleFunctor_obj_iff, evaluation_map_app]

end Quotient

section Shift

/-- Reindexing a diagram along `i ↦ i + n` and then evaluating at `i` is evaluating at
`i' = i + n`. -/
noncomputable def translationCompEvaluationIso (n : ℤ) {i i' : ℤ} (hi : i + n = i') :
    (Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (Shift.translation n).op ⋙
      (evaluation ℤᵒᵖ C).obj (op i) ≅ (evaluation ℤᵒᵖ C).obj (op i') :=
  whiskeringLeftCompEvaluation (Shift.translation n).op (op i) ≪≫
    (evaluation ℤᵒᵖ C).mapIso (eqToIso (congrArg op hi))

omit [Abelian C] in
/-- The isomorphism `translationCompEvaluationIso` at a diagram `F` is the identification
`F^(i+n) = F^i'`. -/
@[simp]
lemma translationCompEvaluationIso_hom_app (n : ℤ) {i i' : ℤ} (hi : i + n = i') (F : ℤᵒᵖ ⥤ C) :
    (translationCompEvaluationIso C n hi).hom.app F =
      F.map (eqToHom (congrArg op hi) : op (i + n) ⟶ op i') := by
  simp only [translationCompEvaluationIso, Iso.trans_hom, NatTrans.comp_app,
    whiskeringLeftCompEvaluation_hom_app, Functor.mapIso_hom, eqToIso.hom, evaluation_map_app]
  -- The first factor is the identity of `F` at `(Shift.translation n).op.obj (op i)`, which is
  -- `op (i + n)` only by definition, so `Category.id_comp` applies but does not rewrite.
  exact Category.id_comp _

variable {i j i' j' : ℤ} (h : i ≤ j) (n : ℤ) (hi : i + n = i') (hj : j + n = j')

omit [Abelian C] in
/-- The transition maps of a reindexed diagram are those of the diagram. -/
lemma whiskerLeft_evaluation_map_comp_translationCompEvaluationIso_hom :
    Functor.whiskerLeft ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (Shift.translation n).op)
        ((evaluation ℤᵒᵖ C).map (homOfLE h).op) ≫ (translationCompEvaluationIso C n hi).hom =
      (translationCompEvaluationIso C n hj).hom ≫
        (evaluation ℤᵒᵖ C).map (homOfLE (by lia : i' ≤ j')).op := by
  ext F
  simp only [NatTrans.comp_app, translationCompEvaluationIso_hom_app]
  -- Morphisms of the preorder category `ℤᵒᵖ` are equal as soon as they have the same source and
  -- target.
  exact (F.map_comp _ _).symm.trans
    ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _))

variable [HasDerivedCategory.{w} (ℤᵒᵖ ⥤ C)] [HasDerivedCategory.{w'} C]

/-- The filtration shift `F ↦ F{n}`, with `(F{n})^i = F^(i+n)`, induced by the exact functor of
reindexing diagrams along `i ↦ i + n`. -/
noncomputable abbrev filteredShift : FilteredDerivedCategory C ⥤ FilteredDerivedCategory C :=
  ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (Shift.translation n).op).mapDerivedCategory

/-- The stages of the shifted filtration: `(F{n})^i ≅ F^(i+n)`. The index `i' = i + n` is a
variable so that no transport is needed when it is given in another form. -/
noncomputable def filteredShiftCompFiltrationAtIso :
    filteredShift C n ⋙ filtrationAt C i ≅ filtrationAt C i' :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (translationCompEvaluationIso C n hi)

/-- On the class of a complex of diagrams `K`, the isomorphism `(F{n})^i ≅ F^(i+n)` is the
termwise identification of `K^(i+n)` with itself. -/
@[reassoc]
lemma filteredShiftCompFiltrationAtIso_hom_app_Q_obj (K : CochainComplex (ℤᵒᵖ ⥤ C) ℤ) :
    (filteredShiftCompFiltrationAtIso C n hi).hom.app (Q.obj K) =
      (filtrationAt C i).map (Functor.mapDerivedCategoryFactors _ |>.hom.app K) ≫
        ((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategoryFactors.hom.app _ ≫
          Q.map ((NatTrans.mapHomologicalComplex
            (translationCompEvaluationIso C n hi).hom (.up ℤ)).app K) ≫
            ((evaluation ℤᵒᵖ C).obj (op i')).mapDerivedCategoryFactors.inv.app K := by
  rw [filteredShiftCompFiltrationAtIso, Iso.trans_hom, NatTrans.comp_app,
    NatIso.mapDerivedCategory_hom,
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]

/-- The transition maps of the shifted filtration are those of the filtration. -/
@[reassoc]
lemma transition_app_comp_filteredShiftCompFiltrationAtIso_hom_app
    (F : FilteredDerivedCategory C) :
    (transition C h).app ((filteredShift C n).obj F) ≫
        (filteredShiftCompFiltrationAtIso C n hi).hom.app F =
      (filteredShiftCompFiltrationAtIso C n hj).hom.app F ≫
        (transition C (by lia : i' ≤ j')).app F := by
  have h₁ := congr_app (Functor.mapDerivedCategoryCompIso_hom_naturality_right
    ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (Shift.translation n).op)
    ((evaluation ℤᵒᵖ C).map (homOfLE h).op)) F
  have h₂ := congr_app (congrArg NatTrans.mapDerivedCategory
    (whiskerLeft_evaluation_map_comp_translationCompEvaluationIso_hom C h n hi hj)) F
  simp only [NatTrans.mapDerivedCategory_comp, NatTrans.comp_app, Functor.whiskerLeft_app]
    at h₁ h₂
  simp only [filteredShiftCompFiltrationAtIso, Iso.trans_hom, NatTrans.comp_app,
    NatIso.mapDerivedCategory_hom, Category.assoc, ← reassoc_of% h₁, h₂]

/-- The quotients of the shifted filtration: `(F{n})^i / (F{n})^j ≅ F^(i+n) / F^(j+n)`. On the
class of a complex of diagrams it is described by
`CategoryTheory.NatTrans.derivedMappingConeCompIso_hom_app_Q_obj`. -/
noncomputable abbrev filteredShiftCompQuotientIso :
    filteredShift C n ⋙ quotient C h ≅ quotient C (by lia : i' ≤ j') :=
  NatTrans.derivedMappingConeCompIso _ _ (translationCompEvaluationIso C n hj)
    (translationCompEvaluationIso C n hi)
    (whiskerLeft_evaluation_map_comp_translationCompEvaluationIso_hom C h n hi hj)

/-- The projections to the quotients of the shifted filtration are those of the filtration. -/
@[reassoc]
lemma toQuotient_app_comp_filteredShiftCompQuotientIso_hom_app (F : FilteredDerivedCategory C) :
    (toQuotient C h).app ((filteredShift C n).obj F) ≫
        (filteredShiftCompQuotientIso C h n hi hj).hom.app F =
      (filteredShiftCompFiltrationAtIso C n hi).hom.app F ≫
        (toQuotient C (by lia : i' ≤ j')).app F :=
  NatTrans.derivedMappingConeInr_app_comp_derivedMappingConeCompIso_hom_app ..

/-- The connecting morphisms of the shifted filtration are those of the filtration. -/
@[reassoc]
lemma filteredShiftCompQuotientIso_hom_app_comp_quotientδ_app (F : FilteredDerivedCategory C) :
    (filteredShiftCompQuotientIso C h n hi hj).hom.app F ≫
        (quotientδ C (by lia : i' ≤ j')).app F =
      (quotientδ C h).app ((filteredShift C n).obj F) ≫
        ((filteredShiftCompFiltrationAtIso C n hj).hom.app F)⟦(1 : ℤ)⟧' :=
  NatTrans.derivedMappingConeCompIso_hom_app_comp_derivedMappingConeδ_app ..

/-- The graded pieces of the shifted filtration: `gr^i (F{n}) ≅ gr^(i+n) F`. This is a case of
`TauCeti.FilteredDerivedCategory.filteredShiftCompQuotientIso`, whose compatibilities with the
projections and the connecting morphisms therefore apply. -/
noncomputable abbrev filteredShiftCompGrIso : filteredShift C n ⋙ gr C i ≅ gr C i' :=
  filteredShiftCompQuotientIso C _ n hi (by lia)

end Shift

end FilteredDerivedCategory

end TauCeti
