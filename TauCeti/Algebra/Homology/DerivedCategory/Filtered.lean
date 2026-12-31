/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone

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
`TauCeti.FilteredDerivedCategory.quotient C h : DF(C) ⥤ D(C)` induced by the mapping cones of the
transition maps of complexes of diagrams; together with
`TauCeti.FilteredDerivedCategory.toQuotient C h : F^i ⟶ F^i / F^j` and the connecting morphism
`TauCeti.FilteredDerivedCategory.quotientδ C h : F^i / F^j ⟶ F^j⟦1⟧` it forms the triangle
`F^j → F^i → F^i / F^j → F^j⟦1⟧` (`TauCeti.FilteredDerivedCategory.quotientTriangle C h`), which
is distinguished (`TauCeti.FilteredDerivedCategory.quotientTriangle_obj_distinguished`). On the
class of a complex of diagrams it is the mapping cone triangle of the transition map
(`TauCeti.FilteredDerivedCategory.quotientTriangleObjQIso`). The graded piece
`gr^i F = cofib(F^(i+1) → F^i)` is the case `j = i + 1`
(`TauCeti.FilteredDerivedCategory.gr C i`). The quotient vanishes exactly when the transition map
is an isomorphism (`TauCeti.FilteredDerivedCategory.isZero_quotient_obj_iff`). For
a diagram placed in a single degree this happens exactly when the transition of the diagram is an
isomorphism (`TauCeti.FilteredDerivedCategory.isZero_quotient_singleFunctor_obj_iff`), so for
instance every graded piece of a constant filtration vanishes.

Reindexing along `i ↦ i + n` gives the filtration shift
`TauCeti.FilteredDerivedCategory.filteredShift C n : DF(C) ⥤ DF(C)`, `(F{n})^i = F^(i+n)`
(`TauCeti.FilteredDerivedCategory.filteredShiftCompFiltrationAtIso`), which shifts the quotients
and graded pieces by the same convention
(`TauCeti.FilteredDerivedCategory.filteredShiftCompQuotientIso`,
`TauCeti.FilteredDerivedCategory.filteredShiftCompGrIso`).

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
  JointlyReflectIsomorphisms.mapDerivedCategory ⟨fun f h ↦ by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun i ↦ h i.unop⟩

variable {C} in
/-- A morphism of filtered objects is an isomorphism exactly when it is an isomorphism on every
stage `F^i`. -/
lemma isIso_iff_forall_isIso_filtrationAt_map {F G : FilteredDerivedCategory C} (f : F ⟶ G) :
    IsIso f ↔ ∀ i, IsIso ((filtrationAt C i).map f) :=
  (jointlyReflectIsomorphisms_filtrationAt C).isIso_iff f

end Filtration

section Quotient

variable {C} {i j : ℤ} (h : i ≤ j)

/-- The transition maps `K^j ⟶ K^i` of a complex of diagrams `K`, as a natural transformation of
functors to complexes. -/
noncomputable abbrev transitionComplex :
    ((evaluation ℤᵒᵖ C).obj (op j)).mapHomologicalComplex (.up ℤ) ⟶
      ((evaluation ℤᵒᵖ C).obj (op i)).mapHomologicalComplex (.up ℤ) :=
  NatTrans.mapHomologicalComplex ((evaluation ℤᵒᵖ C).map (homOfLE h).op) (.up ℤ)

/-- The mapping cone of the transition map `K^j ⟶ K^i` of a complex of diagrams `K`. -/
noncomputable abbrev quotientComplex : CochainComplex (ℤᵒᵖ ⥤ C) ℤ ⥤ CochainComplex C ℤ :=
  NatTrans.mappingConeFunctor (transitionComplex h)

/-- The mapping cones of the transition maps preserve quasi-isomorphisms, since evaluation is
exact. -/
lemma quasiIso_isInvertedBy_quotientComplex_comp_Q [HasDerivedCategory.{w'} C] :
    (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ)).IsInvertedBy (quotientComplex h ⋙ Q) := by
  intro K L f (hf : QuasiIso f)
  have : QuasiIso ((((evaluation ℤᵒᵖ C).obj (op j)).mapHomologicalComplex (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  have : QuasiIso ((((evaluation ℤᵒᵖ C).obj (op i)).mapHomologicalComplex (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  exact (isIso_Q_map_iff_quasiIso _ _).2
    (mappingCone.quasiIso_map _ _ _ _ ((transitionComplex h).naturality f).symm)

variable [HasDerivedCategory.{w} (ℤᵒᵖ ⥤ C)] [HasDerivedCategory.{w'} C]

variable (C) in
/-- The quotient `F^i / F^j = cofib(F^j → F^i)` of a filtered object, for `i ≤ j`, induced by
the mapping cones of the transition maps of complexes of diagrams. -/
noncomputable def quotient : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  Localization.lift _ (quasiIso_isInvertedBy_quotientComplex_comp_Q h) Q

/-- The quotient functor is induced by the mapping cones of the transition maps. -/
@[no_expose]
noncomputable instance : Localization.Lifting Q (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ))
    (quotientComplex h ⋙ Q) (quotient C h) :=
  Localization.liftingLift _ (quasiIso_isInvertedBy_quotientComplex_comp_Q h) _

/-- On the class of a complex of diagrams `K`, the quotient `F^i / F^j` is the mapping cone of
the transition map `K^j ⟶ K^i`. -/
noncomputable def quotientFactors : Q ⋙ quotient C h ≅ quotientComplex h ⋙ Q :=
  Localization.Lifting.iso Q (HomologicalComplex.quasiIso _ _) _ _

variable (C) in
/-- The projection `F^i ⟶ F^i / F^j`, induced by the inclusions of complexes into the mapping
cones. -/
noncomputable def toQuotient : filtrationAt C i ⟶ quotient C h :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ)) _ _ _ _
    (Functor.whiskerRight (G := ((evaluation ℤᵒᵖ C).obj (op i)).mapHomologicalComplex (.up ℤ))
      (H := quotientComplex h) (NatTrans.mappingConeInrShortComplex (transitionComplex h)).f Q)

variable (C) in
/-- The connecting morphism `F^i / F^j ⟶ F^j⟦1⟧`, induced by the third morphisms of the mapping
cone triangles. -/
noncomputable def quotientδ : quotient C h ⟶ filtrationAt C j ⋙ shiftFunctor _ (1 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ))
    (quotientComplex h ⋙ Q)
    ((((evaluation ℤᵒᵖ C).obj (op j)).mapHomologicalComplex (.up ℤ) ⋙ Q) ⋙
      shiftFunctor _ (1 : ℤ)) _ _
    (Functor.whiskerRight (G := quotientComplex h)
        (H := ((evaluation ℤᵒᵖ C).obj (op j)).mapHomologicalComplex (.up ℤ) ⋙
          CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ))
        (NatTrans.mappingConeInrShortComplex (transitionComplex h)).g Q ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (((evaluation ℤᵒᵖ C).obj (op j)).mapHomologicalComplex (.up ℤ))
        (Q.commShiftIso (1 : ℤ)).hom ≫ (Functor.associator _ _ _).inv)

variable (C) in
/-- The triangle `F^j ⟶ F^i ⟶ F^i / F^j ⟶ F^j⟦1⟧` of a filtered object, for `i ≤ j`. It is
distinguished (`TauCeti.FilteredDerivedCategory.quotientTriangle_obj_distinguished`). -/
noncomputable def quotientTriangle : FilteredDerivedCategory C ⥤ Triangle (DerivedCategory C) :=
  Triangle.functorMk (transition C h) (toQuotient C h) (quotientδ C h)

/-- The objects and morphisms of `TauCeti.FilteredDerivedCategory.quotientTriangle`. -/
@[simp]
lemma quotientTriangle_obj (F : FilteredDerivedCategory C) :
    (quotientTriangle C h).obj F =
      Triangle.mk ((transition C h).app F) ((toQuotient C h).app F) ((quotientδ C h).app F) :=
  (rfl)

/-- The lifting isomorphism of `filtrationAt C i` is Mathlib's comparison isomorphism
`Functor.mapDerivedCategoryFactors`. -/
private lemma liftingIso_filtrationAt (i : ℤ) :
    Localization.Lifting.iso Q (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ))
      (((evaluation ℤᵒᵖ C).obj (op i)).mapHomologicalComplex (.up ℤ) ⋙ Q) (filtrationAt C i) =
      ((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategoryFactors :=
  (rfl)

/-- On the class of a complex of diagrams `K`, the projection `F^i ⟶ F^i / F^j` is the inclusion
of `K^i` into the mapping cone of `K^j ⟶ K^i`. -/
@[reassoc]
lemma toQuotient_app_Q_obj (K : CochainComplex (ℤᵒᵖ ⥤ C) ℤ) :
    (toQuotient C h).app (Q.obj K) ≫ (quotientFactors h).hom.app K =
      ((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategoryFactors.hom.app K ≫
        Q.map (((NatTrans.mappingConeInrShortComplex (transitionComplex h)).f).app K) := by
  rw [toQuotient, Localization.liftNatTrans_app]
  simp [quotientFactors, liftingIso_filtrationAt]
  -- The source and target of `NatTrans.mappingConeInrShortComplex` are the stage and quotient
  -- functors only by definition, so `Functor.whiskerRight_app` is closed by `rfl`.
  rfl

/-- On the class of a complex of diagrams `K`, the connecting morphism `F^i / F^j ⟶ F^j⟦1⟧` is
the third morphism of the mapping cone triangle of `K^j ⟶ K^i`. -/
@[reassoc]
lemma quotientδ_app_Q_obj (K : CochainComplex (ℤᵒᵖ ⥤ C) ℤ) :
    (quotientδ C h).app (Q.obj K) ≫
        (((evaluation ℤᵒᵖ C).obj (op j)).mapDerivedCategoryFactors.hom.app K)⟦(1 : ℤ)⟧' =
      (quotientFactors h).hom.app K ≫
        Q.map (((NatTrans.mappingConeInrShortComplex (transitionComplex h)).g).app K) ≫
          (Q.commShiftIso (1 : ℤ)).hom.app _ := by
  rw [quotientδ, Localization.liftNatTrans_app]
  simp [quotientFactors, liftingIso_filtrationAt, ← Functor.map_comp]
  -- As in `toQuotient_app_Q_obj`, `Functor.whiskerRight_app` is closed by `rfl`.
  rfl

/-- On the class of a complex of diagrams `K`, the triangle `F^j ⟶ F^i ⟶ F^i / F^j ⟶ F^j⟦1⟧`
is the image of the mapping cone triangle of the transition map `K^j ⟶ K^i`. -/
noncomputable def quotientTriangleObjQIso (K : CochainComplex (ℤᵒᵖ ⥤ C) ℤ) :
    (quotientTriangle C h).obj (Q.obj K) ≅
      Q.mapTriangle.obj (mappingCone.triangle ((transitionComplex h).app K)) :=
  Triangle.isoMk _ _ (((evaluation ℤᵒᵖ C).obj (op j)).mapDerivedCategoryFactors.app K)
    (((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategoryFactors.app K) ((quotientFactors h).app K)
    (by simp [quotientTriangle, NatTrans.mapDerivedCategory_app_Q_obj])
    (toQuotient_app_Q_obj h K)
    (quotientδ_app_Q_obj h K)

/-- The triangle `F^j ⟶ F^i ⟶ F^i / F^j ⟶ F^j⟦1⟧` of a filtered object is distinguished. -/
theorem quotientTriangle_obj_distinguished (F : FilteredDerivedCategory C) :
    (quotientTriangle C h).obj F ∈ distTriang _ :=
  isomorphic_distinguished _ (mappingCone_triangle_distinguished _) _
    ((quotientTriangle C h).mapIso (Q.objObjPreimageIso F).symm ≪≫ quotientTriangleObjQIso h _)

/-- The quotient `F^i / F^j` vanishes exactly when the transition map `F^j ⟶ F^i` is an
isomorphism. -/
lemma isZero_quotient_obj_iff (F : FilteredDerivedCategory C) :
    IsZero ((quotient C h).obj F) ↔ IsIso ((transition C h).app F) :=
  Triangle.isZero₃_iff_isIso₁ _ (quotientTriangle_obj_distinguished h F)

/-- For a diagram `X` placed in degree `n`, the quotient `F^i / F^j` vanishes exactly when the
transition map `X^j ⟶ X^i` of the diagram is an isomorphism. -/
lemma isZero_quotient_singleFunctor_obj_iff (X : ℤᵒᵖ ⥤ C) (n : ℤ) :
    IsZero ((quotient C h).obj ((DerivedCategory.singleFunctor (ℤᵒᵖ ⥤ C) n).obj X)) ↔
      IsIso (X.map (homOfLE h).op) := by
  rw [isZero_quotient_obj_iff, transition, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    isIso_comp_left_iff, isIso_comp_right_iff, evaluation_map_app]
  exact ⟨fun _ ↦ isIso_of_fully_faithful (DerivedCategory.singleFunctor C n) _,
    fun _ ↦ inferInstance⟩

variable (C) in
/-- The graded piece `gr^i F = cofib(F^(i+1) → F^i)` of a filtered object. -/
noncomputable abbrev gr (i : ℤ) : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  quotient C (Int.le_add_one (le_refl i))

end Quotient

section Shift

/-- The reindexing `i ↦ i + n` of `ℤᵒᵖ`. -/
@[expose]
def translate (n : ℤ) : ℤᵒᵖ ⥤ ℤᵒᵖ :=
  (Monotone.functor (f := fun i : ℤ ↦ i + n) fun _ _ hab ↦ Int.add_le_add_right hab n).op

/-- The reindexing sends `i` to `i + n`. -/
@[simp]
lemma translate_obj (n i : ℤ) : (translate n).obj (op i) = op (i + n) :=
  (rfl)

variable [HasDerivedCategory.{w} (ℤᵒᵖ ⥤ C)] [HasDerivedCategory.{w'} C]

/-- The filtration shift `F ↦ F{n}`, with `(F{n})^i = F^(i+n)`, induced by the exact functor of
reindexing diagrams along `i ↦ i + n`. -/
noncomputable abbrev filteredShift (n : ℤ) :
    FilteredDerivedCategory C ⥤ FilteredDerivedCategory C :=
  ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (translate n)).mapDerivedCategory

/-- The stages of the shifted filtration: `(F{n})^i ≅ F^(i+n)`. -/
noncomputable def filteredShiftCompFiltrationAtIso (n i : ℤ) :
    filteredShift C n ⋙ filtrationAt C i ≅ filtrationAt C (i + n) :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory (Iso.refl _)

variable {C} {i j : ℤ} (h : i ≤ j)

/-- The composite of the filtration shift with a quotient functor is induced by the mapping cones
of the transition maps of the reindexed complexes of diagrams. -/
noncomputable instance (n : ℤ) :
    Localization.Lifting Q (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ))
      (((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (translate n)).mapHomologicalComplex (.up ℤ) ⋙
        quotientComplex h ⋙ Q)
      (filteredShift C n ⋙ quotient C h) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    ((((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (translate n))).mapDerivedCategoryFactors) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (quotientFactors h)⟩

/-- The quotients of the shifted filtration: `(F{n})^i / (F{n})^j ≅ F^(i+n) / F^(j+n)`. -/
noncomputable def filteredShiftCompQuotientIso (n : ℤ) :
    filteredShift C n ⋙ quotient C h ≅ quotient C (Int.add_le_add_right h n) :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (.up ℤ))
    (((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (translate n)).mapHomologicalComplex (.up ℤ) ⋙
        quotientComplex h ⋙ Q)
    (quotientComplex (Int.add_le_add_right h n) ⋙ Q) _ _
    -- On a complex of diagrams `K`, both sides are the mapping cone of `K^(j+n) ⟶ K^(i+n)`.
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The quotient `F^i / F^j` only depends on the indices `i ≤ j`. -/
lemma quotient_congr {j' : ℤ} (h' : i ≤ j') (hj : j = j') : quotient C h = quotient C h' := by
  subst hj
  rfl

variable (C) in
/-- The graded pieces of the shifted filtration: `gr^i (F{n}) ≅ gr^(i+n) F`. -/
noncomputable def filteredShiftCompGrIso (n i : ℤ) :
    filteredShift C n ⋙ gr C i ≅ gr C (i + n) :=
  filteredShiftCompQuotientIso _ n ≪≫ eqToIso (quotient_congr _ _ (Int.add_right_comm i 1 n))

end Shift

end FilteredDerivedCategory

end TauCeti
