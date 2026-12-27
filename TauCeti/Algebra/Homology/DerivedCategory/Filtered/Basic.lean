/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.DerivedCategory.Cofiber
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Filtered derived categories

For an abelian category `C`, a decreasingly filtered complex is a diagram
`⋯ ⟶ F^{i+1} ⟶ F^i ⟶ F^{i-1} ⟶ ⋯` of complexes of `C`, that is a complex of objects of the
abelian functor category `ℤᵒᵖ ⥤ C`. The *filtered derived category*
`TauCeti.FilteredDerivedCategory C` is the derived category of `ℤᵒᵖ ⥤ C`: its morphisms are maps of
diagrams up to levelwise quasi-isomorphism, so they keep all the commutativity data, which a diagram
`F^{i+1} ⟶ F^i` drawn in the triangulated category `D(C)` would lose. For `C` the category of
modules over a ring `A` this is the category `DF(A)` that carries the Hodge filtration of derived
de Rham cohomology.

This file sets up its basic structure.

* Evaluation at `i` is exact, so it induces a triangulated functor
  `TauCeti.FilteredDerivedCategory.filtrationAt C i : DF(C) ⥤ D(C)`, `F ↦ F^i`. For `i ≤ j` the
  transitions `F^j ⟶ F^i` (`TauCeti.FilteredDerivedCategory.transition` on filtered objects of `C`)
  induce natural transformations `TauCeti.FilteredDerivedCategory.filtrationAtMap`, functorial in
  `i ≤ j`.
* A morphism of filtered objects is an isomorphism exactly when each `F^i ⟶ G^i` is
  (`TauCeti.FilteredDerivedCategory.isIso_iff_forall_isIso_filtrationAt_map`).
* For `i ≤ j`, the cofiber of `F^j ⟶ F^i` is the functor
  `TauCeti.FilteredDerivedCategory.cofiber`, the cofiber `CategoryTheory.NatTrans.derivedCofiber`
  of the transition, computed by the mapping cone of the transition map of a representing complex.
  The triangles `F^j ⟶ F^i ⟶ cofib ⟶ F^j[1]` (`CategoryTheory.NatTrans.derivedCofiberTriangle`)
  are functorial in `F` and distinguished. The graded pieces are `gr^i F = cofib(F^{i+1} ⟶ F^i)`
  (`TauCeti.FilteredDerivedCategory.gr`).
* The filtration shift `F{n}`, with `(F{n})^i = F^{i+n}`
  (`TauCeti.FilteredDerivedCategory.filteredShift`), shifts the graded pieces by the same
  convention: `gr^i(F{n}) ≅ gr^{i+n} F` (`TauCeti.FilteredDerivedCategory.filteredShiftCompGrIso`).
* When filtered colimits of shape `ℤᵒᵖ` exist and are exact in `C`, as they are for modules, the
  underlying object `colim_{i → -∞} F^i` is the functor
  `TauCeti.FilteredDerivedCategory.underlying`.

For a filtration `X : ℤᵒᵖ ⥤ C` of a single object, placed in one degree, the graded piece `gr^i` is
zero exactly when `X^{i+1} ⟶ X^i` is an isomorphism. So the constant filtration of an object `M` has
all graded pieces zero, although its underlying object is `M`
(`TauCeti.FilteredDerivedCategory.isZero_cofiber_obj_singleFunctor_obj_const`,
`TauCeti.FilteredDerivedCategory.underlyingObjSingleFunctorObjConstIso`). If `X^{i+1} = 0`, then
`gr^i` is `X^i`; if instead `X^i = 0`, then `gr^i` is `X^{i+1}[1]`, so its cohomology one degree
lower is `X^{i+1}`: the graded piece of a filtration with a non-injective transition is not the
cokernel of that transition
(`TauCeti.FilteredDerivedCategory.isZero_homologyFunctor_cofiber_obj_singleFunctor_obj_iff`).

## References

* B. Bhatt, M. Morrow, P. Scholze, *Topological Hochschild homology and integral p-adic Hodge
  theory*, Publ. Math. IHÉS 129 (2019), §5.1.
* O. Gwilliam, D. Pavlov, *Enhancing the filtered derived category*, J. Pure Appl. Algebra 222
  (2018), Definitions 2.1–2.3.
* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, Remark 2.4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated DerivedCategory

universe w w' v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The *filtered derived category* of an abelian category `C`: the derived category of the
abelian category `ℤᵒᵖ ⥤ C` of decreasingly filtered objects `⋯ ⟶ F^{i+1} ⟶ F^i ⟶ ⋯` of `C`. -/
abbrev FilteredDerivedCategory [HasDerivedCategory.{w'} (ℤᵒᵖ ⥤ C)] : Type _ :=
  DerivedCategory (ℤᵒᵖ ⥤ C)

namespace FilteredDerivedCategory

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} (ℤᵒᵖ ⥤ C)]

/-- The `i`-th step `F ↦ F^i` of a filtered object, the triangulated functor induced on derived
categories by the exact functor of evaluation at `i`. -/
abbrev filtrationAt (i : ℤ) : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  ((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategory

variable {C}

/-- For `i ≤ j`, the transition `X^j ⟶ X^i` of filtered objects `X : ℤᵒᵖ ⥤ C`, as a natural
transformation between the evaluations at `j` and at `i`. -/
abbrev transition {i j : ℤ} (h : i ≤ j) :
    (evaluation ℤᵒᵖ C).obj (op j) ⟶ (evaluation ℤᵒᵖ C).obj (op i) :=
  (evaluation ℤᵒᵖ C).map (homOfLE h).op

/-- For `i ≤ j`, the transition map `F^j ⟶ F^i` of filtered objects of the derived category. -/
abbrev filtrationAtMap {i j : ℤ} (h : i ≤ j) : filtrationAt C j ⟶ filtrationAt C i :=
  (transition h).mapDerivedCategory

@[simp]
lemma filtrationAtMap_refl (i : ℤ) : filtrationAtMap (le_refl i) = 𝟙 (filtrationAt C i) := by
  have : (homOfLE (le_refl i)).op = 𝟙 (op i) := Subsingleton.elim _ _
  rw [filtrationAtMap, transition, this, CategoryTheory.Functor.map_id,
    NatTrans.mapDerivedCategory_id]

@[reassoc (attr := simp)]
lemma filtrationAtMap_comp {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
    filtrationAtMap (C := C) hjk ≫ filtrationAtMap hij = filtrationAtMap (hij.trans hjk) := by
  rw [← NatTrans.mapDerivedCategory_comp, transition, transition, ← Functor.map_comp]
  -- the two morphisms `op k ⟶ op i` of the preorder `ℤᵒᵖ` coincide
  rfl

/-- A morphism of filtered objects is an isomorphism exactly when it is an isomorphism on every
step `F^i ⟶ G^i`. -/
lemma isIso_iff_forall_isIso_filtrationAt_map {F G : FilteredDerivedCategory C} (f : F ⟶ G) :
    IsIso f ↔ ∀ i : ℤ, IsIso ((filtrationAt C i).map f) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  rw [DerivedCategory.isIso_iff]
  intro n
  rw [NatTrans.isIso_iff_isIso_app]
  intro i
  have := h (unop i)
  have : IsIso ((homologyFunctor C n).map ((filtrationAt C (unop i)).map f)) := inferInstance
  exact (NatIso.isIso_map_iff
    (((evaluation ℤᵒᵖ C).obj i).mapDerivedCategoryCompHomologyFunctorIso n) f).1 this

section Cofiber

variable {i j : ℤ} (h : i ≤ j)

/-- For `i ≤ j`, the cofiber `cofib(F^j ⟶ F^i)` of the transition map of a filtered object: the
cofiber `CategoryTheory.NatTrans.derivedCofiber` of the transition between the evaluations at `j`
and at `i`. On a complex of filtered objects it is the mapping cone of the transition map, and it
sits in the distinguished triangle `F^j ⟶ F^i ⟶ cofib(F^j ⟶ F^i) ⟶ F^j[1]`
(`CategoryTheory.NatTrans.derivedCofiberTriangle_obj_distinguished`). -/
abbrev cofiber : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  (transition h).derivedCofiber

variable {h} in
/-- The cofibers attached to equal pairs of indices are isomorphic. -/
def cofiberIsoOfEq {j' : ℤ} (h' : i ≤ j') (hj : j = j') : cofiber (C := C) h ≅ cofiber h' :=
  eqToIso (by subst hj; rfl)

end Cofiber

variable (C) in
/-- The graded piece `gr^i F = cofib(F^{i+1} ⟶ F^i)` of a filtered object. It sits in the
distinguished triangle `F^{i+1} ⟶ F^i ⟶ gr^i F ⟶ F^{i+1}[1]` given by
`CategoryTheory.NatTrans.derivedCofiberTriangle`. -/
abbrev gr (i : ℤ) : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  cofiber (Int.le_add_one (le_refl i))

section Single

variable {i j : ℤ} (h : i ≤ j) (n : ℤ) (X : ℤᵒᵖ ⥤ C)

/-- For a filtration `X` of a single object placed in degree `n`, the cofiber of `X^j ⟶ X^i`
vanishes exactly when this map is an isomorphism. -/
lemma isZero_cofiber_obj_singleFunctor_obj_iff :
    IsZero ((cofiber h).obj ((singleFunctor _ n).obj X)) ↔ IsIso (X.map (homOfLE h).op) := by
  rw [NatTrans.isZero_derivedCofiber_obj_iff, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    isIso_comp_left_iff, isIso_comp_right_iff]
  exact isIso_iff_of_reflects_iso _ (singleFunctor C n)

/-- Every graded piece of the constant filtration of an object vanishes. -/
lemma isZero_cofiber_obj_singleFunctor_obj_const (M : C) :
    IsZero ((cofiber h).obj ((singleFunctor _ n).obj ((Functor.const ℤᵒᵖ).obj M))) := by
  rw [isZero_cofiber_obj_singleFunctor_obj_iff, Functor.const_obj_map]
  exact IsIso.id _

/-- For a filtration `X` of a single object placed in degree `n` with `X^j = 0`, the cofiber of
`X^j ⟶ X^i` is `X^i`, placed in degree `n`. -/
def cofiberObjSingleFunctorObjIsoOfIsZero (hX : IsZero (X.obj (op j))) :
    (cofiber h).obj ((singleFunctor _ n).obj X) ≅ (singleFunctor C n).obj (X.obj (op i)) :=
  haveI := ((transition h).isIso_derivedCofiberπ_app_iff ((singleFunctor _ n).obj X)).2
    ((((evaluation ℤᵒᵖ C).obj (op j)).isZero_mapDerivedCategory_singleFunctor_obj_iff X n).2 hX)
  (asIso ((transition h).derivedCofiberπ.app _)).symm ≪≫
    (((evaluation ℤᵒᵖ C).obj (op i)).mapDerivedCategorySingleFunctor n).app X

/-- For a filtration `X` of a single object placed in degree `n` with `X^i = 0`, the cofiber of
`X^j ⟶ X^i` is `X^j`, placed in degree `n` and shifted by one. -/
def cofiberObjSingleFunctorObjIsoShiftOfIsZero (hX : IsZero (X.obj (op i))) :
    (cofiber h).obj ((singleFunctor _ n).obj X) ≅
      ((singleFunctor C n).obj (X.obj (op j)))⟦(1 : ℤ)⟧ :=
  haveI := ((transition h).isIso_derivedCofiberδ_app_iff ((singleFunctor _ n).obj X)).2
    ((((evaluation ℤᵒᵖ C).obj (op i)).isZero_mapDerivedCategory_singleFunctor_obj_iff X n).2 hX)
  asIso ((transition h).derivedCofiberδ.app _) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
    ((((evaluation ℤᵒᵖ C).obj (op j)).mapDerivedCategorySingleFunctor n).app X)

/-- For a filtration `X` of a single object placed in degree `n` with `X^i = 0`, the cohomology of
the cofiber of `X^j ⟶ X^i` in degree `n - 1` vanishes exactly when `X^j` does. In particular the
cofiber of the non-injective map `X^j ⟶ 0` is not its cokernel, which is zero. -/
lemma isZero_homologyFunctor_cofiber_obj_singleFunctor_obj_iff (hX : IsZero (X.obj (op i))) :
    IsZero ((homologyFunctor C (n - 1)).obj ((cofiber h).obj ((singleFunctor _ n).obj X))) ↔
      IsZero (X.obj (op j)) :=
  ((homologyFunctor C (n - 1)).mapIso (cofiberObjSingleFunctorObjIsoShiftOfIsZero h n X hX ≪≫
    ((singleFunctors C).shiftIso 1 (n - 1) n (by lia)).app _) ≪≫
      (singleFunctorCompHomologyFunctorIso C (n - 1)).app _).isZero_iff

end Single

section Underlying

variable [HasColimitsOfShape ℤᵒᵖ C] [HasExactColimitsOfShape ℤᵒᵖ C]

variable (C) in
/-- The underlying object `colim_{i → -∞} F^i` of a filtered object, when colimits of shape `ℤᵒᵖ`
exist and are exact in `C`. -/
abbrev underlying : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  (colim : (ℤᵒᵖ ⥤ C) ⥤ C).mapDerivedCategory

/-- The underlying object of the constant filtration of an object `M` placed in degree `n` is `M`,
placed in degree `n`. -/
def underlyingObjSingleFunctorObjConstIso (n : ℤ) (M : C) :
    (underlying C).obj ((singleFunctor _ n).obj ((Functor.const ℤᵒᵖ).obj M)) ≅
      (singleFunctor C n).obj M :=
  have := IsFiltered.isConnected ℤᵒᵖ
  ((colim : (ℤᵒᵖ ⥤ C) ⥤ C).mapDerivedCategorySingleFunctor n).app _ ≪≫
    (singleFunctor C n).mapIso
      ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone ℤᵒᵖ M))

end Underlying

section Shift

/-- The translation `i ↦ i + n` of the indexing category `ℤᵒᵖ`. -/
def indexShift (n : ℤ) : ℤᵒᵖ ⥤ ℤᵒᵖ :=
  (Monotone.functor (f := fun i : ℤ ↦ i + n) fun _ _ hab ↦ by dsimp; lia).op

instance (n : ℤ) : PreservesFiniteLimits ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (indexShift n)) :=
  preservesFiniteLimits_of_evaluation _ fun k ↦
    inferInstanceAs (PreservesFiniteLimits ((evaluation ℤᵒᵖ C).obj ((indexShift n).obj k)))

instance (n : ℤ) :
    PreservesFiniteColimits ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (indexShift n)) :=
  preservesFiniteColimits_of_evaluation _ fun k ↦
    inferInstanceAs (PreservesFiniteColimits ((evaluation ℤᵒᵖ C).obj ((indexShift n).obj k)))

variable (C) in
/-- The filtration shift `F ↦ F{n}`, with `(F{n})^i = F^{i+n}`
(`TauCeti.FilteredDerivedCategory.filteredShiftCompFiltrationAtIso`). -/
abbrev filteredShift (n : ℤ) : FilteredDerivedCategory C ⥤ FilteredDerivedCategory C :=
  ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (indexShift n)).mapDerivedCategory

/-- The steps of the shifted filtration: `(F{n})^i = F^{i+n}`. -/
def filteredShiftCompFiltrationAtIso (n i : ℤ) :
    filteredShift C n ⋙ filtrationAt C i ≅ filtrationAt C (i + n) :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory (Iso.refl _)

/-- The cofibers of the shifted filtration: `cofib((F{n})^j ⟶ (F{n})^i)` is
`cofib(F^{j+n} ⟶ F^{i+n})`. -/
def filteredShiftCompCofiberIso (n : ℤ) {i j : ℤ} (h : i ≤ j) :
    filteredShift C n ⋙ cofiber h ≅ cofiber (Int.add_le_add_right h n) :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (ComplexShape.up ℤ))
      (((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (indexShift n)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ (NatTrans.mapHomologicalComplex (transition h)
          (ComplexShape.up ℤ)).mappingConeFunctor ⋙ DerivedCategory.Q)
      (filteredShift C n ⋙ cofiber h) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (indexShift n)).mapDerivedCategoryFactors _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (NatTrans.derivedCofiberFactors _)⟩
  -- the transition maps of the shifted complex are those of the original one, by definition
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ℤᵒᵖ ⥤ C) (ComplexShape.up ℤ))
    (((Functor.whiskeringLeft ℤᵒᵖ ℤᵒᵖ C).obj (indexShift n)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ (NatTrans.mapHomologicalComplex (transition h)
          (ComplexShape.up ℤ)).mappingConeFunctor ⋙ DerivedCategory.Q)
    ((NatTrans.mapHomologicalComplex (transition (Int.add_le_add_right h n))
      (ComplexShape.up ℤ)).mappingConeFunctor ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

/-- The graded pieces of the shifted filtration: `gr^i(F{n}) ≅ gr^{i+n} F`. -/
def filteredShiftCompGrIso (n i : ℤ) : filteredShift C n ⋙ gr C i ≅ gr C (i + n) :=
  filteredShiftCompCofiberIso n _ ≪≫ cofiberIsoOfEq _ (by lia)

end Shift

end FilteredDerivedCategory

end TauCeti
