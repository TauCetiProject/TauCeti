/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Colimit
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stupid
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Basic

/-!
# Spectral objects of total Čech complexes and their refinement independence

Let `Φ : ι' ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)` be a diagram of presheaves of integer-graded complexes,
for instance the filtration of one presheaf of complexes `P` by internal degree, whose pieces
are the presheaves of brutal truncations `σ^{≥ s} P`
(`TauCeti.CategoryTheory.presheafStupidFiltration`). For a family `U`,
applying the total Čech complex to `Φ` gives a diagram of complexes, hence a spectral object
`TauCeti.CategoryTheory.cechTotalSpectralObject Φ U` (`CochainComplex.spectralObject`). When
`ι' = EInt` it has a spectral sequence, and when moreover `Φ.obj ⊥` is zero its abutment is the
total Čech cohomology of `Φ.obj ⊤` (`TauCeti.CategoryTheory.cechTotalSpectralObjectAbutmentIso`),
compatibly with refinement maps.

A morphism of families `φ : U ⟶ V` induces a morphism of spectral objects in the reverse direction
(`TauCeti.CategoryTheory.cechTotalSpectralObjectMap`). It does not depend on `φ`
(`TauCeti.CategoryTheory.cechTotalSpectralObjectMap_eq`): the totalized refinement prism is natural
in the coefficients (`TauCeti.CategoryTheory.cechTotalComplexMapHomotopy_hom_naturality`), so it
gives homotopies compatible with the transition maps of `Φ`, and compatible homotopies induce the
same morphism of spectral objects (`CochainComplex.spectralObjectMap_eq_of_homotopy`). The prism
lowers the Čech degree and preserves the internal degree, so for the internal-degree filtration
this is the refinement independence of every page, the first page included.

Consequently, for a preorder of families ordered towards refinements, the spectral objects form a
diagram (`TauCeti.CategoryTheory.cechTotalSpectralObjectDiagram`), although no coherent choice of
raw refinement functions is given, and so do their spectral sequences when `ι' = EInt`
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceDiagram`). When colimits of the shape of the
preorder exist and are exact, as filtered colimits of modules are, the colimit of this diagram is
computed page by page (`TauCeti.CategoryTheory.cechTotalSpectralSequence`): every page functor
preserves these colimits (`CategoryTheory.SpectralSequence.preservesColimitsOfShape_pageFunctor`),
so `isColimitOfPreserves` identifies each page of the colimit with the colimit of the pages. This
is the pagewise filtered colimit of the fixed-family spectral sequences.

## Main definitions

* `TauCeti.CategoryTheory.presheafStupidFiltration P`: the filtration of a presheaf of complexes
  by internal degree, whose piece at `n : ℤ` vanishes in the degrees `< -n`
  (`TauCeti.CategoryTheory.isZero_presheafStupidFiltration_obj_obj_X`).
* `TauCeti.CategoryTheory.presheafStupidFiltrationι P a`: the inclusion of a piece of that
  filtration into `P`, an isomorphism in the degrees `≥ -a`
  (`TauCeti.CategoryTheory.isIso_presheafStupidFiltrationι_app_f`), and an isomorphism at `⊤`
  and, when `P` vanishes below `b`, at every `a ≥ -b`
  (`TauCeti.CategoryTheory.isIso_presheafStupidFiltrationι_of_le`).
* `TauCeti.CategoryTheory.cokernelPresheafStupidFiltrationEvalIso P q`: the graded piece
  `σ^{≥ -q-1} P / σ^{≥ -q} P` of that filtration has the degree `-q-1` terms of `P`.
* `TauCeti.CategoryTheory.presheafStupidFiltrationGradedPieceSequence P q`: the sequence of graded
  pieces `σ^{≥ -q-1} P / σ^{≥ -q} P ⟶ σ^{≥ -q-2} P / σ^{≥ -q} P ⟶ σ^{≥ -q-2} P / σ^{≥ -q-1} P`.
* `TauCeti.CategoryTheory.cechTotalSpectralObject Φ U`: the spectral object of the total Čech
  complexes of the diagram `Φ` on the family `U`.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectDiagram Φ E hE`: the diagram of these spectral
  objects over a preorder of families.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectAbutmentIso`: for `ι' = EInt` and `Φ.obj ⊥`
  zero, the abutment is the total Čech cohomology of `Φ.obj ⊤`.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceDiagramIso Φ E hE`: for `ι' = EInt`, the diagram
  of spectral sequences is the diagram of spectral objects followed by the spectral sequence
  functor.
* `TauCeti.CategoryTheory.cechTotalSpectralSequence Φ E hE`: for `ι' = EInt`, the colimit of the
  spectral sequences over the preorder of families.

## Main results

* `TauCeti.CategoryTheory.isZero_cokernel_presheafStupidFiltration_map_obj_X`: the graded piece
  `σ^{≥ -q-1} P / σ^{≥ -q} P` of the filtration by internal degree vanishes outside the degree
  `-q-1`.
* `TauCeti.CategoryTheory.presheafStupidFiltrationGradedPieceSequence_connecting_eq`: through the
  identifications of the outer graded pieces with the terms of `P`, the map between them induced by
  the differential of the middle graded piece is the differential of `P`.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectMap_eq`: the morphism of spectral objects induced
  by a raw refinement does not depend on it.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectMap_hom_app_abutmentIso_hom`: the
  identification of the abutments intertwines refinement maps.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25, equation (20.25.0.2) and the computation
  following it: the refinement prism for complexes of presheaves, which preserves the internal
  degree.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w t v u v' u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  {ι κ : Type w} {U : ι → C} {V : κ → C}

/-! ### The filtration by internal degree -/

/-- The filtration of a presheaf of integer-graded complexes by internal degree: at `n : ℤ` it is
the presheaf `X ↦ σ^{≥ -n} P(X)` of brutal truncations, at `⊥` the zero presheaf and at `⊤` the
presheaf `P` itself (`CochainComplex.stupidFiltrationFunctor`). Its total Čech complexes on a
family are filtered by the internal degree, which the Čech differential and the refinement maps
preserve and the internal differential raises. -/
abbrev presheafStupidFiltration (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ) :=
  (P ⋙ CochainComplex.stupidFiltrationFunctor A).flip

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- The piece at `⊥` of the filtration of a presheaf of complexes by internal degree is zero. -/
lemma isZero_presheafStupidFiltration_obj_bot (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    IsZero ((presheafStupidFiltration P).obj ⊥) :=
  Functor.isZero _ fun X ↦
    CochainComplex.isZero_filtrationFunctor_obj_bot _ (P.obj X).monotone_stupidFiltration

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- The transition maps of the filtration of a presheaf of complexes by internal degree are
monomorphisms. -/
instance mono_presheafStupidFiltration_map (P : Cᵒᵖ ⥤ CochainComplex A ℤ) {a b : EInt}
    (f : a ⟶ b) : Mono ((presheafStupidFiltration P).map f) :=
  have (X : Cᵒᵖ) : Mono (((presheafStupidFiltration P).map f).app X) := by
    simp only [Functor.flip_map_app, Functor.comp_obj]
    -- `stupidFiltrationFunctor_obj` cannot rewrite the object under `.map f`, whose type depends
    -- on it, so its definitional equality (it holds by `rfl`) is used through `inferInstanceAs`
    exact inferInstanceAs (Mono ((CochainComplex.filtrationFunctor _ _).map f))
  NatTrans.mono_of_mono_app _

/-- The inclusion `X ↦ ((presheafStupidFiltration P).obj a).obj X ⟶ P(X)` of the piece at
`a : EInt` of the filtration of a presheaf of complexes by internal degree into the presheaf: at
`a = n : ℤ` it is the inclusion `σ^{≥ -n} P(X) ⟶ P(X)`, at `⊥` the zero map and at `⊤` an
isomorphism. -/
def presheafStupidFiltrationι (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (a : EInt) :
    (presheafStupidFiltration P).obj a ⟶ P where
  app X := CochainComplex.filtrationFunctorArrow _ (P.obj X).monotone_stupidFiltration a
  naturality _ _ g := by
    rw [Functor.flip_obj_map, Functor.comp_map, CochainComplex.stupidFiltrationFunctor_map]
    exact (CochainComplex.filtrationFunctorMap_app_comp (P.map g) _ a).trans
      (Category.assoc _ _ _).symm

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
@[simp]
lemma presheafStupidFiltrationι_app (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (a : EInt) (X : Cᵒᵖ) :
    (presheafStupidFiltrationι P a).app X =
      CochainComplex.filtrationFunctorArrow _ (P.obj X).monotone_stupidFiltration a :=
  (rfl)

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- The inclusions of the pieces of the filtration by internal degree commute with its transition
maps. -/
@[reassoc (attr := simp)]
lemma presheafStupidFiltration_map_comp_presheafStupidFiltrationι
    (P : Cᵒᵖ ⥤ CochainComplex A ℤ) {a b : EInt} (f : a ⟶ b) :
    (presheafStupidFiltration P).map f ≫ presheafStupidFiltrationι P b =
      presheafStupidFiltrationι P a := by
  ext X : 2
  exact CochainComplex.filtrationFunctor_map_comp_arrow _ _ f

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- In the degrees `i ≥ -n`, the inclusion of `σ^{≥ -n} P(X)` into `P(X)` is an isomorphism. -/
lemma isIso_presheafStupidFiltrationι_app_f (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (X : Cᵒᵖ)
    {n i : ℤ} (hi : -n ≤ i) : IsIso (((presheafStupidFiltrationι P n).app X).f i) := by
  rw [presheafStupidFiltrationι_app, CochainComplex.filtrationFunctorArrow_coe,
    HomologicalComplex.comp_f]
  exact IsIso.comp_isIso' ((HomologicalComplex.eval A _ i).map_isIso (eqToHom _))
    (CochainComplex.isIso_stupidFiltration_arrow_f (K := P.obj X) hi)

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- In the degrees `i < -n`, the piece `σ^{≥ -n} P(X)` of the filtration by internal degree
vanishes. -/
lemma isZero_presheafStupidFiltration_obj_obj_X (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (X : Cᵒᵖ)
    {n i : ℤ} (hi : i < -n) : IsZero ((((presheafStupidFiltration P).obj n).obj X).X i) :=
  (CochainComplex.isZero_stupidFiltration_X (K := P.obj X) hi).of_iso
    ((HomologicalComplex.eval A _ i).mapIso
      (eqToIso (CochainComplex.filtrationFunctor_obj_coe _ _ n)))

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- The inclusion of the piece at `⊤` of the filtration by internal degree into the presheaf is
an isomorphism. -/
instance isIso_presheafStupidFiltrationι_top (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    IsIso (presheafStupidFiltrationι P ⊤) :=
  have (X : Cᵒᵖ) : IsIso ((presheafStupidFiltrationι P ⊤).app X) := by
    rw [presheafStupidFiltrationι_app]
    exact CochainComplex.isIso_filtrationFunctorArrow_top _ _
  NatIso.isIso_of_isIso_app _

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] in
/-- For a presheaf of complexes vanishing below `b`, the inclusion of the piece `σ^{≥ -n} P` of
the filtration by internal degree into `P` is an isomorphism when `n ≥ -b`: both vanish in the
degrees `< -n`. -/
lemma isIso_presheafStupidFiltrationι_of_le (P : Cᵒᵖ ⥤ CochainComplex A ℤ) {b : ℤ}
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) {n : ℤ} (hn : -b ≤ n) :
    IsIso (presheafStupidFiltrationι P n) := by
  have (X : Cᵒᵖ) : IsIso ((presheafStupidFiltrationι P n).app X) := by
    have (i : ℤ) : IsIso (((presheafStupidFiltrationι P n).app X).f i) := by
      by_cases hi : -n ≤ i
      · exact isIso_presheafStupidFiltrationι_app_f P X hi
      · exact ⟨0, (isZero_presheafStupidFiltration_obj_obj_X P X (by lia)).eq_of_src _ _,
          (hP X i (by lia)).eq_of_src _ _⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  exact NatIso.isIso_of_isIso_app _

/-! ### The graded pieces of the filtration by internal degree -/

section Stupid

variable (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (q : ℤ)

omit [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A]

/-- The cokernel sequence `σ^{≥ -q} P ⟶ σ^{≥ -q-1} P ⟶ σ^{≥ -q-1} P / σ^{≥ -q} P` is short exact
at every object and in every degree. -/
private lemma shortExact_cokernelSequence_presheafStupidFiltration_map (X : Cᵒᵖ) (i : ℤ) :
    ((ShortComplex.cokernelSequence ((presheafStupidFiltration P).map
      (TauCeti.eIntHomOfLE (lt_add_one q).le))).map
        ((evaluation Cᵒᵖ (CochainComplex A ℤ)).obj X ⋙
          HomologicalComplex.eval A (ComplexShape.up ℤ) i)).ShortExact :=
  (TauCeti.cokernelSequence_shortExact _).map_of_exact _

/-- The graded piece `σ^{≥ -q-1} P / σ^{≥ -q} P` of the filtration of a presheaf of complexes by
internal degree vanishes outside the degree `-q-1`. -/
lemma isZero_cokernel_presheafStupidFiltration_map_obj_X (X : Cᵒᵖ) {i : ℤ} (hi : i ≠ -(q + 1)) :
    IsZero (((cokernel ((presheafStupidFiltration P).map
      (TauCeti.eIntHomOfLE (lt_add_one q).le))).obj X).X i) := by
  have hS := shortExact_cokernelSequence_presheafStupidFiltration_map P q X i
  rcases lt_or_gt_of_ne hi with hi | hi
  · -- below the degree `-q-1`, the middle term `σ^{≥ -q-1} P(X)` vanishes
    have := hS.epi_g
    exact IsZero.of_epi (((cokernel.π ((presheafStupidFiltration P).map
      (TauCeti.eIntHomOfLE (lt_add_one q).le))).app X).f i)
      (isZero_presheafStupidFiltration_obj_obj_X P X (n := q + 1) hi)
  · -- above it, both pieces are `P(X)`, so the first map is an isomorphism
    refine hS.isIso_f_iff.1 ?_
    have h₁ := isIso_presheafStupidFiltrationι_app_f P X (n := q) (i := i) (by lia)
    have h₂ := isIso_presheafStupidFiltrationι_app_f P X (n := q + 1) (i := i) (by lia)
    have w := congrArg (fun φ ↦ (φ.app X).f i)
      (presheafStupidFiltration_map_comp_presheafStupidFiltrationι P
        (TauCeti.eIntHomOfLE (lt_add_one q).le))
    rw [NatTrans.comp_app, HomologicalComplex.comp_f] at w
    rw [← w] at h₁
    exact IsIso.of_isIso_comp_right
      ((((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le)).app X).f i)
      (((presheafStupidFiltrationι P (q + 1 : ℤ)).app X).f i)

/-- In the degree `-q-1`, the projection of `σ^{≥ -q-1} P` onto the graded piece
`σ^{≥ -q-1} P / σ^{≥ -q} P` is an isomorphism, since `σ^{≥ -q} P` vanishes there. -/
instance isIso_whiskerRight_cokernel_π_presheafStupidFiltration_map :
    IsIso (Functor.whiskerRight (cokernel.π ((presheafStupidFiltration P).map
      (TauCeti.eIntHomOfLE (lt_add_one q).le))) (HomologicalComplex.eval A _ (-(q + 1)))) :=
  have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight (cokernel.π ((presheafStupidFiltration P).map
      (TauCeti.eIntHomOfLE (lt_add_one q).le))) (HomologicalComplex.eval A _ (-(q + 1)))).app X) :=
    (shortExact_cokernelSequence_presheafStupidFiltration_map P q X (-(q + 1))).isIso_g_iff.2
      (isZero_presheafStupidFiltration_obj_obj_X P X (n := q) (by lia))
  NatIso.isIso_of_isIso_app _

/-- In the degree `-q-1`, the inclusion of `σ^{≥ -q-1} P` into `P` is an isomorphism. -/
instance isIso_whiskerRight_presheafStupidFiltrationι :
    IsIso (Functor.whiskerRight (presheafStupidFiltrationι P (q + 1 : ℤ))
      (HomologicalComplex.eval A _ (-(q + 1)))) :=
  have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight (presheafStupidFiltrationι P (q + 1 : ℤ))
      (HomologicalComplex.eval A _ (-(q + 1)))).app X) :=
    isIso_presheafStupidFiltrationι_app_f P X le_rfl
  NatIso.isIso_of_isIso_app _

/-- The presheaf of degree `-q-1` terms of the graded piece `σ^{≥ -q-1} P / σ^{≥ -q} P` of the
filtration by internal degree is the presheaf of degree `-q-1` terms of `P`. -/
def cokernelPresheafStupidFiltrationEvalIso :
    cokernel ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le)) ⋙
        HomologicalComplex.eval A (ComplexShape.up ℤ) (-(q + 1)) ≅
      P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) (-(q + 1)) :=
  (asIso (Functor.whiskerRight (cokernel.π ((presheafStupidFiltration P).map
      (TauCeti.eIntHomOfLE (lt_add_one q).le))) (HomologicalComplex.eval A _ (-(q + 1))))).symm ≪≫
    asIso (Functor.whiskerRight (presheafStupidFiltrationι P (q + 1 : ℤ))
      (HomologicalComplex.eval A _ (-(q + 1))))

/-- The identification `cokernelPresheafStupidFiltrationEvalIso` sends the projection of
`σ^{≥ -q-1} P` onto the graded piece to the inclusion `σ^{≥ -q-1} P ⟶ P`, in degree `-q-1`. -/
@[reassoc (attr := simp)]
lemma whiskerRight_cokernel_π_comp_cokernelPresheafStupidFiltrationEvalIso_hom :
    Functor.whiskerRight (cokernel.π ((presheafStupidFiltration P).map
        (TauCeti.eIntHomOfLE (lt_add_one q).le))) (HomologicalComplex.eval A _ (-(q + 1))) ≫
      (cokernelPresheafStupidFiltrationEvalIso P q).hom =
    Functor.whiskerRight (presheafStupidFiltrationι P (q + 1 : ℤ))
      (HomologicalComplex.eval A _ (-(q + 1))) := by
  simp [cokernelPresheafStupidFiltrationEvalIso]

/-- The sequence of graded pieces
`σ^{≥ -q-1} P / σ^{≥ -q} P ⟶ σ^{≥ -q-2} P / σ^{≥ -q} P ⟶ σ^{≥ -q-2} P / σ^{≥ -q-1} P` of the
filtration by internal degree. Its outer terms are concentrated in the adjacent degrees `-q-1` and
`-q-2`, and on total Čech complexes its connecting map is the first differential of the spectral
sequence. -/
noncomputable abbrev presheafStupidFiltrationGradedPieceSequence :
    ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ) :=
  TauCeti.cokernelCompSequence
    ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le))
    ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))

/-- In the degree `-q-1`, the first map of `presheafStupidFiltrationGradedPieceSequence` is an
isomorphism, since its last term vanishes there. -/
instance isIso_whiskerRight_presheafStupidFiltrationGradedPieceSequence_f :
    IsIso (Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).f
      (HomologicalComplex.eval A _ (-(q + 1)))) :=
  have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).f
      (HomologicalComplex.eval A _ (-(q + 1)))).app X) :=
    ((TauCeti.cokernelCompSequence_shortExact _ _).map_of_exact
      ((evaluation Cᵒᵖ (CochainComplex A ℤ)).obj X ⋙
        HomologicalComplex.eval A (ComplexShape.up ℤ) (-(q + 1)))).isIso_f_iff.2
      (isZero_cokernel_presheafStupidFiltration_map_obj_X P (q + 1) X (by lia))
  NatIso.isIso_of_isIso_app _

/-- In the degree `-q-2`, the second map of `presheafStupidFiltrationGradedPieceSequence` is an
isomorphism, since its first term vanishes there. -/
instance isIso_whiskerRight_presheafStupidFiltrationGradedPieceSequence_g :
    IsIso (Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).g
      (HomologicalComplex.eval A _ (-(q + 1 + 1)))) :=
  have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).g
      (HomologicalComplex.eval A _ (-(q + 1 + 1)))).app X) :=
    ((TauCeti.cokernelCompSequence_shortExact _ _).map_of_exact
      ((evaluation Cᵒᵖ (CochainComplex A ℤ)).obj X ⋙
        HomologicalComplex.eval A (ComplexShape.up ℤ) (-(q + 1 + 1)))).isIso_g_iff.2
      (isZero_cokernel_presheafStupidFiltration_map_obj_X P q X (by lia))
  NatIso.isIso_of_isIso_app _

/-- In the degree `-q-2`, the projection of `σ^{≥ -q-2} P` onto the middle term of
`presheafStupidFiltrationGradedPieceSequence` is an isomorphism, since `σ^{≥ -q} P` vanishes
there. -/
private instance isIso_whiskerRight_cokernel_π_presheafStupidFiltration_map_comp :
    IsIso (Functor.whiskerRight (cokernel.π
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le) ≫
        (presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)))
      (HomologicalComplex.eval A _ (-(q + 1 + 1)))) :=
  have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight (cokernel.π
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le) ≫
        (presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)))
      (HomologicalComplex.eval A _ (-(q + 1 + 1)))).app X) :=
    ((TauCeti.cokernelSequence_shortExact _).map_of_exact
      ((evaluation Cᵒᵖ (CochainComplex A ℤ)).obj X ⋙
        HomologicalComplex.eval A (ComplexShape.up ℤ) (-(q + 1 + 1)))).isIso_g_iff.2
      (isZero_presheafStupidFiltration_obj_obj_X P X (n := q) (by lia))
  NatIso.isIso_of_isIso_app _

/-- In the degree `-q-1`, the inclusion `σ^{≥ -q-1} P ⟶ σ^{≥ -q-2} P` is an isomorphism, since the
graded piece `σ^{≥ -q-2} P / σ^{≥ -q-1} P` vanishes there. -/
private instance isIso_whiskerRight_presheafStupidFiltration_map_succ :
    IsIso (Functor.whiskerRight
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))
      (HomologicalComplex.eval A _ (-(q + 1)))) :=
  have (X : Cᵒᵖ) : IsIso ((Functor.whiskerRight
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))
      (HomologicalComplex.eval A _ (-(q + 1)))).app X) :=
    (shortExact_cokernelSequence_presheafStupidFiltration_map P (q + 1) X (-(q + 1))).isIso_f_iff.2
      (isZero_cokernel_presheafStupidFiltration_map_obj_X P (q + 1) X (by lia))
  NatIso.isIso_of_isIso_app _

/-- In the degree `-q-1`, the projection of `σ^{≥ -q-2} P` onto the middle term of
`presheafStupidFiltrationGradedPieceSequence`, followed by the inverse of its first map, is the
inclusion `σ^{≥ -q-2} P ⟶ P` followed by the identification
`cokernelPresheafStupidFiltrationEvalIso` of the first term with the terms of `P`. -/
private lemma whiskerRight_cokernel_π_comp_inv_presheafStupidFiltrationGradedPieceSequence_f :
    Functor.whiskerRight (cokernel.π
        ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le) ≫
          (presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)))
        (HomologicalComplex.eval A _ (-(q + 1))) ≫
      inv (Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).f
        (HomologicalComplex.eval A _ (-(q + 1)))) =
    Functor.whiskerRight (presheafStupidFiltrationι P (q + 1 + 1 : ℤ))
        (HomologicalComplex.eval A _ (-(q + 1))) ≫
      (cokernelPresheafStupidFiltrationEvalIso P q).inv := by
  rw [← cancel_epi (Functor.whiskerRight
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))
      (HomologicalComplex.eval A _ (-(q + 1)))),
    ← Functor.whiskerRight_comp_assoc, ← Functor.whiskerRight_comp_assoc,
    presheafStupidFiltration_map_comp_presheafStupidFiltrationι, Iso.eq_comp_inv,
    ← whiskerRight_cokernel_π_comp_cokernelPresheafStupidFiltrationEvalIso_hom, cancel_mono]
  -- the inclusion followed by the projection is the projection followed by the first map
  rw [← cokernel.π_desc ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le))
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le) ≫
        cokernel.π _) (by rw [← Category.assoc, cokernel.condition]),
    Functor.whiskerRight_comp_assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **The coefficient map of the graded pieces.** Read through the identifications
`cokernelPresheafStupidFiltrationEvalIso` of the outer graded pieces with the terms of `P`, the map
from the degree `-q-2` terms of the last term of `presheafStupidFiltrationGradedPieceSequence` to
the degree `-q-1` terms of its first term, induced by the differential of its middle term, is the
differential of `P`. -/
lemma presheafStupidFiltrationGradedPieceSequence_connecting_eq :
    inv (Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).g
        (HomologicalComplex.eval A _ (-(q + 1 + 1)))) ≫
      Functor.whiskerLeft (presheafStupidFiltrationGradedPieceSequence P q).X₂
        (HomologicalComplex.dNatTrans A _ (-(q + 1 + 1)) (-(q + 1))) ≫
      inv (Functor.whiskerRight (presheafStupidFiltrationGradedPieceSequence P q).f
        (HomologicalComplex.eval A _ (-(q + 1)))) =
    (cokernelPresheafStupidFiltrationEvalIso P (q + 1)).hom ≫
      Functor.whiskerLeft P (HomologicalComplex.dNatTrans A _ (-(q + 1 + 1)) (-(q + 1))) ≫
      (cokernelPresheafStupidFiltrationEvalIso P q).inv := by
  rw [IsIso.inv_comp_eq, ← cancel_epi (Functor.whiskerRight (cokernel.π
      ((presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one q).le) ≫
        (presheafStupidFiltration P).map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)))
      (HomologicalComplex.eval A _ (-(q + 1 + 1)))),
    ← Functor.whiskerLeft_comp_whiskerRight_assoc,
    whiskerRight_cokernel_π_comp_inv_presheafStupidFiltrationGradedPieceSequence_f,
    ← Functor.whiskerRight_comp_assoc]
  simp only [presheafStupidFiltrationGradedPieceSequence, cokernel.π_desc, Category.id_comp]
  rw [whiskerRight_cokernel_π_comp_cokernelPresheafStupidFiltrationEvalIso_hom_assoc,
    ← Functor.whiskerLeft_comp_whiskerRight_assoc]

end Stupid

/-! ### Spectral objects -/

section SpectralObject

variable {ι' : Type*} [Category ι'] (Φ : ι' ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ))

/-- The spectral object of the total Čech complexes of a diagram `Φ` of presheaves of complexes
on the family `W`, for instance of the filtration of a presheaf of complexes by internal degree.
-/
abbrev cechTotalSpectralObject {ν : Type w} (W : ν → C) : Abelian.SpectralObject A ι' :=
  CochainComplex.spectralObject (Φ ⋙ cechTotalComplexFunctor W)

/-- The morphism of spectral objects induced by a morphism of families `φ : U ⟶ V`, in the
reverse direction. It does not depend on `φ` (`cechTotalSpectralObjectMap_eq`). -/
def cechTotalSpectralObjectMap (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechTotalSpectralObject Φ V ⟶ cechTotalSpectralObject Φ U :=
  CochainComplex.spectralObjectMap (Functor.whiskerLeft Φ (cechTotalComplexNatTrans φ))

/-- The morphism of spectral objects induced by a morphism of families is the morphism of
spectral objects of the whiskered natural transformation of total Čech complexes, so the generic
naturality lemmas of `CochainComplex.spectralObjectMap` apply to it. -/
lemma cechTotalSpectralObjectMap_def (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechTotalSpectralObjectMap Φ φ =
      CochainComplex.spectralObjectMap (Functor.whiskerLeft Φ (cechTotalComplexNatTrans φ)) :=
  (rfl)

/-- **Refinement independence.** The morphism of spectral objects of total Čech complexes induced
by a morphism of families does not depend on the raw refinement function: the totalized prisms
are homotopies compatible with the transition maps of `Φ`. -/
theorem cechTotalSpectralObjectMap_eq (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechTotalSpectralObjectMap Φ φ = cechTotalSpectralObjectMap Φ ψ :=
  CochainComplex.spectralObjectMap_eq_of_homotopy _ _
    (fun i ↦ cechTotalComplexMapHomotopy (Φ.obj i) φ ψ)
    (fun _ _ f p q ↦ cechTotalComplexMapHomotopy_hom_naturality (Φ.map f) φ ψ p q)

@[simp]
lemma cechTotalSpectralObjectMap_id :
    cechTotalSpectralObjectMap Φ (𝟙 (FormalCoproduct.mk _ U)) = 𝟙 _ := by
  rw [cechTotalSpectralObjectMap, cechTotalComplexNatTrans_id, Functor.whiskerLeft_id']
  exact CochainComplex.spectralObjectMap_id _

@[simp]
lemma cechTotalSpectralObjectMap_comp {ν : Type w} {W : ν → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ W) :
    cechTotalSpectralObjectMap Φ (φ ≫ ψ) =
      cechTotalSpectralObjectMap Φ ψ ≫ cechTotalSpectralObjectMap Φ φ := by
  rw [cechTotalSpectralObjectMap, cechTotalComplexNatTrans_comp, Functor.whiskerLeft_comp]
  exact CochainComplex.spectralObjectMap_comp _ _

/-- A morphism of families in each direction makes the spectral objects of total Čech complexes
isomorphic: the composites induce identities by refinement independence. -/
lemma isIso_cechTotalSpectralObjectMap_of_reverse
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    IsIso (cechTotalSpectralObjectMap Φ φ) := by
  refine ⟨⟨cechTotalSpectralObjectMap Φ ψ, ?_, ?_⟩⟩
  · rw [← cechTotalSpectralObjectMap_comp, cechTotalSpectralObjectMap_eq Φ (ψ ≫ φ) (𝟙 _),
      cechTotalSpectralObjectMap_id]
  · rw [← cechTotalSpectralObjectMap_comp, cechTotalSpectralObjectMap_eq Φ (φ ≫ ψ) (𝟙 _),
      cechTotalSpectralObjectMap_id]

/-! ### Diagrams over a preorder of families -/

variable {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i))

/-- The spectral objects of total Čech complexes of `Φ` on a preorder of families, ordered
towards refinements. Transition maps are induced by any raw refinement. -/
@[expose, implicit_reducible, simps obj]
def cechTotalSpectralObjectDiagram : J ⥤ Abelian.SpectralObject A ι' where
  obj j := cechTotalSpectralObject Φ (E j).obj
  map f := cechTotalSpectralObjectMap Φ (hE (leOfHom f)).some
  map_id _ := (cechTotalSpectralObjectMap_eq Φ _ _).trans (cechTotalSpectralObjectMap_id Φ)
  map_comp _ _ := (cechTotalSpectralObjectMap_eq Φ _ _).trans
    (cechTotalSpectralObjectMap_comp Φ _ _)

/-- Any refinement between comparable families computes the transition map. -/
lemma cechTotalSpectralObjectDiagram_map {i j : J} (f : i ⟶ j) (φ : E j ⟶ E i) :
    (cechTotalSpectralObjectDiagram Φ E hE).map f = cechTotalSpectralObjectMap Φ φ :=
  cechTotalSpectralObjectMap_eq Φ _ φ

end SpectralObject

/-! ### Spectral sequences and their colimit -/

section SpectralSequence

variable (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ))
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i))

/-! ### The abutment -/

section Abutment

variable {Φ} (hΦ : IsZero (Φ.obj ⊥))

/-- When the value of `Φ` at `⊥` is zero, for instance for the filtration by internal degree
(`isZero_presheafStupidFiltration_obj_bot`), the abutment `H^n(⊥ ≤ ⊤)` of the spectral object of
the total Čech complexes of `Φ` on a family `W` is the total Čech cohomology of `Φ.obj ⊤`. It is
`CochainComplex.spectralObjectHBotIso` for `Φ ⋙ cechTotalComplexFunctor W`. -/
def cechTotalSpectralObjectAbutmentIso {ν : Type w} (W : ν → C) (n : ℤ) :
    (cechTotalSpectralObject Φ W).abutment n ≅
      ((cechTotalComplexFunctor W).obj (Φ.obj ⊤)).homology n :=
  CochainComplex.spectralObjectHBotIso _ ((cechTotalComplexFunctor W).map_isZero hΦ) ⊤ n

/-- The identification of the abutment with total Čech cohomology is
`CochainComplex.spectralObjectHBotIso`, so its lemmas apply to it. -/
lemma cechTotalSpectralObjectAbutmentIso_def {ν : Type w} (W : ν → C) (n : ℤ) :
    cechTotalSpectralObjectAbutmentIso hΦ W n =
      CochainComplex.spectralObjectHBotIso _ ((cechTotalComplexFunctor W).map_isZero hΦ) ⊤ n :=
  (rfl)

/-- The identification of the abutments with total Čech cohomology intertwines the morphism of
spectral objects induced by a morphism of families with the refinement map on total Čech
cohomology of `Φ.obj ⊤`. -/
@[reassoc]
lemma cechTotalSpectralObjectMap_hom_app_abutmentIso_hom
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℤ) :
    ((cechTotalSpectralObjectMap Φ φ).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (cechTotalSpectralObjectAbutmentIso hΦ U n).hom =
      (cechTotalSpectralObjectAbutmentIso hΦ V n).hom ≫
        HomologicalComplex.homologyMap (cechTotalComplexMap (Φ.obj ⊤) φ) n :=
  CochainComplex.spectralObjectMap_hom_app_spectralObjectHBotIso_hom _ _ _ ⊤ n

end Abutment

open Abelian.SpectralObject in
/-- The spectral sequences of the total Čech complexes of `Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)`
on a preorder of families, ordered towards refinements. Transition maps are induced by any raw
refinement, on every page. -/
@[expose, implicit_reducible, simps obj]
def cechTotalSpectralSequenceDiagram : J ⥤ E₂CohomologicalSpectralSequence A where
  obj j := (cechTotalSpectralObject Φ (E j).obj).E₂SpectralSequence
  map f := spectralSequenceMap coreE₂Cohomological ((cechTotalSpectralObjectDiagram Φ E hE).map f)
  map_id j := by
    rw [CategoryTheory.Functor.map_id]
    exact spectralSequenceMap_id _
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp]
    exact spectralSequenceMap_comp _ _ _

open Abelian.SpectralObject in
/-- Any refinement between comparable families computes the transition maps of the diagram of
spectral sequences, on every page. -/
lemma cechTotalSpectralSequenceDiagram_map {i j : J} (f : i ⟶ j) (φ : E j ⟶ E i) :
    (cechTotalSpectralSequenceDiagram Φ E hE).map f =
      spectralSequenceMap coreE₂Cohomological (cechTotalSpectralObjectMap Φ φ) := by
  dsimp only [cechTotalSpectralSequenceDiagram]
  rw [cechTotalSpectralObjectDiagram_map Φ E hE f φ]

open Abelian.SpectralObject in
/-- The diagram of spectral sequences `cechTotalSpectralSequenceDiagram` is the diagram of spectral
objects `cechTotalSpectralObjectDiagram` followed by the functor sending a spectral object to its
spectral sequence. Its components are identities. -/
def cechTotalSpectralSequenceDiagramIso :
    cechTotalSpectralSequenceDiagram Φ E hE ≅
      cechTotalSpectralObjectDiagram Φ E hE ⋙ spectralSequenceFunctor coreE₂Cohomological :=
  NatIso.ofComponents (fun j ↦ Iso.refl (cechTotalSpectralObject Φ (E j).obj).E₂SpectralSequence)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp]
lemma cechTotalSpectralSequenceDiagramIso_hom_app (j : J) :
    (cechTotalSpectralSequenceDiagramIso Φ E hE).hom.app j =
      𝟙 (cechTotalSpectralObject Φ (E j).obj).E₂SpectralSequence :=
  (rfl)

@[simp]
lemma cechTotalSpectralSequenceDiagramIso_inv_app (j : J) :
    (cechTotalSpectralSequenceDiagramIso Φ E hE).inv.app j =
      𝟙 (cechTotalSpectralObject Φ (E j).obj).E₂SpectralSequence :=
  (rfl)

variable [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

/-- The colimit over a preorder of families of the spectral sequences of total Čech complexes of
`Φ`, computed page by page: every page functor preserves colimits of this shape
(`CategoryTheory.SpectralSequence.preservesColimitsOfShape_pageFunctor`), so each page of the
colimit is the colimit of the pages (`isColimitOfPreserves`). -/
abbrev cechTotalSpectralSequence : E₂CohomologicalSpectralSequence A :=
  colimit (cechTotalSpectralSequenceDiagram Φ E hE)

end SpectralSequence

end TauCeti.CategoryTheory
