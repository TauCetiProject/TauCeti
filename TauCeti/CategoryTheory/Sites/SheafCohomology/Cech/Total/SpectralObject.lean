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
computed page by page (`TauCeti.CategoryTheory.cechTotalSpectralSequence`,
`TauCeti.CategoryTheory.isColimitCechTotalSpectralSequencePage`): this is the pagewise filtered
colimit of the fixed-family spectral sequences.

## Main definitions

* `TauCeti.CategoryTheory.presheafStupidFiltration P`: the filtration of a presheaf of complexes
  by internal degree.
* `TauCeti.CategoryTheory.cechTotalComplexNatTrans φ`: the refinement maps of total Čech complexes
  as a natural transformation of functors of the coefficients.
* `TauCeti.CategoryTheory.cechTotalSpectralObject Φ U`: the spectral object of the total Čech
  complexes of the diagram `Φ` on the family `U`.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectDiagram Φ E hE`: the diagram of these spectral
  objects over a preorder of families.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectAbutmentIso`: for `ι' = EInt` and `Φ.obj ⊥`
  zero, the abutment is the total Čech cohomology of `Φ.obj ⊤`.
* `TauCeti.CategoryTheory.cechTotalSpectralSequence Φ E hE`: for `ι' = EInt`, the colimit of the
  spectral sequences over the preorder of families.

## Main results

* `TauCeti.CategoryTheory.cechTotalComplexMapHomotopy_hom_naturality`: the totalized refinement
  prism is natural in the coefficients.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectMap_eq`: the morphism of spectral objects induced
  by a raw refinement does not depend on it.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectMap_hom_app_abutmentIso_hom`: the
  identification of the abutments intertwines refinement maps.
* `TauCeti.CategoryTheory.isColimitCechTotalSpectralSequencePage`: each page of the colimit
  spectral sequence is the colimit of the pages.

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
  Functor.isZero _ fun X ↦ CochainComplex.isZero_stupidFiltrationFunctor_obj_obj_bot (P.obj X)

/-- The total Čech complex of the piece at `⊥` of the filtration by internal degree is zero. -/
lemma isZero_cechTotalComplexFunctor_obj_presheafStupidFiltration_obj_bot
    (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    IsZero ((cechTotalComplexFunctor U).obj ((presheafStupidFiltration P).obj ⊥)) :=
  (cechTotalComplexFunctor U).map_isZero (isZero_presheafStupidFiltration_obj_bot P)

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

/-- On `H^n(f)`, read through `CochainComplex.spectralObjectHIso`, the morphism of spectral
objects induced by a morphism of families is the map in cohomology of the morphism of mapping
cones given by the refinement maps of total Čech complexes. -/
lemma cechTotalSpectralObjectMap_hom_app_hIso
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) {i j : ι'} (f : i ⟶ j) (n : ℤ) :
    ((cechTotalSpectralObjectMap Φ φ).hom n).app (ComposableArrows.mk₁ f) ≫
        (CochainComplex.spectralObjectHIso (Φ ⋙ cechTotalComplexFunctor U) f n).hom =
      (CochainComplex.spectralObjectHIso (Φ ⋙ cechTotalComplexFunctor V) f n).hom ≫
        HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.map _ _ (cechTotalComplexMap (Φ.obj i) φ)
            (cechTotalComplexMap (Φ.obj j) φ)
            (cechTotalComplexMap_naturality (Φ.obj i) (Φ.map f) φ)) n :=
  CochainComplex.spectralObjectMap_hom_app_hIso _ f n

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

include hΦ in
/-- When the value of `Φ` at `⊥` is zero, so is the map of total Čech complexes from `⊥` to `⊤`. -/
private lemma cechTotalComplex_map_bot_top_eq_zero {ν : Type w} (W : ν → C) :
    (Φ ⋙ cechTotalComplexFunctor W).map (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) = 0 :=
  ((cechTotalComplexFunctor W).map_isZero hΦ).eq_of_src _ _

include hΦ in
private lemma mono_cechTotalComplex_map_bot_top {ν : Type w} (W : ν → C) :
    Mono ((Φ ⋙ cechTotalComplexFunctor W).map (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) :=
  mono_of_source_iso_zero _ ((cechTotalComplexFunctor W).map_isZero hΦ).isoZero

/-- When the value of `Φ` at `⊥` is zero, for instance for the filtration by internal degree
(`isZero_presheafStupidFiltration_obj_bot`), the abutment `H^n(⊥ ≤ ⊤)` of the spectral object of
the total Čech complexes of `Φ` on a family `W` is the total Čech cohomology of `Φ.obj ⊤`. -/
def cechTotalSpectralObjectAbutmentIso {ν : Type w} (W : ν → C) (n : ℤ) :
    (cechTotalSpectralObject Φ W).abutment n ≅
      ((cechTotalComplexFunctor W).obj (Φ.obj ⊤)).homology n :=
  have := mono_cechTotalComplex_map_bot_top hΦ W
  CochainComplex.spectralObjectHIsoCokernel _ _ n ≪≫
    (HomologicalComplex.homologyFunctor A _ n).mapIso
      (cokernelIsoOfEq (cechTotalComplex_map_bot_top_eq_zero hΦ W) ≪≫ cokernelZeroIsoTarget)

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
        HomologicalComplex.homologyMap (cechTotalComplexMap (Φ.obj ⊤) φ) n := by
  have := mono_cechTotalComplex_map_bot_top hΦ U
  have := mono_cechTotalComplex_map_bot_top hΦ V
  dsimp only [cechTotalSpectralObjectAbutmentIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map]
  rw [cechTotalSpectralObjectMap, ← Category.assoc,
    CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom, Category.assoc,
    Category.assoc, ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 2
  rw [← cancel_epi (cokernel.π _)]
  simp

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

variable [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]

/-- The colimit over a preorder of families of the spectral sequences of total Čech complexes of
`Φ`, computed page by page (`isColimitCechTotalSpectralSequencePage`). -/
abbrev cechTotalSpectralSequence : E₂CohomologicalSpectralSequence A :=
  colimit (cechTotalSpectralSequenceDiagram Φ E hE)

/-- The structure map from the spectral sequence of a family to the colimit spectral sequence. -/
abbrev cechTotalSpectralSequenceι (j : J) :
    (cechTotalSpectralObject Φ (E j).obj).E₂SpectralSequence ⟶ cechTotalSpectralSequence Φ E hE :=
  colimit.ι (cechTotalSpectralSequenceDiagram Φ E hE) j

/-- **Pagewise colimits.** Each page of the colimit spectral sequence is the colimit of the pages
of the spectral sequences of the families. -/
def isColimitCechTotalSpectralSequencePage (r : ℤ) (hr : 2 ≤ r) :
    IsColimit ((SpectralSequence.pageFunctor A _ 2 r hr).mapCocone
      (colimit.cocone (cechTotalSpectralSequenceDiagram Φ E hE))) :=
  isColimitOfPreserves (SpectralSequence.pageFunctor A _ 2 r hr) (colimit.isColimit _)

end SpectralSequence

end TauCeti.CategoryTheory
