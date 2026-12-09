/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.SpectralObject

/-!
# The first page of the spectral sequences of total Čech complexes

Let `Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)` be a diagram of presheaves of integer-graded
complexes whose transition map `Φ_q ⟶ Φ_{q+1}` is a monomorphism, for instance the filtration of a
presheaf of complexes `P` by internal degree (`TauCeti.CategoryTheory.presheafStupidFiltration`).
On a fixed family `U`, the total Čech complexes of the cokernel sequence
`Φ_q ⟶ Φ_{q+1} ⟶ Φ_{q+1}/Φ_q` are short exact, when the coefficient category has exact products of
the Čech shapes and exact countable coproducts, as categories of modules do. So the first page
(numbered `2` in Mathlib's indexing) of the spectral sequence of the total Čech complexes of `Φ`
is, at `(p, q)`, the total Čech cohomology in degree `p + q` of the graded piece `Φ_{q+1}/Φ_q`
(`TauCeti.CategoryTheory.cechTotalSpectralObjectFirstPageXIso`), compatibly with refinement maps.
For a preorder of families with exact colimits, the first page of the pagewise colimit of these
spectral sequences is therefore the Čech hypercohomology of the graded piece
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceFirstPageXIso`).

For the filtration by internal degree the graded piece `σ^{≥ -q-1} P / σ^{≥ -q} P` is the
presheaf of degree `-q-1` terms of `P`, placed in that degree: its values vanish in every other
degree (`TauCeti.CategoryTheory.isZero_cokernel_presheafStupidFiltration_map_obj_X`), and its
presheaf of degree `-q-1` terms is that of `P`
(`TauCeti.CategoryTheory.cokernelPresheafStupidFiltrationEvalIso`). Combined with the Čech
hypercohomology of a complex concentrated in one degree
(`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`), this identifies the first page of the
internal-degree spectral sequence with the Čech cohomology of the terms of `P`.

## Main definitions

* `TauCeti.CategoryTheory.cokernelCechTotalComplexIso`: the total Čech complex of the cokernel of
  a monomorphism of presheaves of complexes is the cokernel of the total Čech complexes.
* `TauCeti.CategoryTheory.cechTotalSpectralObjectFirstPageXIso`: on a fixed family, the first page
  at `(p, q)` is the total Čech cohomology in degree `p + q` of the graded piece `Φ_{q+1}/Φ_q`.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceFirstPageXIso`: the first page of the colimit
  spectral sequence at `(p, q)` is the degree `p + q` Čech hypercohomology of the graded piece.
* `TauCeti.CategoryTheory.cokernelPresheafStupidFiltrationEvalIso`: the graded piece of the
  filtration by internal degree has the degree `-q-1` terms of `P`.

## Main results

* `TauCeti.CategoryTheory.cechTotalSpectralObjectFirstPageXIso_hom_naturality`: the
  fixed-family identification intertwines refinement maps.
* `TauCeti.CategoryTheory.ι_cechTotalSpectralSequenceFirstPageXIso_hom`: the colimit
  identification is induced by the fixed-family ones.
* `TauCeti.CategoryTheory.isZero_cokernel_presheafStupidFiltration_map_obj_X`: the graded piece of
  the filtration by internal degree is concentrated in degree `-q-1`.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25: total Čech complexes of complexes of
  presheaves, filtered by internal degree.
* J. McCleary, *A User's Guide to Spectral Sequences*, §2.2, for the first page of the spectral
  sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A]

/-! ### Graded pieces on a fixed family -/

section FixedFamily

variable [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  {ι κ : Type w} (U : ι → C) {V : κ → C}
  [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) A]

/-- The total Čech complexes of the cokernel sequence `P ⟶ Q ⟶ Q/P` of a monomorphism of
presheaves of complexes are short exact. -/
lemma shortExact_cokernelSequence_map_cechTotalComplexFunctor
    {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    ((ShortComplex.cokernelSequence α).map (cechTotalComplexFunctor U)).ShortExact :=
  shortExact_map_cechTotalComplexFunctor U _ fun _ _ ↦
    (TauCeti.cokernelSequence_shortExact α).map_of_exact _

/-- Total Čech complexes preserve monomorphisms of presheaves of complexes. -/
instance mono_cechTotalComplexFunctor_map {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    Mono ((cechTotalComplexFunctor U).map α) :=
  (shortExact_cokernelSequence_map_cechTotalComplexFunctor U α).mono_f

/-- The total Čech complex of the cokernel of a monomorphism of presheaves of complexes is the
cokernel of its total Čech complexes: the cokernel sequence stays short exact. -/
def cokernelCechTotalComplexIso {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    cokernel ((cechTotalComplexFunctor U).map α) ≅ (cechTotalComplexFunctor U).obj (cokernel α) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (shortExact_cokernelSequence_map_cechTotalComplexFunctor U α).gIsCokernel

/-- The comparison `cokernelCechTotalComplexIso` is induced by the total Čech complex of the
projection onto the cokernel. -/
@[reassoc (attr := simp)]
lemma π_cokernelCechTotalComplexIso_hom {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    cokernel.π _ ≫ (cokernelCechTotalComplexIso U α).hom =
      (cechTotalComplexFunctor U).map (cokernel.π α) :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one

/-- `mono_cechTotalComplexFunctor_map`, stated for the composite functor
`Φ ⋙ cechTotalComplexFunctor U`, whose maps are those of `cechTotalComplexFunctor U` only up to
unfolding the composite, so that instance search finds it in this form. -/
private lemma mono_comp_cechTotalComplexFunctor_map {ι' : Type*} [Category ι']
    (Φ : ι' ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)) {a b : ι'} (f : a ⟶ b) [Mono (Φ.map f)] :
    Mono ((Φ ⋙ cechTotalComplexFunctor U).map f) :=
  mono_cechTotalComplexFunctor_map U (Φ.map f)

variable (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)) (p q n : ℤ) (hn : p + q = n)
  [Mono (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))]

/-- **The first page on a fixed family.** If `Φ_q ⟶ Φ_{q+1}` is a monomorphism, the object at
`(p, q)` of the first page (page `2` in Mathlib's numbering) of the spectral sequence of the total
Čech complexes of `Φ` on the family `U` is the total Čech cohomology in degree `n = p + q` of the
graded piece `Φ_{q+1}/Φ_q`. -/
def cechTotalSpectralObjectFirstPageXIso :
    (((cechTotalSpectralObject Φ U).E₂SpectralSequence).page 2).X (p, q) ≅
      ((cechTotalComplexFunctor U).obj
        (cokernel (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le)))).homology n :=
  have := mono_comp_cechTotalComplexFunctor_map U Φ (TauCeti.eIntHomOfLE (lt_add_one q).le)
  CochainComplex.spectralSequenceFirstPageXIsoCokernel (Φ ⋙ cechTotalComplexFunctor U) (p, q) q
      (q + 1) rfl rfl n hn.symm ≪≫
    (HomologicalComplex.homologyFunctor A _ n).mapIso (cokernelCechTotalComplexIso U _)

/-- The identification `cechTotalSpectralObjectFirstPageXIso` of the first page with the total
Čech cohomology of the graded piece is the identification of the first page with the cohomology of
the cokernel of the transition map of the total Čech complexes, followed by the map on cohomology
of `cokernelCechTotalComplexIso`. -/
lemma cechTotalSpectralObjectFirstPageXIso_hom :
    have : Mono ((Φ ⋙ cechTotalComplexFunctor U).map (TauCeti.eIntHomOfLE (lt_add_one q).le)) :=
      mono_cechTotalComplexFunctor_map U _
    (cechTotalSpectralObjectFirstPageXIso U Φ p q n hn).hom =
      (CochainComplex.spectralSequenceFirstPageXIsoCokernel (Φ ⋙ cechTotalComplexFunctor U) (p, q)
        q (q + 1) rfl rfl n hn.symm).hom ≫
        HomologicalComplex.homologyMap (cokernelCechTotalComplexIso U _).hom n :=
  (rfl)

variable [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → κ)) A]

open Abelian.SpectralObject in
/-- The identification of the first page on a fixed family with the total Čech cohomology of the
graded piece intertwines the morphism of spectral sequences induced by a morphism of families
`φ : U ⟶ V` with the refinement map on total Čech cohomology. -/
@[reassoc]
lemma cechTotalSpectralObjectFirstPageXIso_hom_naturality
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    ((spectralSequenceMap coreE₂Cohomological (cechTotalSpectralObjectMap Φ φ)).hom 2
        le_rfl).f (p, q) ≫ (cechTotalSpectralObjectFirstPageXIso U Φ p q n hn).hom =
      (cechTotalSpectralObjectFirstPageXIso V Φ p q n hn).hom ≫
        HomologicalComplex.homologyMap
          (cechTotalComplexMap (cokernel (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))) φ)
          n := by
  have := mono_comp_cechTotalComplexFunctor_map U Φ (TauCeti.eIntHomOfLE (lt_add_one q).le)
  have := mono_comp_cechTotalComplexFunctor_map V Φ (TauCeti.eIntHomOfLE (lt_add_one q).le)
  simp only [cechTotalSpectralObjectFirstPageXIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, cechTotalSpectralObjectMap_def]
  rw [CochainComplex.spectralSequenceFirstPageXIsoCokernel_hom_naturality_assoc, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 2
  apply coequalizer.hom_ext
  simp only [cokernel.π_desc_assoc, Functor.whiskerLeft_app, cechTotalComplexNatTrans_app,
    Category.assoc]
  -- The cokernels are those of `(Φ ⋙ cechTotalComplexFunctor _).map _`, which is
  -- `(cechTotalComplexFunctor _).map (Φ.map _)` only up to unfolding the composite functor, so the
  -- characterization of `cokernelCechTotalComplexIso` is applied by `exact`.
  exact (congrArg (_ ≫ ·) (π_cokernelCechTotalComplexIso_hom U _)).trans
    ((cechTotalComplexMap_naturality _
      (cokernel.π (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))) φ).symm.trans
      (π_cokernelCechTotalComplexIso_hom_assoc V _ _).symm)

end FixedFamily

/-! ### The colimit over a preorder of families -/

section Colimit

variable [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)) {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]
  [HasExactColimitsOfShape J A]
  [∀ (j : J) (n : ℕ), HasExactLimitsOfShape (Discrete (Fin (n + 1) → (E j).I)) A]
  (p q n : ℤ) (hn : p + q = n) [Mono (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))]

open Abelian.SpectralObject in
/-- **The first page of the colimit spectral sequence.** If `Φ_q ⟶ Φ_{q+1}` is a monomorphism,
the object at `(p, q)` of the first page (page `2` in Mathlib's numbering) of the colimit over a
preorder of families of the spectral sequences of total Čech complexes of `Φ` is the Čech
hypercohomology in degree `n = p + q` of the graded piece `Φ_{q+1}/Φ_q`. -/
def cechTotalSpectralSequenceFirstPageXIso :
    ((cechTotalSpectralSequence Φ E hE).page 2).X (p, q) ≅
      (cechHypercohomology A E hE n).obj
        (cokernel (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))) :=
  preservesColimitIso (SpectralSequence.pageFunctor A _ 2 2 le_rfl ⋙
      HomologicalComplex.eval A _ (p, q)) (cechTotalSpectralSequenceDiagram Φ E hE) ≪≫
    HasColimit.isoOfNatIso (NatIso.ofComponents
      (fun j ↦ cechTotalSpectralObjectFirstPageXIso (E j).obj Φ p q n hn)
      fun {i j} f ↦ by
        rw [Functor.flip_obj_map, cechHypercohomologyDiagram_map A E hE n f (hE (leOfHom f)).some,
          cechTotalComplexHomologyMap_app, Functor.comp_map, Functor.comp_map,
          cechTotalSpectralSequenceDiagram_map Φ E hE f (hE (leOfHom f)).some]
        exact cechTotalSpectralObjectFirstPageXIso_hom_naturality _ Φ p q n hn _)

/-- On the structure map of a family `E j`, the identification of the first page of the colimit
spectral sequence with the Čech hypercohomology of the graded piece is the fixed-family
identification followed by the structure map of Čech hypercohomology. -/
@[reassoc]
lemma ι_cechTotalSpectralSequenceFirstPageXIso_hom (j : J) :
    ((colimit.ι (cechTotalSpectralSequenceDiagram Φ E hE) j).hom 2 le_rfl).f (p, q) ≫
        (cechTotalSpectralSequenceFirstPageXIso Φ E hE p q n hn).hom =
      (cechTotalSpectralObjectFirstPageXIso (E j).obj Φ p q n hn).hom ≫
        (cechHypercohomologyι E hE n j).app _ := by
  rw [cechHypercohomologyι_app, cechTotalSpectralSequenceFirstPageXIso]
  refine (ι_preservesColimitIso_hom_assoc (SpectralSequence.pageFunctor A _ 2 2 le_rfl ⋙
    HomologicalComplex.eval A _ (p, q)) (cechTotalSpectralSequenceDiagram Φ E hE) j _).trans ?_
  exact HasColimit.ι_isoOfNatIso_hom _ j

end Colimit

/-! ### The graded pieces of the filtration by internal degree -/

section Stupid

variable (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (q : ℤ)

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

end Stupid

end TauCeti.CategoryTheory
