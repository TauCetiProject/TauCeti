/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.SpectralObject

/-!
# The first page of the spectral sequences of total Čech complexes

Let `Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)` be a diagram of presheaves of integer-graded
complexes whose transition map `Φ_q ⟶ Φ_{q+1}` is a monomorphism, for instance the filtration of a
presheaf of complexes `P` by internal degree (`TauCeti.CategoryTheory.presheafStupidFiltration`).
On a fixed family `U`, the total Čech complexes of the cokernel sequence
`Φ_q ⟶ Φ_{q+1} ⟶ Φ_{q+1}/Φ_q` are short exact, when the coefficient category has exact products of
the Čech shapes and exact countable coproducts, as categories of modules do, so the total Čech
complex of `Φ_{q+1}/Φ_q` is a cokernel (`TauCeti.CategoryTheory.cokernelCechTotalComplexIso`,
proved alongside the long exact coefficient sequence). So the first page (numbered `2` in
Mathlib's indexing) of the spectral sequence of the total Čech complexes of `Φ`
is, at `(p, q)`, the total Čech cohomology in degree `p + q` of the graded piece `Φ_{q+1}/Φ_q`
(`TauCeti.CategoryTheory.cechTotalSpectralObjectFirstPageXIso`), compatibly with refinement maps.
For a preorder of families with exact colimits, the first page of the pagewise colimit of these
spectral sequences is therefore the Čech hypercohomology of the graded piece
(`TauCeti.CategoryTheory.cechTotalSpectralSequenceFirstPageXIso`).

When `Φ_q ⟶ Φ_{q+1}` and `Φ_{q+1} ⟶ Φ_{q+2}` are monomorphisms, the total Čech complexes of the
sequence of graded pieces `Φ_{q+1}/Φ_q ⟶ Φ_{q+2}/Φ_q ⟶ Φ_{q+2}/Φ_{q+1}` are short exact
(`TauCeti.CategoryTheory.shortExact_cokernelCompSequence_map_cechTotalComplexFunctor`), and the
first differential from `(p, q + 1)` to `(p + 2, q)` is its connecting map: on a fixed family the
connecting map of total Čech cohomology
(`TauCeti.CategoryTheory.cechTotalSpectralObject_first_page_d_eq`), and on the colimit the
connecting map `TauCeti.CategoryTheory.cechHypercohomologyδ` of the long exact Čech
hypercohomology sequence (`TauCeti.CategoryTheory.cechTotalSpectralSequence_first_page_d_eq`).
This follows from the description of the first differential of the spectral sequence of a
filtered complex as a connecting map (`CochainComplex.spectralSequence_first_page_d_eq_of_eq`),
since the cokernels of the total Čech complexes are the total Čech complexes of the cokernels.

For the filtration by internal degree the graded piece `σ^{≥ -q-1} P / σ^{≥ -q} P` is the
presheaf of degree `-q-1` terms of `P`, placed in that degree: its values vanish in every other
degree (`TauCeti.CategoryTheory.isZero_cokernel_presheafStupidFiltration_map_obj_X`), and its
presheaf of degree `-q-1` terms is that of `P`
(`TauCeti.CategoryTheory.cokernelPresheafStupidFiltrationEvalIso`). Combined with the Čech
hypercohomology of a complex concentrated in one degree
(`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`), this identifies the first page of the
internal-degree spectral sequence with the Čech cohomology of the terms of `P`; on a fixed family
this is `TauCeti.CategoryTheory.presheafStupidFiltrationFirstPageXIso`. The outer terms of the
sequence of graded pieces are concentrated in the adjacent degrees `-q-2` and `-q-1`, so through
these identifications the first differential is the map on Čech cohomology induced by the
differential of `P`, without sign
(`TauCeti.CategoryTheory.presheafStupidFiltration_first_page_d_eq`, from
`TauCeti.CategoryTheory.δ_comp_homologyCechTotalComplexIsoOfIsZero_hom` and
`TauCeti.CategoryTheory.presheafStupidFiltrationGradedPieceSequence_connecting_eq`).

## Main definitions

* `TauCeti.CategoryTheory.cechTotalSpectralObjectFirstPageXIso`: on a fixed family, the first page
  at `(p, q)` is the total Čech cohomology in degree `p + q` of the graded piece `Φ_{q+1}/Φ_q`.
* `TauCeti.CategoryTheory.cechTotalSpectralSequenceFirstPageXIso`: the first page of the colimit
  spectral sequence at `(p, q)` is the degree `p + q` Čech hypercohomology of the graded piece.
* `TauCeti.CategoryTheory.presheafStupidFiltrationFirstPageXIso`: for the filtration of `P` by
  internal degree, the first page on a fixed family at `(p, q)` is the degree `t` Čech cohomology
  of the terms of `P` in the internal degree `-q-1`, where `-q-1 + t = p + q`.

## Main results

* `TauCeti.CategoryTheory.cechTotalSpectralObjectFirstPageXIso_hom_naturality`: the
  fixed-family identification intertwines refinement maps.
* `TauCeti.CategoryTheory.ι_cechTotalSpectralSequenceFirstPageXIso_hom`: the colimit
  identification is induced by the fixed-family ones.
* `TauCeti.CategoryTheory.cechTotalSpectralObject_first_page_d_eq`: on a fixed family, the first
  differential is the connecting map of the total Čech complexes of the graded pieces.
* `TauCeti.CategoryTheory.cechTotalSpectralSequence_first_page_d_eq`: on the colimit, the first
  differential is the connecting map of Čech hypercohomology of the graded pieces.
* `TauCeti.CategoryTheory.presheafStupidFiltration_first_page_d_eq`: on a fixed family, the first
  differential of the internal-degree spectral sequence is induced on Čech cohomology by the
  differential of `P`.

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

/-! ### The first differential on a fixed family -/

section FirstDifferential

variable [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  {ι : Type w} (U : ι → C) [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) A]
  (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)) (p q : ℤ)
  [Mono (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))]
  [Mono (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))]

/-- The comparison of the sequence of cokernels of the total Čech complexes of
`Φ_q ⟶ Φ_{q+1} ⟶ Φ_{q+2}` with the total Čech complexes of the sequence of graded pieces
`Φ_{q+1}/Φ_q ⟶ Φ_{q+2}/Φ_q ⟶ Φ_{q+2}/Φ_{q+1}`, induced by the total Čech complexes of the
projections onto the cokernels. -/
private def cokernelCompSequenceCechTotalComplexHom :
    TauCeti.cokernelCompSequence
        ((cechTotalComplexFunctor U).map (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le)))
        ((cechTotalComplexFunctor U).map (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))) ⟶
      (TauCeti.cokernelCompSequence (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))
        (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))).map
          (cechTotalComplexFunctor U) where
  τ₁ := (cokernelCechTotalComplexIso U _).hom
  τ₂ := cokernel.desc _ ((cechTotalComplexFunctor U).map (cokernel.π _)) (by
    rw [← Functor.map_comp, ← Functor.map_comp, cokernel.condition, Functor.map_zero])
  τ₃ := (cokernelCechTotalComplexIso U _).hom
  comm₁₂ := by
    apply coequalizer.hom_ext
    simp [-cechTotalComplexFunctor_map, ← Functor.map_comp]
  comm₂₃ := by
    apply coequalizer.hom_ext
    simp [-cechTotalComplexFunctor_map, ← Functor.map_comp]

/-- **The first differential on a fixed family.** If `Φ_q ⟶ Φ_{q+1}` and `Φ_{q+1} ⟶ Φ_{q+2}` are
monomorphisms, the differential of the first page (page `2` in Mathlib's numbering) of the
spectral sequence of the total Čech complexes of `Φ` on the family `U`, from `(p, q + 1)` to
`(p + 2, q)`, is, under the identifications `cechTotalSpectralObjectFirstPageXIso` of the first
page with the total Čech cohomology of the graded pieces, the connecting map
`H^{p+q+1}(Φ_{q+2}/Φ_{q+1}) ⟶ H^{p+q+2}(Φ_{q+1}/Φ_q)` of the total Čech complexes of the short
exact sequence of graded pieces `Φ_{q+1}/Φ_q ⟶ Φ_{q+2}/Φ_q ⟶ Φ_{q+2}/Φ_{q+1}`. -/
@[reassoc]
theorem cechTotalSpectralObject_first_page_d_eq :
    (((cechTotalSpectralObject Φ U).E₂SpectralSequence).page 2).d (p, q + 1) (p + 2, q) =
      (cechTotalSpectralObjectFirstPageXIso U Φ p (q + 1) (p + (q + 1)) rfl).hom ≫
        (shortExact_cokernelCompSequence_map_cechTotalComplexFunctor U
            (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))
            (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))).δ
          (p + (q + 1)) (p + 2 + q) (by simp only [ComplexShape.up_Rel]; lia) ≫
        (cechTotalSpectralObjectFirstPageXIso U Φ (p + 2) q (p + 2 + q) rfl).inv := by
  have := mono_comp_cechTotalComplexFunctor_map U Φ (TauCeti.eIntHomOfLE (lt_add_one q).le)
  have := mono_comp_cechTotalComplexFunctor_map U Φ (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)
  have key := HomologicalComplex.HomologySequence.δ_naturality
    (cokernelCompSequenceCechTotalComplexHom U Φ q)
    (TauCeti.cokernelCompSequence_shortExact _ _)
    (shortExact_cokernelCompSequence_map_cechTotalComplexFunctor U _ _) (p + (q + 1)) (p + 2 + q)
    (by simp only [ComplexShape.up_Rel]; lia)
  refine (CochainComplex.spectralSequence_first_page_d_eq_of_eq (Φ ⋙ cechTotalComplexFunctor U)
    (p, q + 1) (p + 2, q) (Prod.ext rfl (by simp)) q (q + 1) (q + 1 + 1) rfl rfl rfl
    (p + (q + 1)) (p + 2 + q) rfl (by lia)).trans ?_
  simp only [cechTotalSpectralObjectFirstPageXIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, HomologicalComplex.homologyFunctor_map,
    Category.assoc]
  congr 1
  dsimp only [cokernelCompSequenceCechTotalComplexHom] at key
  rw [← reassoc_of% key, ← HomologicalComplex.homologyMap_comp_assoc, Iso.hom_inv_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]

end FirstDifferential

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

/-! ### The first differential of the colimit spectral sequence -/

section ColimitFirstDifferential

variable [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  (Φ : EInt ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ)) {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]
  [HasExactColimitsOfShape J A]
  [∀ (j : J) (n : ℕ), HasExactLimitsOfShape (Discrete (Fin (n + 1) → (E j).I)) A]
  (p q : ℤ) [Mono (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))]
  [Mono (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))]

open Abelian.SpectralObject in
/-- **The first differential of the colimit spectral sequence.** If `Φ_q ⟶ Φ_{q+1}` and
`Φ_{q+1} ⟶ Φ_{q+2}` are monomorphisms, the differential of the first page (page `2` in Mathlib's
numbering) of the colimit over a preorder of families of the spectral sequences of total Čech
complexes of `Φ`, from `(p, q + 1)` to `(p + 2, q)`, is, under the identifications
`cechTotalSpectralSequenceFirstPageXIso` of the first page with the Čech hypercohomology of the
graded pieces, the connecting map
`H^{p+q+1}(Φ_{q+2}/Φ_{q+1}) ⟶ H^{p+q+2}(Φ_{q+1}/Φ_q)` of the long exact Čech hypercohomology
sequence of the graded pieces `Φ_{q+1}/Φ_q ⟶ Φ_{q+2}/Φ_q ⟶ Φ_{q+2}/Φ_{q+1}`. -/
theorem cechTotalSpectralSequence_first_page_d_eq :
    ((cechTotalSpectralSequence Φ E hE).page 2).d (p, q + 1) (p + 2, q) =
      (cechTotalSpectralSequenceFirstPageXIso Φ E hE p (q + 1) (p + (q + 1)) rfl).hom ≫
        cechHypercohomologyδ E hE
          (fun j ↦ shortExact_cokernelCompSequence_map_cechTotalComplexFunctor (E j).obj
            (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))
            (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le)))
          (p + (q + 1)) (p + 2 + q) (by lia) ≫
        (cechTotalSpectralSequenceFirstPageXIso Φ E hE (p + 2) q (p + 2 + q) rfl).inv := by
  rw [← cancel_mono (cechTotalSpectralSequenceFirstPageXIso Φ E hE (p + 2) q (p + 2 + q) rfl).hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- the objects of the first page of the colimit are the colimits of those on the families
  refine (isColimitOfPreserves (SpectralSequence.pageFunctor A _ 2 2 le_rfl ⋙
    HomologicalComplex.eval A _ (p, q + 1)) (colimit.isColimit
      (cechTotalSpectralSequenceDiagram Φ E hE))).hom_ext fun j ↦ ?_
  dsimp only [Functor.mapCocone_ι_app, colimit.cocone_ι, Functor.comp_map,
    SpectralSequence.pageFunctor_map, HomologicalComplex.eval_map]
  refine (HomologicalComplex.Hom.comm_assoc _ _ _ _).trans ?_
  rw [ι_cechTotalSpectralSequenceFirstPageXIso_hom,
    ι_cechTotalSpectralSequenceFirstPageXIso_hom_assoc]
  have h := cechHypercohomologyι_app_δ E hE (fun j ↦
    shortExact_cokernelCompSequence_map_cechTotalComplexFunctor (E j).obj
      (Φ.map (TauCeti.eIntHomOfLE (lt_add_one q).le))
      (Φ.map (TauCeti.eIntHomOfLE (lt_add_one (q + 1)).le))) (p + (q + 1)) (p + 2 + q) (by lia) j
  dsimp only [TauCeti.cokernelCompSequence_X₁, TauCeti.cokernelCompSequence_X₃] at h
  rw [h]
  dsimp only [SpectralSequence.pageFunctor_obj, cechTotalSpectralSequenceDiagram_obj]
  rw [cechTotalSpectralObject_first_page_d_eq_assoc, Iso.inv_hom_id_assoc]

end ColimitFirstDifferential

/-! ### The filtration by internal degree on a fixed family -/

section InternalDegree

variable [HasFiniteProducts C] [HasProducts.{w} A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  {ι : Type w} (U : ι → C) [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) A]
  (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (p q : ℤ)

/-- **The first page of the internal-degree spectral sequence on a fixed family.** The object at
`(p, q)` of the first page (page `2` in Mathlib's numbering) of the spectral sequence of the total
Čech complexes on the family `U` of the filtration of `P` by internal degree is the degree `t`
Čech cohomology on `U` of the presheaf of terms of `P` in the internal degree `-q-1`, where
`-q-1 + t = p + q`. In the classical indexing by the internal degree `s = -q-1` and the Čech
degree `t`, this is `E₁^{s,t} = H^t(U; P^s)`. -/
def presheafStupidFiltrationFirstPageXIso (t : ℕ) (ht : -(q + 1) + t = p + q) :
    (((cechTotalSpectralObject (presheafStupidFiltration P) U).E₂SpectralSequence).page 2).X
        (p, q) ≅
      ((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A _ (-(q + 1)))).homology t :=
  cechTotalSpectralObjectFirstPageXIso U (presheafStupidFiltration P) p q (p + q) rfl ≪≫
    homologyCechTotalComplexIsoOfIsZero _ (-(q + 1))
      (fun _ _ ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P q _) (p + q) t ht U ≪≫
    (HomologicalComplex.homologyFunctor A _ t).mapIso
      ((cechComplexFunctor U).mapIso (cokernelPresheafStupidFiltrationEvalIso P q))

/-- **The first differential of the internal-degree spectral sequence on a fixed family.** Read
through the identifications `presheafStupidFiltrationFirstPageXIso` of the first page with Čech
cohomology on `U`, the differential of the first page (page `2` in Mathlib's numbering) from
`(p, q + 1)` to `(p + 2, q)` is the map `H^t(U; P^s) ⟶ H^t(U; P^{s+1})` induced on Čech cohomology
by the differential of `P` from the internal degree `s = -q-2` to `s + 1 = -q-1`, without sign. -/
theorem presheafStupidFiltration_first_page_d_eq (t : ℕ)
    (ht : -(q + 1 + 1) + t = p + (q + 1)) :
    (((cechTotalSpectralObject (presheafStupidFiltration P) U).E₂SpectralSequence).page 2).d
        (p, q + 1) (p + 2, q) =
      (presheafStupidFiltrationFirstPageXIso U P p (q + 1) t ht).hom ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor U).map
          (Functor.whiskerLeft P
            (HomologicalComplex.dNatTrans A _ (-(q + 1 + 1)) (-(q + 1))))) t ≫
        (presheafStupidFiltrationFirstPageXIso U P (p + 2) q t (by lia)).inv := by
  have key := δ_comp_homologyCechTotalComplexIsoOfIsZero_hom U
    (presheafStupidFiltrationGradedPieceSequence P q) (-(q + 1 + 1))
    (shortExact_cokernelCompSequence_map_cechTotalComplexFunctor U _ _) (-(q + 1)) (by lia)
    (fun Y _ hi ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P q Y hi)
    (fun Y _ hi ↦ isZero_cokernel_presheafStupidFiltration_map_obj_X P (q + 1) Y hi)
    (p + (q + 1)) (p + 2 + q) (by lia) t ht
  rw [presheafStupidFiltrationGradedPieceSequence_connecting_eq, ← Iso.eq_comp_inv] at key
  rw [cechTotalSpectralObject_first_page_d_eq, key]
  simp only [presheafStupidFiltrationFirstPageXIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp, Category.assoc]

end InternalDegree

end TauCeti.CategoryTheory
