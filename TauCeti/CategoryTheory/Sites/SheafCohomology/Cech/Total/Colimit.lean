/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Augmentation

/-!
# Cover-colimit Čech hypercohomology

For a preorder of indexed families, ordered towards refinements, total Čech cohomology
forms a diagram even though no coherent choice of raw refinement functions is given.
The total refinement prism makes the transition maps independent of these choices.
The colimit of this diagram is Čech hypercohomology for the system of families.

The construction is functorial in presheaves of integer-graded complexes. It uses the native
direct-sum total with differential `δ + (-1)^p d`. It does not require a lower bound;
no convergence or derived comparison for unbounded complexes is asserted.

The descent map and its uniqueness allow comparison maps to be constructed from compatible
fixed-family cohomology maps. The augmentations from the sections over a terminal object, followed
by the structure maps, agree for all families of a directed system
(`homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_eq`), and the
composite is an isomorphism as soon as the augmentations of all finer families are
quasi-isomorphisms in that degree
(`isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app`), and likewise
when this holds along a final subsystem
(`isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_of_final`).
The specialization to small systems of open covers is in
`TauCeti.Topology.Sheaves.Cech.Hypercohomology`.

## References

* The formal construction follows the ordinary Čech colimit API in
  `TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit`, especially
  `TauCeti.CategoryTheory.cechCohomologyDiagram`, `TauCeti.CategoryTheory.cechCohomology`,
  and `TauCeti.CategoryTheory.cechCohomologyDesc`, adapted here to total Čech cohomology.
* The Stacks Project, Cohomology of Sheaves, §20.25, especially equation (20.25.0.2),
  for refinement independence, and §20.15 for the cover-colimit construction.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  (A : Type u') [Category.{v'} A] [Preadditive A] [HasZeroObject A]
  [HasProducts.{w} A] [HasCoproducts.{0} A] [CategoryWithHomology A]
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) (n : ℤ)

/-- Total Čech cohomology of the families in `E`, as a diagram of functors of the
coefficient complex. Transition maps are induced by any raw refinement.
The body is exposed and implicitly reducible so that its objects compute to fixed-family total
cohomology functors, including when matching simplification lemmas. -/
@[expose, implicit_reducible, simps obj]
def cechHypercohomologyDiagram : J ⥤ (Cᵒᵖ ⥤ CochainComplex A ℤ) ⥤ A where
  obj j := cechTotalComplexFunctor (E j).obj ⋙ HomologicalComplex.homologyFunctor A _ n
  map f := cechTotalComplexHomologyMap A n (hE (leOfHom f)).some
  map_id _ := (cechTotalComplexHomologyMap_eq A n _ _).trans
    (cechTotalComplexHomologyMap_id A n)
  map_comp _ _ := (cechTotalComplexHomologyMap_eq A n _ _).trans
    (cechTotalComplexHomologyMap_comp A n _ _)

instance (j : J) : ((cechHypercohomologyDiagram A E hE n).obj j).Additive := by
  rw [cechHypercohomologyDiagram_obj]
  infer_instance

instance : (cechHypercohomologyDiagram A E hE n).flip.Additive where
  map_add := by
    intros
    ext j
    exact Functor.map_add ((cechHypercohomologyDiagram A E hE n).obj j)

/-- Any refinement between comparable families computes the transition map. -/
lemma cechHypercohomologyDiagram_map {i j : J} (f : i ⟶ j) (φ : E j ⟶ E i) :
    (cechHypercohomologyDiagram A E hE n).map f = cechTotalComplexHomologyMap A n φ :=
  cechTotalComplexHomologyMap_eq A n _ φ

variable [HasColimitsOfShape J A]

/-- Čech hypercohomology for a system of families is the colimit of fixed-family total
cohomology, functorially in the presheaf of complexes. The body is exposed so that its objects
compute to colimits, as required by the structure and descent maps. -/
@[expose]
def cechHypercohomology : (Cᵒᵖ ⥤ CochainComplex A ℤ) ⥤ A :=
  (cechHypercohomologyDiagram A E hE n).flip ⋙ colim

instance : (cechHypercohomology A E hE n).Additive := by
  unfold cechHypercohomology
  infer_instance

/-- The hypercohomology object is the colimit of the fixed-family total cohomology diagram. -/
lemma cechHypercohomology_obj (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    (cechHypercohomology A E hE n).obj P =
      colimit ((cechHypercohomologyDiagram A E hE n).flip.obj P) :=
  (rfl)

/-- A coefficient morphism induces the map of the pointwise colimits. -/
lemma cechHypercohomology_map {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) :
    (cechHypercohomology A E hE n).map α =
      colim.map ((cechHypercohomologyDiagram A E hE n).flip.map α) :=
  (rfl)

variable {A}

/-- The structure map from a family's total cohomology, natural in the coefficient complex. -/
def cechHypercohomologyι (j : J) :
    cechTotalComplexFunctor (E j).obj ⋙ HomologicalComplex.homologyFunctor A _ n ⟶
      cechHypercohomology A E hE n :=
  (pointwiseCocone (cechHypercohomologyDiagram A E hE n)).ι.app j

variable (A)

/-- The pointwise colimit cocone for total Čech cohomology, natural in the coefficient
complex. Its point and legs are the public hypercohomology functor and structure maps. The
body is implicitly reducible so their types match in downstream simplification lemmas. -/
@[expose, implicit_reducible, simps]
def cechHypercohomologyCocone : Cocone (cechHypercohomologyDiagram A E hE n) where
  pt := cechHypercohomology A E hE n
  ι :=
    { app := cechHypercohomologyι E hE n
      naturality i j f := by
        unfold cechHypercohomologyι
        exact (pointwiseCocone (cechHypercohomologyDiagram A E hE n)).ι.naturality f }

/-- Hypercohomology is the colimit in the functor category, computed pointwise. -/
def isColimitCechHypercohomologyCocone :
    IsColimit (cechHypercohomologyCocone A E hE n) :=
  pointwiseIsColimit (cechHypercohomologyDiagram A E hE n)

variable {A}

/-- The structure maps are the insertions into the colimit. -/
lemma cechHypercohomologyι_app (j : J) (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    (cechHypercohomologyι E hE n j).app P =
      colimit.ι ((cechHypercohomologyDiagram A E hE n).flip.obj P) j :=
  (rfl)

/-- Structure maps respect the transition maps of the diagram. -/
@[reassoc (attr := simp)]
lemma cechHypercohomologyDiagram_map_comp_cechHypercohomologyι {i j : J} (f : i ⟶ j) :
    (cechHypercohomologyDiagram A E hE n).map f ≫ cechHypercohomologyι E hE n j =
      cechHypercohomologyι E hE n i :=
  (pointwiseCocone (cechHypercohomologyDiagram A E hE n)).w f

/-- Structure maps respect every raw refinement between comparable families. -/
@[reassoc]
lemma cechTotalComplexHomologyMap_comp_cechHypercohomologyι
    {i j : J} (h : i ≤ j) (φ : E j ⟶ E i) :
    cechTotalComplexHomologyMap A n φ ≫ cechHypercohomologyι E hE n j =
      cechHypercohomologyι E hE n i := by
  rw [← cechHypercohomologyDiagram_map A E hE n (homOfLE h) φ]
  exact cechHypercohomologyDiagram_map_comp_cechHypercohomologyι E hE n (homOfLE h)

/-- Pointwise structure maps respect every raw refinement between comparable families. -/
@[reassoc]
lemma homologyMap_cechTotalComplexMap_comp_cechHypercohomologyι_app
    {i j : J} (h : i ≤ j) (φ : E j ⟶ E i) (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫
        (cechHypercohomologyι E hE n j).app P = (cechHypercohomologyι E hE n i).app P := by
  have hφ := NatTrans.congr_app
    (cechTotalComplexHomologyMap_comp_cechHypercohomologyι E hE n h φ) P
  rw [NatTrans.comp_app, cechTotalComplexHomologyMap_app] at hφ
  exact hφ

/-- Pointwise structure maps commute with coefficient morphisms. -/
@[reassoc]
lemma cechHypercohomologyι_naturality (j : J)
    {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) :
    (cechHypercohomologyι E hE n j).app P ≫ (cechHypercohomology A E hE n).map α =
      HomologicalComplex.homologyMap ((cechTotalComplexFunctor (E j).obj).map α) n ≫
        (cechHypercohomologyι E hE n j).app Q :=
  ((cechHypercohomologyι E hE n j).naturality α).symm

variable {E hE n} in
/-- Natural transformations out of hypercohomology are determined by the structure maps. -/
lemma cechHypercohomology_hom_ext {G : (Cᵒᵖ ⥤ CochainComplex A ℤ) ⥤ A}
    {f g : cechHypercohomology A E hE n ⟶ G}
    (h : ∀ j, cechHypercohomologyι E hE n j ≫ f = cechHypercohomologyι E hE n j ≫ g) :
    f = g :=
  (isColimitCechHypercohomologyCocone A E hE n).hom_ext h

variable {E hE n} in
/-- Maps out of hypercohomology are determined by their composites with all structure maps. -/
@[ext]
lemma cechHypercohomology_obj_hom_ext {P : Cᵒᵖ ⥤ CochainComplex A ℤ} {Y : A}
    {f g : (cechHypercohomology A E hE n).obj P ⟶ Y}
    (h : ∀ j, (cechHypercohomologyι E hE n j).app P ≫ f =
      (cechHypercohomologyι E hE n j).app P ≫ g) : f = g :=
  colimit.hom_ext h

/-- A compatible family of maps out of fixed-family total cohomology descends uniquely to
hypercohomology. Compatibility is stated for arbitrary raw refinements, not chosen ones. -/
def cechHypercohomologyDesc {P : Cᵒᵖ ⥤ CochainComplex A ℤ} {Y : A}
    (f : ∀ j, ((cechTotalComplexFunctor (E j).obj).obj P).homology n ⟶ Y)
    (hf : ∀ ⦃i j : J⦄, i ≤ j → ∀ φ : E j ⟶ E i,
      HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫ f j = f i) :
    (cechHypercohomology A E hE n).obj P ⟶ Y :=
  colimit.desc ((cechHypercohomologyDiagram A E hE n).flip.obj P)
    { pt := Y
      ι :=
        { app := f
          naturality _ j h := by
            rw [Functor.flip_obj_map, cechHypercohomologyDiagram_map A E hE n h
              (hE (leOfHom h)).some, cechTotalComplexHomologyMap_app]
            exact (hf (leOfHom h) _).trans (Category.comp_id _).symm } }

/-- The descended map has the prescribed composite with each structure map. -/
@[reassoc (attr := simp)]
lemma cechHypercohomologyι_app_cechHypercohomologyDesc
    {P : Cᵒᵖ ⥤ CochainComplex A ℤ} {Y : A}
    (f : ∀ j, ((cechTotalComplexFunctor (E j).obj).obj P).homology n ⟶ Y)
    (hf : ∀ ⦃i j : J⦄, i ≤ j → ∀ φ : E j ⟶ E i,
      HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫ f j = f i) (j : J) :
    (cechHypercohomologyι E hE n j).app P ≫ cechHypercohomologyDesc E hE n f hf = f j :=
  colimit.ι_desc _ j

/-- A system in which every family is refined by an empty family has zero hypercohomology
in every integer degree. -/
lemma isZero_cechHypercohomology_obj (hE₀ : ∀ j, ∃ k, j ≤ k ∧ IsEmpty (E k).I)
    (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
    IsZero ((cechHypercohomology A E hE n).obj P) := by
  refine (IsZero.iff_id_eq_zero _).2 (cechHypercohomology_obj_hom_ext fun j ↦ ?_)
  obtain ⟨k, hjk, hk⟩ := hE₀ j
  let := hk
  have hzero : (cechHypercohomologyι E hE n k).app P = 0 :=
    ((HomologicalComplex.homologyFunctor A _ n).map_isZero
      (isZero_cechTotalComplexFunctor_obj (E k).obj P)).eq_of_src _ _
  have hι := NatTrans.congr_app
    (cechHypercohomologyDiagram_map_comp_cechHypercohomologyι E hE n (homOfLE hjk)) P
  rw [NatTrans.comp_app, hzero, comp_zero] at hι
  rw [← hι, zero_comp, zero_comp]

/-! ### The augmentation from sections over a terminal object -/

section Augmentation

variable {E hE n} {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ CochainComplex A ℤ)

/-- The augmentations into the total Čech complexes of comparable families, followed by the
structure maps, agree in hypercohomology. -/
lemma homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_of_le {i j : J}
    (h : i ≤ j) :
    HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E i).obj hT P) n ≫
        (cechHypercohomologyι E hE n i).app P =
      HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E j).obj hT P) n ≫
        (cechHypercohomologyι E hE n j).app P := by
  rw [← cechTotalComplexAugmentation_refinement (E j).obj hT P (hE h).some,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    homologyMap_cechTotalComplexMap_comp_cechHypercohomologyι_app E hE n h (hE h).some P]

/-- **The augmentation into hypercohomology does not depend on the family.** In a directed system
of families, the augmentations into the total Čech complexes of any two families, followed by
the structure maps, agree in hypercohomology. -/
lemma homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_eq
    [IsDirectedOrder J] (i j : J) :
    HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E i).obj hT P) n ≫
        (cechHypercohomologyι E hE n i).app P =
      HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E j).obj hT P) n ≫
        (cechHypercohomologyι E hE n j).app P := by
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  exact (homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_of_le hT P
    hik).trans
    (homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_of_le hT P hjk).symm

/-- The augmentation into hypercohomology through a family is natural in the presheaf of
complexes. -/
@[reassoc]
lemma homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_naturality (j : J)
    {Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) :
    HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E j).obj hT P) n ≫
        (cechHypercohomologyι E hE n j).app P ≫ (cechHypercohomology A E hE n).map α =
      HomologicalComplex.homologyMap (α.app (Opposite.op T)) n ≫
        HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E j).obj hT Q) n ≫
          (cechHypercohomologyι E hE n j).app Q := by
  rw [cechHypercohomologyι_naturality, ← HomologicalComplex.homologyMap_comp_assoc,
    cechTotalComplexAugmentation_naturality, HomologicalComplex.homologyMap_comp_assoc]

/-- **Augmentations that are eventually isomorphisms along a final subsystem give an isomorphism
onto hypercohomology.** Let `Φ : J' ⥤ J` be a final functor from a directed order, such as the
inclusion of a cofinal subsystem of families. If the augmentations into the total Čech complexes of
the families `E (Φ.obj k)` for all `k ≥ j` induce isomorphisms in degree `n`, then the augmentation
through `Φ.obj j` followed by its structure map is an isomorphism onto hypercohomology, since the
diagram restricted along `Φ` is constant from `j` on. -/
lemma isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_of_final
    {J' : Type*} [Preorder J'] [IsDirectedOrder J'] (Φ : J' ⥤ J) [Φ.Final] (j : J')
    (h : ∀ k, j ≤ k →
      IsIso (HomologicalComplex.homologyMap
        (cechTotalComplexAugmentation (E (Φ.obj k)).obj hT P) n)) :
    IsIso (HomologicalComplex.homologyMap
        (cechTotalComplexAugmentation (E (Φ.obj j)).obj hT P) n ≫
      (cechHypercohomologyι E hE n (Φ.obj j)).app P) := by
  have : Nonempty J' := ⟨j⟩
  let D := (cechHypercohomologyDiagram A E hE n).flip.obj P
  have heventual : (Φ ⋙ D).IsEventuallyConstantFrom j := by
    intro k f
    have := h k (leOfHom f)
    have := h j le_rfl
    dsimp only [D, Functor.comp_map, Functor.flip_obj_map]
    rw [cechHypercohomologyDiagram_map A E hE n (Φ.map f) (hE (leOfHom (Φ.map f))).some,
      cechTotalComplexHomologyMap_app]
    have hf := congrArg (fun a ↦ HomologicalComplex.homologyMap a n)
      (cechTotalComplexAugmentation_refinement (E (Φ.obj k)).obj hT P
        (hE (leOfHom (Φ.map f))).some)
    simp only [HomologicalComplex.homologyMap_comp] at hf
    exact IsIso.of_isIso_fac_left hf
  rw [cechHypercohomologyι_app, ← colimit.ι_pre D Φ j]
  exact IsIso.comp_isIso' (h j le_rfl) (IsIso.comp_isIso'
    (heventual.isIso_ι_of_isColimit (colimit.isColimit (Φ ⋙ D)))
    (Functor.Final.colimit_pre_isIso Φ))

/-- **Augmentations that are eventually isomorphisms give an isomorphism onto hypercohomology.**
In a directed system of families, if the augmentations into the total Čech complexes of all
families finer than `j` induce isomorphisms in degree `n`, then the augmentation through `j`
followed by its structure map is an isomorphism onto hypercohomology, since the diagram is
constant from `j` on. -/
lemma isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app
    [IsDirectedOrder J] (j : J)
    (h : ∀ k, j ≤ k →
      IsIso (HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E k).obj hT P) n)) :
    IsIso (HomologicalComplex.homologyMap (cechTotalComplexAugmentation (E j).obj hT P) n ≫
      (cechHypercohomologyι E hE n j).app P) :=
  isIso_homologyMap_cechTotalComplexAugmentation_comp_cechHypercohomologyι_app_of_final hT P
    (𝟭 J) j h

end Augmentation

end TauCeti.CategoryTheory
