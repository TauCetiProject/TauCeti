/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit

/-!
# Čech hypercohomology of complexes concentrated in one degree

Let `P` be a presheaf of integer-graded complexes whose values all vanish outside the degree `k`,
for instance a presheaf `F` placed in degree `k`. Its total Čech complex on a family `U` is the
Čech complex of the presheaf `P ⋙ eval k` of degree `k` terms, extended by zero to the integers
and shifted by `-k` (`TauCeti.CategoryTheory.cechTotalComplexIsoOfIsZero`). These identifications
commute with refinement maps, so for any system of families they induce
`H^(k + m)(P) ≅ H^m(P ⋙ eval k)` between Čech hypercohomology and Čech cohomology
(`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`). In degrees below `k` the Čech
hypercohomology of `P` vanishes, by
`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_lt`.

The comparison passes through the flip of the extended Čech bicomplex, which is concentrated in
its column `k`. Its total complex is that column shifted by `-k`, the column being the Čech
complex of the degree `k` terms.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25: total Čech complexes of complexes of
  presheaves, which for a complex in a single degree recover the Čech complex of §20.9.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex₂

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasZeroObject A] [HasProducts.{w} A]
  [HasCoproducts.{0} A]

section FixedFamily

variable {ι κ : Type w} (U : ι → C) {V : κ → C} (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (k : ℤ)
  (hP : ∀ X q, q ≠ k → IsZero ((P.obj X).X q))

omit [HasCoproducts.{0} A] in
include hP in
/-- The rows of the zero-extended Čech bicomplex away from the degree `k` vanish. -/
private lemma isZero_flip_extend_cechComplexFunctor_obj_X (q : ℤ) (hq : q ≠ k) :
    IsZero (HomologicalComplex₂.flip
      (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat) |>.X q) := by
  refine IsZero.of_iso ?_ (extendedCechRowIso U P q)
  apply (ComplexShape.embeddingUpNat.extendFunctor A).map_isZero
  exact (cechComplexFunctor U).map_isZero (Functor.isZero _ fun X ↦ hP X q hq)

/-- **The total Čech complex of a complex concentrated in one degree.** If the values of a
presheaf of complexes `P` vanish outside the degree `k`, its total Čech complex on a family `U`
is the Čech complex of the presheaf of degree `k` terms, extended by zero to the integers and
shifted by `-k`. -/
def cechTotalComplexIsoOfIsZero :
    (cechTotalComplexFunctor U).obj P ≅
      (((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).extend
        ComplexShape.embeddingUpNat)⟦-k⟧ :=
  (HomologicalComplex₂.totalFlipIso
    (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat) _).symm ≪≫
    (shiftIsoTotalOfIsZero ((flipFunctor A _ _).obj
      (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)) k
        (isZero_flip_extend_cechComplexFunctor_obj_X U P k hP)).symm ≪≫
    (shiftFunctor _ (-k)).mapIso (extendedCechRowIso U P k)

/-- The comparison `cechTotalComplexIsoOfIsZero` commutes with the maps induced by raw
refinements of families. -/
@[reassoc]
lemma cechTotalComplexMap_comp_cechTotalComplexIsoOfIsZero_hom
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechTotalComplexMap P φ ≫ (cechTotalComplexIsoOfIsZero U P k hP).hom =
      (cechTotalComplexIsoOfIsZero V P k hP).hom ≫
        (HomologicalComplex.extendMap
          (cechComplexMap (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) φ)
            ComplexShape.embeddingUpNat)⟦-k⟧' := by
  let g := HomologicalComplex.extendMap (cechComplexMap P φ) ComplexShape.embeddingUpNat
  have hflip : total.map g (ComplexShape.up ℤ) ≫
      (HomologicalComplex₂.totalFlipIso
        (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat) _).inv =
        (HomologicalComplex₂.totalFlipIso
          (((cechComplexFunctor V).obj P).extend ComplexShape.embeddingUpNat) _).inv ≫
          total.map ((flipFunctor A _ _).map g) (ComplexShape.up ℤ) := by
    rw [Iso.comp_inv_eq, Category.assoc, total_map_flip_totalFlipIso_hom, Iso.inv_hom_id_assoc]
  simp only [cechTotalComplexIsoOfIsZero, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    cechTotalComplexMap_def]
  have hshift := shiftIsoTotalOfIsZero_hom_naturality ((flipFunctor A _ _).obj
    (((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat)) k
    (isZero_flip_extend_cechComplexFunctor_obj_X U P k hP)
    (isZero_flip_extend_cechComplexFunctor_obj_X V P k hP) ((flipFunctor A _ _).map g)
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hshift
  rw [reassoc_of% hflip, reassoc_of% hshift.symm, ← Functor.map_comp,
    extendedCechRowIso_hom_comp_cechComplexMap, Functor.map_comp, Category.assoc,
    Category.assoc]
  -- the two sides differ only in writing the flip as `flipFunctor.obj`, which unfolds to `flip`
  rfl

end FixedFamily

variable [CategoryWithHomology A] {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]
  (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (k : ℤ) (hP : ∀ X q, q ≠ k → IsZero ((P.obj X).X q))
  (n : ℤ) (m : ℕ) (h : k + m = n)

/-- The fixed-family comparison of total cohomology in degree `n = k + m` with Čech cohomology in
degree `m`. -/
private def homologyCechTotalComplexIsoOfIsZero {ι : Type w} (U : ι → C) :
    ((cechTotalComplexFunctor U).obj P).homology n ≅
      ((cechComplexFunctor U).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k)).homology
        m :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).mapIso
      (cechTotalComplexIsoOfIsZero U P k hP) ≪≫
    ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso (-k) n m
      (by omega)).app _ ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := m) rfl

/-- The fixed-family comparison commutes with the maps induced by raw refinements. -/
private lemma homologyMap_cechTotalComplexMap_comp_homologyCechTotalComplexIsoOfIsZero_hom
    {ι κ : Type w} {U : ι → C} {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    HomologicalComplex.homologyMap (cechTotalComplexMap P φ) n ≫
        (homologyCechTotalComplexIsoOfIsZero P k hP n m h U).hom =
      (homologyCechTotalComplexIsoOfIsZero P k hP n m h V).hom ≫
        HomologicalComplex.homologyMap
          (cechComplexMap (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) φ) m := by
  simp only [homologyCechTotalComplexIsoOfIsZero, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc,
    cechTotalComplexMap_comp_cechTotalComplexIsoOfIsZero_hom,
    HomologicalComplex.homologyMap_comp_assoc,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app_assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]

/-- **Čech hypercohomology of a complex concentrated in one degree.** If the values of a
presheaf of complexes `P` vanish outside the degree `k`, then for any system of families its
degree `k + m` Čech hypercohomology is the degree `m` Čech cohomology of the presheaf
`P ⋙ eval k` of its degree `k` terms. -/
def cechHypercohomologyIsoOfIsZero :
    (cechHypercohomology A E hE n).obj P ≅
      (cechCohomology A E hE m).obj (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) :=
  HasColimit.isoOfNatIso (NatIso.ofComponents
    (fun j ↦ homologyCechTotalComplexIsoOfIsZero P k hP n m h (E j).obj)
    fun {i j} f ↦ by
      rw [Functor.flip_obj_map, cechHypercohomologyDiagram_map A E hE n f (hE (leOfHom f)).some,
        cechCohomologyDiagram_flip_obj_map E hE m _ f (hE (leOfHom f)).some,
        cechTotalComplexHomologyMap_app]
      exact homologyMap_cechTotalComplexMap_comp_homologyCechTotalComplexIsoOfIsZero_hom
        P k hP n m h _)

/-- On the structure map of a family `E j`, `cechHypercohomologyIsoOfIsZero` is induced by
`cechTotalComplexIsoOfIsZero` on cohomology, followed by the identifications of the cohomology of
a shifted complex and of an extended complex. -/
@[reassoc (attr := simp)]
lemma cechHypercohomologyι_app_cechHypercohomologyIsoOfIsZero_hom (j : J) :
    (cechHypercohomologyι E hE n j).app P ≫ (cechHypercohomologyIsoOfIsZero E hE P k hP n m h).hom =
      HomologicalComplex.homologyMap (cechTotalComplexIsoOfIsZero (E j).obj P k hP).hom n ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso (-k) n m
          (by omega)).hom.app _ ≫
        (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := m) rfl).hom ≫
        (cechCohomologyι E hE m j).app (P ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) k) := by
  rw [cechHypercohomologyι_app, cechCohomologyι_app]
  -- the component of the natural isomorphism is the triple composite, up to associativity
  exact (HasColimit.ι_isoOfNatIso_hom _ j).trans
    ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

end TauCeti.CategoryTheory
