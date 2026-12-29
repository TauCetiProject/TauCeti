/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.HomComplex.Cohomology
public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public import TauCeti.Algebra.Homology.Embedding.Regrade

/-!
# Cohomology of linear Hom complexes

In a linear preadditive category, Mathlib's cohomology-class equivalences show that the
additive Hom complex and `CochainComplex.linearHomComplex` are exact in the same degrees,
and hence are acyclic together. No abelian hypothesis on the category is needed.

`CochainComplex.HomComplex.homologyLinearEquiv_homologyπ` computes the cohomology class
corresponding to a cycle in the linear Hom complex.

The `n`-th cohomology of `CochainComplex.linearHomComplex R K L` is the `R`-module of morphisms
`K ⟶ L⟦n⟧` in the homotopy category (`TauCeti.linearHomComplexHomologyLinearEquiv`). This
identification is natural: the maps induced on cohomology by postcomposition and precomposition
with chain maps correspond to composition in the homotopy category. The naturality rests on
`CochainComplex.HomComplex.homologyLinearEquiv_homologyMap_symm_mk`, which computes the map
induced on cohomology classes by any chain map of linear Hom complexes.

An `R`-linear functor acts on the cohomology of linear Hom complexes as the functor it induces on
homotopy categories, followed by the shift commutation
(`TauCeti.linearHomComplexHomologyLinearEquiv_homologyMap_linearHomComplexMap`).
-/

public section

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
  HomologicalComplex ComplexShape

universe v u w

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] (R : Type w) [Ring R] [Linear R C]

/-- A chain map `Φ` of linear Hom complexes acts on cohomology classes through its action on
cocycles: under `CochainComplex.HomComplex.homologyLinearEquiv`, the map induced by `Φ` in
degree `n` sends the class of a cocycle `x` to the class of the cocycle `Φ x`. -/
theorem homologyLinearEquiv_homologyMap_symm_mk {C' : Type*} [Category.{v} C'] [Preadditive C']
    [Linear R C'] {K L : CochainComplex C ℤ} {K' L' : CochainComplex C' ℤ}
    (Φ : linearHomComplex R K L ⟶ linearHomComplex R K' L') {n : ℤ} (x : Cocycle K L n)
    (y : Cocycle K' L' n) (hy : (y : Cochain K' L' n) = (Φ.f n).hom (x : Cochain K L n)) :
    homologyLinearEquiv R K' L' n
        ((HomologicalComplex.homologyMap Φ n).hom ((homologyLinearEquiv R K L n).symm
          (CohomologyClass.mk x))) = CohomologyClass.mk y := by
  let γ := ShortComplex.leftHomologyMapData ((HomologicalComplex.shortComplexFunctor _ _ n).map Φ)
    (linearLeftHomologyData R K L n) (linearLeftHomologyData R K' L' n)
  have h := congr(($(γ.homologyMap_comm)).hom ((homologyLinearEquiv R K L n).symm
    (CohomologyClass.mk x)))
  have hπ := congr(($(γ.commπ)).hom x)
  have hK : γ.φK.hom x = y := Cocycle.ext (congr(($(γ.commi)).hom x).trans hy.symm)
  -- `homologyLinearEquiv` is the isomorphism of the left homology data, and the projection of
  -- that left homology data is `CohomologyClass.mk`.
  have he : (linearLeftHomologyData R K L n).homologyIso.hom.hom
      ((homologyLinearEquiv R K L n).symm (CohomologyClass.mk x)) =
        (linearLeftHomologyData R K L n).π.hom x :=
    (homologyLinearEquiv R K L n).apply_symm_apply _
  refine h.trans ?_
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hπ
  exact (congrArg γ.φH.hom he).trans (hπ.trans (congrArg _ hK))

/-- The homology class of a cycle corresponds to the cohomology class of its cocycle. -/
theorem homologyLinearEquiv_homologyπ {K L : CochainComplex C ℤ} {m : ℤ}
    (x : (linearHomComplex R K L).cycles m) (z : Cocycle K L m)
    (hz : (linearHomComplex R K L).iCycles m x = (z : Cochain K L m)) :
    homologyLinearEquiv R K L m ((linearHomComplex R K L).homologyπ m x) =
      CohomologyClass.mk z := by
  let d := linearLeftHomologyData R K L m
  have he : d.cyclesIso.hom x = z := by
    apply Cocycle.ext
    have h := congr($(d.cyclesIso_hom_comp_i) x)
    simp only [ConcreteCategory.comp_apply] at h
    -- The inclusion of the left homology data is the cocycle coercion.
    exact h.trans hz
  have hπ := congr($(d.homologyπ_comp_homologyIso_hom) x)
  simp only [ConcreteCategory.comp_apply] at hπ
  rw [homologyLinearEquiv, Iso.toLinearEquiv_apply]
  -- The projection of the left homology data is `CohomologyClass.mk`.
  exact hπ.trans (congrArg CohomologyClass.mk he)

end CochainComplex.HomComplex

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L : CochainComplex C ℤ} (R : Type w) [Ring R] [Linear R C]

/-- The linear and additive Hom complexes are exact in the same integer degrees. -/
theorem exactAt_linearHomComplex_iff (n : ℤ) :
    (CochainComplex.linearHomComplex R K L).ExactAt n ↔ (HomComplex K L).ExactAt n := by
  rw [exactAt_homComplex_iff_subsingleton_cohomologyClass,
    HomologicalComplex.exactAt_iff_isZero_homology,
    ModuleCat.isZero_iff_subsingleton,
    (homologyLinearEquiv R K L n).toEquiv.subsingleton_congr]

/-- The linear Hom complex is acyclic exactly when the additive Hom complex is acyclic. -/
theorem acyclic_linearHomComplex_iff :
    (CochainComplex.linearHomComplex R K L).Acyclic ↔ (HomComplex K L).Acyclic :=
  forall_congr' fun n ↦ exactAt_linearHomComplex_iff R n

/-- The `n`-th cohomology of the linear Hom complex from `F` to `G` is the `R`-module of
morphisms `F ⟶ G⟦n⟧` in the homotopy category. -/
noncomputable def linearHomComplexHomologyLinearEquiv (F G : CochainComplex C ℤ) (n : ℤ) :
    (linearHomComplex R F G).homology n ≃ₗ[R]
      ((HomotopyCategory.quotient C _).obj F ⟶ (HomotopyCategory.quotient C _).obj (G⟦n⟧)) :=
  homologyLinearEquiv R F G n ≪≫ₗ CohomologyClass.homLinearEquiv R F G n

/-- The class of a cocycle `x` of degree `n` corresponds to the homotopy class of the chain map
`K ⟶ L⟦n⟧` defined by `x`. -/
@[simp]
theorem linearHomComplexHomologyLinearEquiv_symm_mk {n : ℤ} (x : Cocycle K L n) :
    linearHomComplexHomologyLinearEquiv R K L n
        ((homologyLinearEquiv R K L n).symm (CohomologyClass.mk x)) =
      (HomotopyCategory.quotient C _).map (Cocycle.equivHomShift.symm x) := by
  simp [linearHomComplexHomologyLinearEquiv]

/-- Postcomposition by a chain map `g : L ⟶ L'` acts on the cohomology of linear Hom complexes
by composition with `g⟦n⟧` in the homotopy category. -/
theorem linearHomComplexHomologyLinearEquiv_homologyMap_postcomp {L' : CochainComplex C ℤ}
    (g : L ⟶ L') {n : ℤ} (z : (linearHomComplex R K L).homology n) :
    linearHomComplexHomologyLinearEquiv R K L' n
        ((HomologicalComplex.homologyMap (linearHomComplexPostcomp R K g) n).hom z) =
      linearHomComplexHomologyLinearEquiv R K L n z ≫
        (HomotopyCategory.quotient C _).map (g⟦n⟧') := by
  obtain ⟨c, rfl⟩ := (homologyLinearEquiv R K L n).symm.surjective z
  induction c using CohomologyClass.rec with | mk x => ?_
  rw [linearHomComplexHomologyLinearEquiv_symm_mk, ← Functor.map_comp,
    ← Cocycle.equivHomShift_symm_postcomp, linearHomComplexHomologyLinearEquiv,
    LinearEquiv.trans_apply, homologyLinearEquiv_homologyMap_symm_mk R _ x (x.postcomp g) (by simp),
    CohomologyClass.homLinearEquiv_mk]

/-- An `R`-linear functor `Φ` acts on the cohomology of linear Hom complexes
(`TauCeti.linearHomComplexMap`) as the functor it induces on homotopy categories, followed by the
commutation of `Φ` with the shift. -/
theorem linearHomComplexHomologyLinearEquiv_homologyMap_linearHomComplexMap {D : Type*}
    [Category.{v} D] [Preadditive D] [Linear R D] (Φ : C ⥤ D) [Φ.Additive] [Φ.Linear R] {n : ℤ}
    (z : (linearHomComplex R K L).homology n) :
    linearHomComplexHomologyLinearEquiv R _ _ n
        ((HomologicalComplex.homologyMap (linearHomComplexMap R Φ K L) n).hom z) =
      (Φ.mapHomotopyCategory _).map (linearHomComplexHomologyLinearEquiv R K L n z) ≫
        (HomotopyCategory.quotient D _).map ((Φ.mapCochainComplexShiftIso n).hom.app L) := by
  obtain ⟨c, rfl⟩ := (homologyLinearEquiv R K L n).symm.surjective z
  induction c using CohomologyClass.rec with | mk x => ?_
  rw [linearHomComplexHomologyLinearEquiv_symm_mk, Functor.mapHomotopyCategory_map,
    ← Functor.map_comp, ← Cocycle.equivHomShift_symm_mk_map Φ x,
    linearHomComplexHomologyLinearEquiv, LinearEquiv.trans_apply,
    homologyLinearEquiv_homologyMap_symm_mk R _ x (Cocycle.mk ((x : Cochain K L n).map Φ) _ rfl _)
        (linearHomComplexMap_f_apply Φ K L n (x : Cochain K L n)).symm,
    CohomologyClass.homLinearEquiv_mk]

/-- Precomposition by a chain map `f : K' ⟶ K` acts on the cohomology of linear Hom complexes
by precomposition with `f` in the homotopy category. -/
theorem linearHomComplexHomologyLinearEquiv_homologyMap_precomp {K' : CochainComplex C ℤ}
    (f : K' ⟶ K) {n : ℤ} (z : (linearHomComplex R K L).homology n) :
    linearHomComplexHomologyLinearEquiv R K' L n
        ((HomologicalComplex.homologyMap (linearHomComplexPrecomp R f L) n).hom z) =
      (HomotopyCategory.quotient C _).map f ≫ linearHomComplexHomologyLinearEquiv R K L n z := by
  obtain ⟨c, rfl⟩ := (homologyLinearEquiv R K L n).symm.surjective z
  induction c using CohomologyClass.rec with | mk x => ?_
  rw [linearHomComplexHomologyLinearEquiv_symm_mk, ← Functor.map_comp,
    ← Cocycle.equivHomShift_symm_precomp, linearHomComplexHomologyLinearEquiv,
    LinearEquiv.trans_apply, homologyLinearEquiv_homologyMap_symm_mk R _ x (x.precomp f) (by simp),
    CohomologyClass.homLinearEquiv_mk]

/-- The homology in degree `n` of the linear Hom complex returned to homological indexing
is linearly equivalent to the module of morphisms `F ⟶ G⟦-n⟧` in the homotopy category. -/
noncomputable def restrictionLinearHomComplexHomologyLinearEquiv
    (F G : CochainComplex C ℤ) (n : ℤ) :
    ((linearHomComplex R F G).restriction embeddingDownIntUpInt).homology n ≃ₗ[R]
      ((HomotopyCategory.quotient C _).obj F ⟶ (HomotopyCategory.quotient C _).obj (G⟦-n⟧)) :=
  (restrictionDownIntUpIntHomologyIso (linearHomComplex R F G) n (-n)
    (add_neg_cancel n)).toLinearEquiv.trans
      (linearHomComplexHomologyLinearEquiv R F G (-n))

/-- The comparison is the regrading isomorphism followed by the cohomology comparison. -/
theorem restrictionLinearHomComplexHomologyLinearEquiv_apply (F G : CochainComplex C ℤ) (n : ℤ)
    (z : ((linearHomComplex R F G).restriction embeddingDownIntUpInt).homology n) :
    restrictionLinearHomComplexHomologyLinearEquiv R F G n z =
      linearHomComplexHomologyLinearEquiv R F G (-n)
        ((restrictionDownIntUpIntHomologyIso (linearHomComplex R F G) n (-n)
          (add_neg_cancel n)).hom z) := (rfl)

/-- The class of a cocycle under the regraded Hom-complex comparison. -/
@[simp]
theorem restrictionLinearHomComplexHomologyLinearEquiv_symm_mk {n : ℤ}
    (z : Cocycle K L (-n)) :
    restrictionLinearHomComplexHomologyLinearEquiv R K L n
      ((restrictionDownIntUpIntHomologyIso (linearHomComplex R K L) n (-n)
        (add_neg_cancel n)).inv ((homologyLinearEquiv R K L (-n)).symm (CohomologyClass.mk z))) =
      (HomotopyCategory.quotient C _).map (Cocycle.equivHomShift.symm z) := by
  simp [restrictionLinearHomComplexHomologyLinearEquiv]

/-- The homology class of a cycle in the regraded linear Hom complex corresponds to the
homotopy class of the cocycle with the same underlying cochain. -/
theorem restrictionLinearHomComplexHomologyLinearEquiv_homologyπ {n : ℤ}
    (x : ((linearHomComplex R K L).restriction embeddingDownIntUpInt).cycles n)
    (z : Cocycle K L (-n))
    (hz : ((linearHomComplex R K L).restriction embeddingDownIntUpInt).iCycles n x =
      (z : Cochain K L (-n))) :
    restrictionLinearHomComplexHomologyLinearEquiv R K L n
      (((linearHomComplex R K L).restriction embeddingDownIntUpInt).homologyπ n x) =
        (HomotopyCategory.quotient C _).map (Cocycle.equivHomShift.symm z) := by
  let X := linearHomComplex R K L
  let e := X.restrictionDownIntUpIntCyclesIso n (-n) (add_neg_cancel n)
  have he : X.iCycles (-n) (e.hom x) = (z : Cochain K L (-n)) := by
    have h := congr($(X.restrictionDownIntUpIntCyclesIso_hom_iCycles n (-n)
      (add_neg_cancel n)) x)
    simp only [ConcreteCategory.comp_apply] at h
    refine Eq.trans ?_ hz
    simpa [e, restrictionXIso] using h
  have hπ := congr($(X.homologyπ_restrictionDownIntUpIntHomologyIso_hom n (-n)
    (add_neg_cancel n)) x)
  simp only [ConcreteCategory.comp_apply] at hπ
  rw [restrictionLinearHomComplexHomologyLinearEquiv_apply, hπ,
    linearHomComplexHomologyLinearEquiv, LinearEquiv.trans_apply,
    homologyLinearEquiv_homologyπ R _ z he, CohomologyClass.homLinearEquiv_mk]

/-- Precomposition and postcomposition on regraded Hom-complex homology correspond to
composition in the homotopy category. -/
theorem restrictionLinearHomComplexHomologyLinearEquiv_homologyMap_precomp_postcomp
    {K' L' : CochainComplex C ℤ} (f : K' ⟶ K) (g : L ⟶ L') (n : ℤ)
    (z : ((linearHomComplex R K L).restriction embeddingDownIntUpInt).homology n) :
    restrictionLinearHomComplexHomologyLinearEquiv R K' L' n
      (homologyMap (restrictionMap (linearHomComplexPrecomp R f L ≫
        linearHomComplexPostcomp R K' g) embeddingDownIntUpInt) n z) =
      (HomotopyCategory.quotient C _).map f ≫
        restrictionLinearHomComplexHomologyLinearEquiv R K L n z ≫
          (HomotopyCategory.quotient C _).map (g⟦-n⟧') := by
  have h := restrictionDownIntUpIntHomologyIso_hom_naturality
    (linearHomComplex R K L) n (-n) (add_neg_cancel n)
    (linearHomComplexPrecomp R f L ≫ linearHomComplexPostcomp R K' g)
  simp only [restrictionLinearHomComplexHomologyLinearEquiv_apply]
  have hz := congr($(h) z)
  simp only [ConcreteCategory.comp_apply, homologyMap_comp] at hz
  rw [hz]
  simp [linearHomComplexHomologyLinearEquiv_homologyMap_postcomp,
    linearHomComplexHomologyLinearEquiv_homologyMap_precomp, Category.assoc]

end TauCeti
