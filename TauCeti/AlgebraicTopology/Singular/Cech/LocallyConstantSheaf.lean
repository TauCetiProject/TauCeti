/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.Cech.NerveTheorem
public import TauCeti.Topology.Sheaves.Cech.LocallyConstant

/-!
# Čech cohomology of the locally constant sheaf and singular cohomology

Let `U : ι → Opens X` be an open cover of a topological space `X` and `R` a ring. When every tuple
intersection of `U` is preconnected, the Čech complex of the sheaf
`TopCat.locallyConstantAddCommGrpSheaf X R` of locally constant `R`-valued functions is the
complex of simplicial cochains of the nerve `TauCeti.TopCat.openCoverNerve U`
(`TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`).

If moreover every nonempty intersection of finitely many members of `U` is contractible, as for a
good cover of a manifold, the nerve theorem
(`TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`) identifies the cohomology of the
nerve cochains with the singular cohomology of `X`. So the Čech cohomology of `U` with coefficients
in the locally constant sheaf `R_X` is the singular cohomology `Hⁿ(X; R)`
(`TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`). This is the comparison through
which classes constructed in Čech cohomology, such as the transition class of a circle bundle in
`H²(U; ℤ_X)`, become singular cohomology classes.

The comparison is natural. For a refinement of one good cover by another, the comparison through
the finer cover, composed with the refinement map of Čech cohomology, is the comparison through the
coarser one
(`TauCeti.TopCat.`
`homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`),
so singular classes read off from Čech classes do not depend on the good cover. For a continuous
map `f : X ⟶ Y` and a good cover of `X` refining the inverse image of a good cover of `Y`, the
comparisons carry the pullback map of Čech cohomology to the pullback `f^*` on singular cohomology
(`TauCeti.TopCat.`
`homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`). Both
follow from the naturality of the identification of Čech cochains with nerve cochains
(`TauCeti.TopCat.cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom`) and of the
nerve theorem (`TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology_hom_naturality`).

## Main definitions and results

* `TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`: for an open cover with
  contractible nonempty finite intersections, the Čech cohomology with coefficients in `R_X` is the
  singular cohomology with coefficients in `R`.
* `TauCeti.TopCat.`
  `homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`: the
  comparison is compatible with refinement.
* `TauCeti.TopCat.`
  `homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`: the
  comparison is natural under pullback along continuous maps.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §15 (Čech and singular cohomology of a good cover).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.G, Corollary 4G.3
  (the nerve theorem).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti.CategoryTheory

namespace TauCeti.TopCat

variable {X : _root_.TopCat.{0}} {ι : Type} {U : ι → Opens X} (R : Type) [Ring R]

/-- If every nonempty tuple intersection is contractible, every tuple intersection is
preconnected. -/
theorem isPreconnected_piObj_of_contractibleSpace
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) (a : Fin (n + 1) → ι) :
    IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) := by
  rw [coe_piObj_eq_openCoverTupleIntersection]
  rcases (openCoverTupleIntersection U a).eq_empty_or_nonempty with h | h
  · exact h ▸ isPreconnected_empty
  · have := hU n a h
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- **Čech cohomology with locally constant coefficients is singular cohomology.** Let `U` be an
open cover of `X` such that every nonempty intersection of finitely many of its members is
contractible, such as a good cover of a manifold. Then the Čech cohomology of `U` with
coefficients in the sheaf `R_X` of locally constant `R`-valued functions is the singular
cohomology `Hⁿ(X; R)`. It is the composite of the identification of the Čech complex with the
cochains of the nerve and of the nerve theorem. -/
def cechHomologyLocallyConstantIsoSingularCohomology (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).homology n ≅
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
        (_root_.TopCat.singularCohomology.{0} (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) X n) :=
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  HomologicalComplex.homologyMapIso (cechComplexLocallyConstantIsoNerveCochains R
      (isPreconnected_piObj_of_contractibleSpace hU)) n ≪≫
    ((((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ R)).sc n).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ≪≫
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapIso
      (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
        hX hU n).symm


/-- `TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology` is the composite of the
homology isomorphism induced by `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`, the
comparison of homology with `forget₂ (ModuleCat ℤ) AddCommGrpCat`, and the inverse of the nerve
theorem `TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_def (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    letI : Projective (ModuleCat.of ℤ ℤ) :=
      ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
    cechHomologyLocallyConstantIsoSingularCohomology R hX hU n =
      HomologicalComplex.homologyMapIso (cechComplexLocallyConstantIsoNerveCochains R
          (isPreconnected_piObj_of_contractibleSpace hU)) n ≪≫
        ((((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
          (ModuleCat.of ℤ R)).sc n).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ≪≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapIso
          (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
            hX hU n).symm :=
  (rfl)

variable {κ : Type}

/-- The comparisons of the cohomology of nerve cochains with singular cohomology, through
`forget₂ (ModuleCat ℤ) AddCommGrpCat`, carry the map of nerve cohomology induced by a map of covered
spaces `f` to the pullback `f^*` on singular cohomology. -/
private theorem homologyMap_mapHomologicalComplex_comp_mapHomologyIso_hom_comp_map_inv
    {Y : _root_.TopCat.{0}} (f : X ⟶ Y) {U : ι → Opens Y} {W : κ → Opens X} (r : κ → ι)
    (hf : ∀ k, Set.MapsTo f (W k) (U (r k)))
    (hY : ⋃ i, (U i : Set Y) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hX : ⋃ k, (W k : Set X) = Set.univ)
    (hW : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection W a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection W a)) (n : ℕ) :
    HomologicalComplex.homologyMap
      (((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
        ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
          (SSet.chainComplexMap (openCoverNerveMap W U f r hf) (ModuleCat.of ℤ ℤ)).op)) n ≫
      (((((openCoverNerve W).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
        (ModuleCat.of ℤ R)).sc n).mapHomologyIso
          (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).hom ≫
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (singularCohomologyIsoOpenCoverNerveCohomology W (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
          hX hW n).inv =
    (((((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
        (ModuleCat.of ℤ R)).sc n).mapHomologyIso
          (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).hom ≫
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
          hY hU n).inv ≫
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ R) f n) := by
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  -- The nerve theorem square, with the comparisons inverted.
  have hN := singularCohomologyIsoOpenCoverNerveCohomology_hom_naturality W (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ R) U f r hf hX hW hY hU n
  have hN' : HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor ℤ
        (ModuleCat.of ℤ R)).map (SSet.chainComplexMap (openCoverNerveMap W U f r hf)
          (ModuleCat.of ℤ ℤ)).op) n ≫
        (singularCohomologyIsoOpenCoverNerveCohomology W (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
          hX hW n).inv =
      (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
          hY hU n).inv ≫
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ R) f n :=
    (Iso.comp_inv_eq _).mpr (((Iso.eq_inv_comp _).mpr hN.symm).trans
      (Category.assoc _ _ _).symm)
  -- The comparison of homology with `forget₂` is natural in the map of nerve cochains.
  have hF := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
        (SSet.chainComplexMap (openCoverNerveMap W U f r hf) (ModuleCat.of ℤ ℤ)).op))
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})
  exact ((reassoc_of% hF) _).trans (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map hN').trans
      (Functor.map_comp _ _ _))))

/-- A map of Čech complexes of locally constant sheaves which the identifications with the nerve
cochains carry to the pullback along a map of nerves induced by `f` is carried by the comparisons
with singular cohomology to the pullback `f^*`. -/
private theorem homologyMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    {Y : _root_.TopCat.{0}} (f : X ⟶ Y) {U : ι → Opens Y} {W : κ → Opens X} (r : κ → ι)
    (hf : ∀ k, Set.MapsTo f (W k) (U (r k)))
    (hY : ⋃ i, (U i : Set Y) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hX : ⋃ k, (W k : Set X) = Set.univ)
    (hW : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection W a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection W a))
    (g : (cechComplexFunctor U).obj (Y.locallyConstantAddCommGrpSheaf R).obj ⟶
      (cechComplexFunctor W).obj (X.locallyConstantAddCommGrpSheaf R).obj)
    (hg : g ≫ (cechComplexLocallyConstantIsoNerveCochains R
        (isPreconnected_piObj_of_contractibleSpace hW)).hom =
      (cechComplexLocallyConstantIsoNerveCochains R
          (isPreconnected_piObj_of_contractibleSpace hU)).hom ≫
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
          ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
            (SSet.chainComplexMap (openCoverNerveMap W U f r hf) (ModuleCat.of ℤ ℤ)).op))
    (n : ℕ) :
    HomologicalComplex.homologyMap g n ≫
        (cechHomologyLocallyConstantIsoSingularCohomology R hX hW n).hom =
      (cechHomologyLocallyConstantIsoSingularCohomology R hY hU n).hom ≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ R) f n) := by
  -- The Čech square, in homology.
  have hC : HomologicalComplex.homologyMap g n ≫ HomologicalComplex.homologyMap
        (cechComplexLocallyConstantIsoNerveCochains R
          (isPreconnected_piObj_of_contractibleSpace hW)).hom n =
      HomologicalComplex.homologyMap (cechComplexLocallyConstantIsoNerveCochains R
          (isPreconnected_piObj_of_contractibleSpace hU)).hom n ≫
        HomologicalComplex.homologyMap
          (((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
            ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
              (SSet.chainComplexMap (openCoverNerveMap W U f r hf) (ModuleCat.of ℤ ℤ)).op)) n :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · n) hg).trans
        (HomologicalComplex.homologyMap_comp _ _ n))
  -- The square of the comparisons of homology with `forget₂` and of the inverted nerve theorem.
  have hS := homologyMap_mapHomologicalComplex_comp_mapHomologyIso_hom_comp_map_inv R f r hf hY hU
    hX hW n
  rw [cechHomologyLocallyConstantIsoSingularCohomology_def,
    cechHomologyLocallyConstantIsoSingularCohomology_def]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hC).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hS)))

/-- **Naturality of the comparison with singular cohomology in refinements.** For a refinement
`φ` of an open cover `U` of `X` by an open cover `V`, both with contractible nonempty finite
intersections, the comparison of Čech cohomology with locally constant coefficients and singular
cohomology through `V`, composed with the refinement map of Čech cohomology, is the comparison
through `U`. So classes of singular cohomology read off from Čech classes on good covers do not
depend on the cover. -/
@[reassoc (attr := simp)]
theorem homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    {V : κ → Opens X} (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
    (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hX' : ⋃ k, (V k : Set X) = Set.univ)
    (hV : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection V a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection V a)) (n : ℕ) :
    HomologicalComplex.homologyMap (cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ) n ≫
        (cechHomologyLocallyConstantIsoSingularCohomology R hX' hV n).hom =
      (cechHomologyLocallyConstantIsoSingularCohomology R hX hU n).hom := by
  rw [homologyMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom R (𝟙 X) φ.f
    (fun k _ hx ↦ leOfHom (φ.φ k) hx) hX hU hX' hV _
    (cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom R φ _ _),
    _root_.TopCat.singularCohomologyMap_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Naturality of the comparison with singular cohomology in pullbacks.** Let `f : X ⟶ Y` be
continuous, `U` an open cover of `Y`, and `φ` a refinement of the inverse-image cover `f⁻¹(U)` by an
open cover `W` of `X`, with `U` and `W` having contractible nonempty finite intersections. Then the
comparisons of Čech cohomology with locally constant coefficients and singular cohomology carry
the pullback along `f` followed by the refinement along `φ` to the pullback `f^*` on singular
cohomology. -/
@[reassoc]
theorem homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    {Y : _root_.TopCat.{0}} (f : X ⟶ Y) {U : ι → Opens Y} {W : κ → Opens X}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i))
    (hY : ⋃ i, (U i : Set Y) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hX : ⋃ k, (W k : Set X) = Set.univ)
    (hW : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection W a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection W a)) (n : ℕ) :
    HomologicalComplex.homologyMap
        (TopCat.Hom.cechComplexPullback f U (f.locallyConstantAddCommGrpComap R) ≫
          cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ) n ≫
        (cechHomologyLocallyConstantIsoSingularCohomology R hX hW n).hom =
      (cechHomologyLocallyConstantIsoSingularCohomology R hY hU n).hom ≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ R) f n) :=
  homologyMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom R f φ.f
    (fun k _ hx ↦ leOfHom (φ.φ k) hx) hY hU hX hW _
    ((Category.assoc _ _ _).trans
      (cechComplexPullback_comp_cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom
        R f φ _ _)) n

end TauCeti.TopCat
