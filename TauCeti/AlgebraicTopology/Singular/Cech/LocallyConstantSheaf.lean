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

The comparison is natural. Along a refinement `φ` of `U` by a cover `V` with the same property,
the refinement map of Čech cohomology corresponds to the identity of `Hⁿ(X; R)`
(`homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`),
so a class compared through `U` and through a common refinement gives the same singular class.
For a continuous `f : X ⟶ Y`, a cover `U` of `Y` and a refinement of `f⁻¹(U)` by a cover of `X`,
pulling back and refining corresponds to the pullback `f^*` of singular cohomology
(`homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`).

## Main definitions and results

* `TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`: for an open cover with
  contractible nonempty finite intersections, the Čech cohomology with coefficients in `R_X` is the
  singular cohomology with coefficients in `R`.
* `homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`,
  `homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`:
  naturality under refinement and pullback.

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

section Naturality

variable {κ : Type}

/-- A map of Čech complexes of the locally constant sheaves that corresponds, under
`TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`, to the map of nerve cochains induced
by the map of nerves along `f : X ⟶ Y` and `r`, induces on cohomology the pullback `f^*` of
singular cohomology. -/
private theorem homologyMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom_of_comp
    {Y : _root_.TopCat.{0}} {U : ι → Opens Y} {W : κ → Opens X} (f : X ⟶ Y) (r : κ → ι)
    (hf : ∀ k, Set.MapsTo f (W k) (U (r k)))
    (g : (cechComplexFunctor U).obj (Y.locallyConstantAddCommGrpSheaf R).obj ⟶
      (cechComplexFunctor W).obj (X.locallyConstantAddCommGrpSheaf R).obj)
    (hY : ⋃ i, (U i : Set Y) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hX : ⋃ k, (W k : Set X) = Set.univ)
    (hW : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection W a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection W a))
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
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  -- The comparison is the composite of three isomorphisms: the cohomology of the comparison of
  -- complexes `hg`, the comparison with `forget₂`, and the inverse of the nerve theorem. Each of
  -- them is natural: by `hg`, by `ShortComplex.mapHomologyIso_hom_naturality`, and by the
  -- naturality of the nerve theorem, which is `hN` read for the inverses.
  have hN := singularCohomologyIsoOpenCoverNerveCohomology_hom_naturality W
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) U f r hf hX hW hY hU n
  have hN' := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hN).trans (Iso.inv_hom_id_assoc _ _)))
  rw [cechHomologyLocallyConstantIsoSingularCohomology_def,
    cechHomologyLocallyConstantIsoSingularCohomology_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom, ← HomologicalComplex.homologyMap_comp_assoc, hg]
  -- The middle object is the image of the nerve cochains under `forget₂` only up to unfolding.
  erw [HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have hM := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
        (SSet.chainComplexMap (openCoverNerveMap W U f r hf) (ModuleCat.of ℤ ℤ)).op))
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hM)).trans ?_
  -- `ShortComplex.homologyMap` of the induced map of short complexes is the homology map of the
  -- cochain map in degree `n` by definition.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map_comp _ _).symm.trans
      ((congrArg (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map hN'.symm).trans
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map_comp _ _))))

/-- **The comparison with singular cohomology is independent of the cover.** Let `φ` refine an
open cover `U` of `X` by an open cover `V`, both with contractible nonempty finite intersections.
Then the comparison through `V` of the refined Čech class is the comparison through `U` of the
original class: the refinement map `Hⁿ(U; R_X) ⟶ Hⁿ(V; R_X)` corresponds to the identity of
`Hⁿ(X; R)`. -/
@[reassoc]
theorem homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    {V : κ → Opens X} (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
    (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hXV : ⋃ k, (V k : Set X) = Set.univ)
    (hV : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection V a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection V a)) (n : ℕ) :
    HomologicalComplex.homologyMap (cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ) n ≫
        (cechHomologyLocallyConstantIsoSingularCohomology R hXV hV n).hom =
      (cechHomologyLocallyConstantIsoSingularCohomology R hX hU n).hom := by
  refine (homologyMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom_of_comp R (𝟙 X)
    φ.f (fun k _ hx ↦ leOfHom (φ.φ k) hx) _ hX hU hXV hV
    (cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom R φ _ _) n).trans ?_
  rw [_root_.TopCat.singularCohomologyMap_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The comparison with singular cohomology is natural under pullback.** Let `f : X ⟶ Y` be
continuous, `U` an open cover of `Y` and `φ` a refinement of the inverse-image cover `f⁻¹(U)` by an
open cover `W` of `X`, with `U` and `W` having contractible nonempty finite intersections. Then
pulling Čech classes back along `f` and refining along `φ` corresponds to the pullback
`f^* : Hⁿ(Y; R) ⟶ Hⁿ(X; R)` of singular cohomology. -/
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
  homologyMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom_of_comp R f φ.f
    (fun k _ hx ↦ leOfHom (φ.φ k) hx) _ hY hU hX hW
    ((Category.assoc _ _ _).trans
      (cechComplexPullback_comp_cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom
        R f φ _ _)) n

end Naturality

end TauCeti.TopCat
