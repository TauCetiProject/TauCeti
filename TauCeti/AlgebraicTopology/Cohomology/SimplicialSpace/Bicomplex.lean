/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.ColumnSubmoduleFiltration
public import TauCeti.Algebra.Homology.TotalComplex.Product
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.AlgebraicTopology.Cohomology.Opposite
public import TauCeti.AlgebraicTopology.Cohomology.SimplicialSpace.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialObject.TotalComplex

/-!
# The bicomplex of singular cochains of a simplicial space

Let `X` be a simplicial space. The singular cochain complexes `C^•(X_s; M)` form a cosimplicial
cochain complex (`CategoryTheory.SimplicialObject.singularCochains`), whose alternating coface map
complex is a bicomplex of modules with the terms `Cᵗ(X_s; M)`
(`CategoryTheory.SimplicialObject.singularCochainBicomplex`). The horizontal differential is the
alternating sum of the maps induced by the faces of `X`, and the vertical one is the singular
coboundary. The second page of the filtration of its total complex by the simplicial degree is the
cohomology of the cosimplicial module of cohomology,

`E₂^{s,s+t} ≅ Hˢ(s ↦ Hᵗ(X_s; M))`   (`CategoryTheory.SimplicialObject.cohomologyEquivPageTwo`).

The total complexes of first-quadrant bicomplexes and their spectral sequences are also developed
for homological differentials, and for these the same terms are arranged as the alternating face map
complex of the simplicial chain complex `s ↦ C^•(X_s; M)` in the opposite of the category of
modules, given by `TauCeti.singularCochainComplexOpFunctor`. The two forms are compared by
`CategoryTheory.SimplicialObject.alternatingFaceMapComplexSingularCochainsIsoOp`.

## Main definitions and results

* `CategoryTheory.SimplicialObject.singularCochains`: the cosimplicial cochain complex.
* `CategoryTheory.SimplicialObject.singularCochainBicomplex`: the bicomplex of modules, with
  `CategoryTheory.SimplicialObject.singularCochainBicomplex_d_f` its horizontal differential.
* `CategoryTheory.SimplicialObject.alternatingFaceMapComplexSingularCochainsIsoOp`: the comparison
  with the bicomplex in the opposite category.
* `CategoryTheory.SimplicialObject.cohomologyEquivPageTwo`: the second page of the filtration by the
  simplicial degree.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti HomologicalComplex₂ ComplexShape

open scoped Simplicial

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (X : SimplicialObject TopCat.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The cosimplicial cochain complex `s ↦ C^•(X_s; M)` of singular cochains of a simplicial
space `X`. -/
@[expose, simps]
def singularCochains : CosimplicialObject (CochainComplex (ModuleCat.{v} k) ℕ) where
  obj n := (X.obj (op n)).singularCochainComplex R k M
  map α := TopCat.singularCochainComplexMap (X.map α.op)
  map_id n := (congrArg TopCat.singularCochainComplexMap (X.map_id (op n))).trans
    (TopCat.singularCochainComplexMap_id _)
  map_comp α β := (congrArg TopCat.singularCochainComplexMap
    (X.map_comp β.op α.op)).trans (TopCat.singularCochainComplexMap_comp _ _)

/-- **The bicomplex of singular cochains of a simplicial space** `X`, with the terms `Cᵗ(X_s; M)`.
The horizontal differential is the alternating sum of the maps induced by the faces
(`CategoryTheory.SimplicialObject.singularCochainBicomplex_d_f`), and the vertical one is the
singular coboundary. -/
abbrev singularCochainBicomplex : HomologicalComplex₂ (ModuleCat.{v} k) (up ℕ) (up ℕ) :=
  (alternatingCofaceMapComplex _).obj (X.singularCochains R k M)

/-- The horizontal differential of the bicomplex of singular cochains of a simplicial space is the
alternating sum of the maps of cochains induced by the faces. -/
lemma singularCochainBicomplex_d_f (s t : ℕ) :
    ((X.singularCochainBicomplex R k M).d s (s + 1)).f t =
      ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
        (TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (X.δ i)).f t :=
  (congrArg (fun f ↦ HomologicalComplex.Hom.f f t)
    (AlternatingCofaceMapComplex.obj_d_eq (X.singularCochains R k M) s)).trans
    (HomologicalComplex.sum_f _ _ _)

/-- The horizontal differentials of the two forms of the bicomplex agree: both are the alternating
sum of the maps of cochains induced by the faces. -/
private lemma op_singularCochainBicomplex_d_f (s t : ℕ) :
    (((X.singularCochainBicomplex R k M).d s (s + 1)).f t).op =
      (((alternatingFaceMapComplex _).obj (X ⋙ singularCochainComplexOpFunctor R k M)).d
        (s + 1) s).f t := by
  -- The terms of the two bicomplexes agree only after unfolding `singularCochainComplexOpFunctor`
  -- and `HomologicalComplex.op`, so the two alternating sums are inserted as terms, not by `rw`.
  refine Eq.trans ?_ (alternatingFaceMapComplex_obj_d_f
    (X ⋙ singularCochainComplexOpFunctor R k M) s t).symm
  apply Quiver.Hom.unop_inj
  refine (X.singularCochainBicomplex_d_f R k M s t).trans (Eq.trans ?_ (unop_sum _ _ _ _).symm)
  exact Finset.sum_congr rfl fun i _ ↦ (unop_zsmul _ _ _).symm

/-- The alternating face map complex of the simplicial object of opposite singular cochain complexes
of a simplicial space is the bicomplex of singular cochains, with the opposite differentials. -/
def alternatingFaceMapComplexSingularCochainsIsoOp :
    (alternatingFaceMapComplex _).obj (X ⋙ singularCochainComplexOpFunctor R k M) ≅
      (opFunctor _ _ _).obj (op (X.singularCochainBicomplex R k M)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun s ↦ Iso.refl (((X.singularCochainBicomplex R k M).X s).op)) (by
    rintro _ s rfl
    ext t : 1
    -- the components of the isomorphism are identities by definition
    exact ((Category.id_comp _).trans (X.op_singularCochainBicomplex_d_f R k M s t)).trans
      (Category.comp_id _).symm)

/-- The comparison of the two forms of the bicomplex is the identity in every bidegree. -/
@[simp]
lemma alternatingFaceMapComplexSingularCochainsIsoOp_hom_f_f (s t : ℕ) :
    ((X.alternatingFaceMapComplexSingularCochainsIsoOp R k M).hom.f s).f t =
      𝟙 (op (((X.singularCochainBicomplex R k M).X s).X t)) :=
  (rfl)

/-- The inverse of the comparison of the two forms of the bicomplex is the identity in every
bidegree. -/
@[simp]
lemma alternatingFaceMapComplexSingularCochainsIsoOp_inv_f_f (s t : ℕ) :
    ((X.alternatingFaceMapComplexSingularCochainsIsoOp R k M).inv.f s).f t =
      𝟙 (op (((X.singularCochainBicomplex R k M).X s).X t)) :=
  (rfl)

/-! ### The second page -/

section SecondPage

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (X : SimplicialObject TopCat.{w}) (R : C) (k : Type*) [CommRing k] [Linear k C] (M : C)

/-- The complex of the vertical cohomology modules of the bicomplex of singular cochains is the
alternating coface map complex of the cosimplicial module `s ↦ Hᵗ(X_s; M)`. -/
def columnHomologyComplexSingularCochainBicomplexIso (t : ℕ) :
    (X.singularCochainBicomplex R k M).columnHomologyComplex t ≅
      (alternatingCofaceMapComplex _).obj (X.singularCohomologyModule R k M t) :=
  (alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} k) (up ℕ) t)).app (X.singularCochains R k M)

/-- The comparison of the complex of vertical cohomology modules with the alternating coface map
complex of the cosimplicial module of cohomology is the identity in every degree. -/
@[simp]
lemma columnHomologyComplexSingularCochainBicomplexIso_hom_f (t s : ℕ) :
    (X.columnHomologyComplexSingularCochainBicomplexIso R k M t).hom.f s =
      𝟙 ((X.obj (op ⦋s⦌)).singularCohomology R k M t) :=
  alternatingCofaceMapComplexCompMapHomologicalComplexIso_hom_app_f _ _ s

/-- The inverse of the comparison of the complex of vertical cohomology modules with the
alternating coface map complex of the cosimplicial module of cohomology is the identity in every
degree. -/
@[simp]
lemma columnHomologyComplexSingularCochainBicomplexIso_inv_f (t s : ℕ) :
    (X.columnHomologyComplexSingularCochainBicomplexIso R k M t).inv.f s =
      𝟙 ((X.obj (op ⦋s⦌)).singularCohomology R k M t) :=
  alternatingCofaceMapComplexCompMapHomologicalComplexIso_inv_app_f _ _ s

/-- **The second page** of the filtration of the bicomplex of singular cochains by the simplicial
degree is the cohomology of the cosimplicial module of cohomology:
`E₂^{s,s+t} ≅ Hˢ(s ↦ Hᵗ(X_s; M))`. -/
def cohomologyEquivPageTwo (s t n : ℕ) (h : s + t = n) :
    ((alternatingCofaceMapComplex _).obj (X.singularCohomologyModule R k M t)).homology s ≃ₗ[k]
      (X.singularCochainBicomplex R k M).totalColumnFiltration.page 2 s n :=
  (HomologicalComplex.homologyMapIso
      (X.columnHomologyComplexSingularCochainBicomplexIso R k M t) s).symm.toLinearEquiv ≪≫ₗ
    (X.singularCochainBicomplex R k M).columnHomologyEquivPageTwo s t n h

/-- The identification of the second page is that of the column filtration, after the comparison of
the complex of vertical cohomology modules with the cosimplicial module of cohomology. -/
lemma cohomologyEquivPageTwo_homologyMap (s t n : ℕ) (h : s + t = n)
    (x : ((X.singularCochainBicomplex R k M).columnHomologyComplex t).homology s) :
    X.cohomologyEquivPageTwo R k M s t n h
        ((HomologicalComplex.homologyMap
          (X.columnHomologyComplexSingularCochainBicomplexIso R k M t).hom s).hom x) =
      (X.singularCochainBicomplex R k M).columnHomologyEquivPageTwo s t n h x :=
  congrArg ((X.singularCochainBicomplex R k M).columnHomologyEquivPageTwo s t n h)
    ((HomologicalComplex.homologyMapIso
      (X.columnHomologyComplexSingularCochainBicomplexIso R k M t) s).hom_inv_id_apply x)

end SecondPage

end CategoryTheory.SimplicialObject
