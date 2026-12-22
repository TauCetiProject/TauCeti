/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AlternatingConst
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Coproducts
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.AlgebraicTopology.Singular.Cech.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Cech.UnorderedColumns
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Topology.Category.TopCat.Cech.OpenCoverNerve

/-!
# The nerve theorem in singular homology and cohomology

Let `U : ι → Opens X` be a family of open subsets of a topological space `X`. Its nerve
`TauCeti.TopCat.openCoverNerve U` is the simplicial set whose `p`-simplices are the tuples
`a : Fin (p + 1) → ι` of indices, repetitions allowed, whose members `U (a 0), …, U (a p)` have a
common point; faces and degeneracies forget and repeat indices (see
`TauCeti.Topology.Category.TopCat.Cech.OpenCoverNerve`). Its simplicial chains with
coefficients in `R` are, in degree `p`, a coproduct of copies of `R`, one for each such tuple, and
its cochains `Hom(C(N; R), M)` are, in degree `p`, a product of copies of `Hom(R, M)`: the Čech
cochains of `U` with values in `Hom(R, M)`, which is `M` itself when, for instance, `R` is a
commutative ring `k` in the category of `k`-modules. When the nonempty finite intersections of
members of `U` are connected, these are the Čech chains and cochains of `U` with constant
coefficients.

**The nerve theorem.** If `U` covers `X` and every nonempty intersection of finitely many members
of `U` is contractible, then the singular homology of `X` is the simplicial homology of the nerve
(`TauCeti.TopCat.singularHomologyIsoOpenCoverNerveHomology`), and for projective coefficients `R`,
such as `ℤ`, the singular cohomology `Hⁿ(X; R, M)` is the cohomology of the cochains of the nerve
(`TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`). A good cover of a manifold is
such a cover; its nonempty finite intersections are connected, so the cohomology of its nerve is
its Čech cohomology with constant coefficients.

The comparison goes through the total complex `TauCeti.TopCat.openCoverSingularTotal U R` of the
Čech--singular bicomplex, whose column `p` is the singular chains of the `p`-th term of the Čech
nerve of `U`, the disjoint union of the intersections `U (a 0) ∩ ⋯ ∩ U (a p)`. It has two
augmentations:

* onto the singular chains of `X` (`TauCeti.TopCat.openCoverSingularTotalAugmentation`), along the
  rows, a quasi-isomorphism whenever `U` covers `X`
  (`TauCeti.TopCat.quasiIso_openCoverSingularTotalAugmentation`);
* onto the chains of the nerve (`TauCeti.TopCat.openCoverNerveTotalAugmentation`), along the
  columns, sending a singular vertex of the `p`-th term of the Čech nerve to the nerve simplex of
  its tuple (`TauCeti.TopCat.openCoverNerveTuple`). Each column is the coproduct of the singular
  chains of the tuple intersections, so when the nonempty ones are contractible it resolves the
  `p`-chains of the nerve (`TauCeti.TopCat.quasiIso_openCoverNerveAugmentationX`), and the
  augmentation is a quasi-isomorphism
  (`TauCeti.TopCat.quasiIso_openCoverNerveTotalAugmentation`).

**Naturality.** Let `f : X ⟶ Y` carry each member `U i` into the member `V (r i)` of a family
`V` of open subsets of `Y`. It induces a map of total Čech--singular complexes
(`TauCeti.TopCat.openCoverSingularTotalMap`) and a map of nerves, `a ↦ r ∘ a` on tuples
(`TauCeti.TopCat.openCoverNerveMap`), and both augmentations are natural for these maps
(`TauCeti.TopCat.openCoverSingularTotalMap_comp_openCoverNerveTotalAugmentation`). So the nerve
theorem isomorphisms carry the map of singular homology induced by `f` to the map of nerve homology
(`TauCeti.TopCat.singularHomologyIsoOpenCoverNerveHomology_hom_naturality`), and the pullback on
singular cohomology to the map of nerve cohomology
(`TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology_hom_naturality`). For a refinement
of open covers of one space, `f` is the identity. In homology the comparison through the coarser
cover is then the comparison through the finer one followed by the refinement map of nerves; in
cohomology the comparison through the finer cover is the comparison through the coarser one
followed by the refinement map. So classes defined on the nerves of good covers through these
isomorphisms are compatible with refinement maps of nerves.

This needs coproducts indexed by `ι` to be exact in the coefficient category, as for modules over a
ring. With projective coefficients all three complexes consist of projective objects, so both
quasi-isomorphisms are chain homotopy equivalences and `Hom(-, M)` carries them to
quasi-isomorphisms of cochain complexes.

## Main definitions and results

* `TauCeti.TopCat.openCoverNerveTotalAugmentation`: the augmentation of the total
  Čech--singular complex onto the chains of the nerve.
* `TauCeti.TopCat.quasiIso_openCoverNerveTotalAugmentation`: it is a quasi-isomorphism when the
  nonempty finite intersections are contractible.
* `TauCeti.TopCat.singularHomologyIsoOpenCoverNerveHomology`,
  `TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`: the nerve theorem in singular
  homology and, for projective coefficients, in singular cohomology.
* `TauCeti.TopCat.singularHomologyIsoOpenCoverNerveHomology_hom_naturality`,
  `TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology_hom_naturality`: its naturality in
  maps of covered spaces, refinements of covers included.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.G, Corollary 4G.3,
  for the nerve theorem.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §15, for the Čech--singular double complex of a good cover.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial

universe v u

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

section Augmentation

variable {C : Type v} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- The augmentation of the row `0` of the Čech--singular bicomplex onto the chains of the nerve,
in Čech degree `p`: a singular vertex of the `p`-th term of the Čech nerve goes to the nerve simplex
of its tuple. -/
def openCoverNerveAugmentationX (p : ℕ) :
    ((TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p⦌)).chainComplex R).X 0 ⟶
      ((openCoverNerve U).chainComplex R).X p :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj _).isColimitChainComplexXCofan R 0)
    fun σ ↦ (openCoverNerve U).ιChainComplex (openCoverNerveTuple U (TopCat.toSSetObj₀Equiv σ))

/-- On the summand of a singular vertex, the augmentation of the row `0` is the inclusion of the
summand of the nerve simplex of its tuple. -/
@[reassoc]
theorem ιChainComplex_openCoverNerveAugmentationX (p : ℕ)
    (σ : (TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p⦌)) _⦋0⦌) :
    (TopCat.toSSet.obj _).ιChainComplex σ ≫ openCoverNerveAugmentationX U R p =
      (openCoverNerve U).ιChainComplex (openCoverNerveTuple U (TopCat.toSSetObj₀Equiv σ)) :=
  Cofan.IsColimit.fac _ _ σ

/-- The augmentation of the row `0` of the Čech--singular bicomplex onto the chains of the nerve:
a singular vertex of a term of the Čech nerve goes to the nerve simplex of its tuple. It is a chain
map for the Čech differential, since taking tuples commutes with the face maps. -/
def openCoverNerveAugmentation :
    (openCoverSingularBicomplex U R).flip.X 0 ⟶ (openCoverNerve U).chainComplex R where
  f := openCoverNerveAugmentationX U R
  comm' := by
    rintro _ p rfl
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p + 1⦌))
    intro σ
    -- The terms of the row are the singular chains of the terms of the Čech nerve, and its
    -- differential is the alternating sum of the face maps, only up to unfolding
    -- `singularChainComplexFunctor`. Rewriting the face maps with
    -- `TauCeti.singularChainComplexFunctor_obj_map` leaves the sum in the hom type between the
    -- terms of the bicomplex, which `rw` then rejects as ill-typed, so `change` restates the goal
    -- with the objects as well as the maps in simplicial form.
    rw [HomologicalComplex₂.flip_X_d, openCoverSingularBicomplex_d]
    change (TopCat.toSSet.obj _).ιChainComplex σ ≫ openCoverNerveAugmentationX U R (p + 1) ≫
        ((openCoverNerve U).chainComplex R).d (p + 1) p =
      (TopCat.toSSet.obj _).ιChainComplex σ ≫ (∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
        SSet.chainComplexMap (TopCat.toSSet.map ((openCoverArrow U).cechNerve.δ j)) R).f 0 ≫
          openCoverNerveAugmentationX U R p
    rw [ιChainComplex_openCoverNerveAugmentationX_assoc, SSet.ιChainComplex_d,
      HomologicalComplex.sum_f, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HomologicalComplex.zsmul_f_apply, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      SSet.ι_chainComplexMap_f_assoc, ιChainComplex_openCoverNerveAugmentationX,
      TopCat.toSSetObj₀Equiv_toSSet_map_app]
    exact congrArg _ (congrArg _ (openCoverNerveTuple_map U _ _).symm)

/-- The augmentation of the row `0` is the augmentation in each Čech degree. -/
@[simp]
theorem openCoverNerveAugmentation_f (p : ℕ) :
    (openCoverNerveAugmentation U R).f p = openCoverNerveAugmentationX U R p :=
  (rfl)

/-- The augmentation of the row `0` vanishes on singular boundaries: the two vertices of a
singular `1`-simplex of a term of the Čech nerve have the same tuple, since a simplex is
connected. -/
theorem chainComplex_d_comp_openCoverNerveAugmentationX (p : ℕ) :
    ((TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p⦌)).chainComplex R).d 1 0 ≫
      openCoverNerveAugmentationX U R p = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have h := openCoverNerveTuple_apply_eq U (TopCat.toSSetObjEquiv _ _ σ)
    (Convexity.StdSimplex.single 1) (Convexity.StdSimplex.single 0)
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Fin.sum_univ_two, comp_zero]
  simp only [Preadditive.zsmul_comp, ιChainComplex_openCoverNerveAugmentationX]
  rw [toSSetObj₀Equiv_δ_zero, toSSetObj₀Equiv_δ_one, h]
  simp

/-- The augmentation of the row `0` vanishes on the image of the vertical differential. -/
theorem openCoverSingularBicomplex_flip_d_comp_openCoverNerveAugmentation :
    (openCoverSingularBicomplex U R).flip.d 1 0 ≫ openCoverNerveAugmentation U R = 0 := by
  ext p : 1
  exact chainComplex_d_comp_openCoverNerveAugmentationX U R p

/-- **Naturality of the augmentation of the row `0`.** For a map `f` carrying each member `U i`
into `V (r i)`, the singular chains of the map of Čech nerves, followed by the augmentation for
`V`, are the augmentation for `U` followed by the chains of the induced map of nerves: both send a
singular vertex with tuple `a` to the nerve simplex `r ∘ a`. -/
@[reassoc]
theorem openCoverSingularBicomplexMap_f_f_zero_comp_openCoverNerveAugmentationX
    {Y : TopCat.{u}} {κ : Type u} (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) (p : ℕ) :
    ((openCoverSingularBicomplexMap U R V f r hf).f p).f 0 ≫ openCoverNerveAugmentationX V R p =
      openCoverNerveAugmentationX U R p ≫
        (SSet.chainComplexMap (openCoverNerveMap U V f r hf) R).f p := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p⦌))
  intro σ
  -- The bicomplex map is the singular chain map of the map of Čech nerves, but its source and
  -- target are the terms of the bicomplex, which are the singular chains of the terms of the Čech
  -- nerves only up to unfolding, so the summand formulas are chained by `Eq.trans`.
  refine (congrArg (_ ≫ · ≫ _) (openCoverSingularBicomplexMap_f U R V f r hf p 0)).trans ?_
  refine (SSet.ι_chainComplexMap_f_assoc _ _ (TopCat.toSSet.map
    ((Arrow.mapCechNerve (openCoverArrowMap U V f r hf)).app _)) R σ _).trans ?_
  refine (ιChainComplex_openCoverNerveAugmentationX V R p _).trans ?_
  refine Eq.trans ?_ (ιChainComplex_openCoverNerveAugmentationX_assoc U R p σ _).symm
  refine Eq.trans ?_ (SSet.ι_chainComplexMap_f _ _ (openCoverNerveMap U V f r hf) R _).symm
  rw [TopCat.toSSetObj₀Equiv_toSSet_map_app, openCoverNerveTuple_mapCechNerve_app]

end Augmentation

section Column

/-- The point space of a tuple: a point when the tuple intersection is nonempty, and empty
otherwise. -/
private abbrev tuplePoint {p : ℕ} (a : Fin (p + 1) → ι) : TopCat.{u} :=
  TopCat.of {_x : PUnit.{u + 1} // (openCoverTupleIntersection U a).Nonempty}

/-- The map from a tuple intersection to its point space. -/
private def toTuplePoint {p : ℕ} (a : Fin (p + 1) → ι) :
    TopCat.of (openCoverTupleIntersection U a) ⟶ tuplePoint U a :=
  TopCat.ofHom ⟨fun y ↦ ⟨PUnit.unit, y.val, y.property⟩,
    continuous_const.subtype_mk fun y ↦ ⟨y.val, y.property⟩⟩

/-- The points of the point spaces of the tuples are the simplices of the nerve. -/
private def tuplePointEquiv (p : ℕ) :
    (Σ a : Fin (p + 1) → ι, tuplePoint U a) ≃ (openCoverNerve U) _⦋p⦌ where
  toFun t := ⟨t.1, t.2.property⟩
  invFun s := ⟨s.val, PUnit.unit, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The discrete space of the nonempty tuples of length `p + 1`, as the disjoint union of the
point spaces of all tuples. -/
private abbrev tuplePoints (p : ℕ) : TopCat.{u} :=
  TopCat.of (Σ a : Fin (p + 1) → ι, tuplePoint U a)

variable {C : Type v} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- The map from the Čech column `p` to the singular chains of the discrete space of nonempty
tuples, induced on the summand of each tuple intersection by the map to its point space. -/
private def columnToTuplePoints (p : ℕ) :
    (openCoverSingularBicomplex U R).X p ⟶ ((singularChainComplexFunctor C).obj R).obj
      (tuplePoints U p) :=
  Cofan.IsColimit.desc (isColimitOpenCoverSingularColumnCofan U R p) fun a ↦
    ((singularChainComplexFunctor C).obj R).map (toTuplePoint U a) ≫
      ((singularChainComplexFunctor C).obj R).map (TopCat.sigmaι _ a)

private lemma map_comp_columnToTuplePoints {p : ℕ} (a : Fin (p + 1) → ι) :
    ((singularChainComplexFunctor C).obj R).map (openCoverCechTupleInclusion U a) ≫
        columnToTuplePoints U R p =
      ((singularChainComplexFunctor C).obj R).map (toTuplePoint U a) ≫
        ((singularChainComplexFunctor C).obj R).map (TopCat.sigmaι _ a) :=
  Cofan.IsColimit.fac (isColimitOpenCoverSingularColumnCofan U R p) _ a

variable [HasZeroObject C]

/-- The singular chains of the discrete space of nonempty tuples contract onto the chains of the
nerve, placed in degree `0`. -/
private def tuplePointsContraction (p : ℕ) :
    ((singularChainComplexFunctor C).obj R).obj (tuplePoints U p) ⟶
      (ChainComplex.single₀ C).obj (((openCoverNerve U).chainComplex R).X p) :=
  (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace C R (tuplePoints U p)).hom ≫
    (ChainComplex.alternatingConstHomotopyEquiv _).hom ≫
      (ChainComplex.single₀ C).map (Sigma.reindex (tuplePointEquiv U p) fun _ ↦ R).hom

/-- The augmentation of a Čech column factors through the singular chains of the discrete space of
nonempty tuples. -/
private lemma toSingle₀Equiv_symm_openCoverNerveAugmentationX (p : ℕ) :
    (ChainComplex.toSingle₀Equiv _ _).symm
        ⟨openCoverNerveAugmentationX U R p,
          chainComplex_d_comp_openCoverNerveAugmentationX U R p⟩ =
      columnToTuplePoints U R p ≫ tuplePointsContraction U R p := by
  let F := (singularChainComplexFunctor C).obj R
  apply HomologicalComplex.to_single_hom_ext
  rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero, HomologicalComplex.comp_f]
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p⦌))
  intro σ
  obtain ⟨⟨a, τ⟩, rfl⟩ := (toSSet_openCoverTupleInclusion_bijective U (op ⦋0⦌)).2 σ
  -- The singular chains `F.obj Y` and the column of the bicomplex are
  -- `(toSSet.obj Y).chainComplex R` only after unfolding `singularChainComplexFunctor`.
  -- `TauCeti.singularChainComplexFunctor_obj_map` rewrites the maps `F.map f` but not the
  -- objects through which the composites pass, so `rw` and `simp` reject the summand formulas
  -- such as `SSet.ι_chainComplexMap_f_assoc` as ill-typed; the steps are chained by `Eq.trans`,
  -- with each lemma instantiated at the objects of the goal.
  have hσ : openCoverNerveTuple U (TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.map (openCoverCechTupleInclusion U a)).app (op ⦋0⦌) τ)) =
      tuplePointEquiv U p ⟨a, toTuplePoint U a (TopCat.toSSetObj₀Equiv τ)⟩ :=
    openCoverNerveTuple_openCoverCechTupleInclusion U a _
  let φ := columnToTuplePoints U R p
  let ψ := tuplePointsContraction U R p
  refine (ιChainComplex_openCoverNerveAugmentationX U R p _).trans ?_
  refine Eq.trans ?_ (SSet.ι_chainComplexMap_f_assoc _ _
    (TopCat.toSSet.map (openCoverCechTupleInclusion U a)) R τ (φ.f 0 ≫ ψ.f 0))
  refine Eq.trans ?_ (congrArg ((TopCat.toSSet.obj _).ιChainComplex τ ≫ ·)
    (Category.assoc ((F.map (openCoverCechTupleInclusion U a)).f 0) (φ.f 0) (ψ.f 0)))
  refine Eq.trans ?_ (congrArg (fun f ↦ (TopCat.toSSet.obj _).ιChainComplex τ ≫ f.f 0 ≫ ψ.f 0)
    (map_comp_columnToTuplePoints U R a)).symm
  refine Eq.trans ?_ (congrArg ((TopCat.toSSet.obj _).ιChainComplex τ ≫ ·)
    (Category.assoc ((F.map (toTuplePoint U a)).f 0)
      ((F.map (TopCat.sigmaι (tuplePoint U) a)).f 0) (ψ.f 0))).symm
  refine Eq.trans ?_ (SSet.ι_chainComplexMap_f_assoc _ _
    (TopCat.toSSet.map (toTuplePoint U a)) R τ _).symm
  refine Eq.trans ?_ (SSet.ι_chainComplexMap_f_assoc _ _
    (TopCat.toSSet.map (TopCat.sigmaι (tuplePoint U) a)) R _ _).symm
  simp only [ψ, tuplePointsContraction, HomologicalComplex.comp_f]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) <|
    ιChainComplex_singularChainComplexFunctorIsoOfTotallyDisconnectedSpace_hom_f_zero
      R (tuplePoints U p) _).symm
  rw [ChainComplex.alternatingConstHomotopyEquiv_hom_f_zero, ChainComplex.single₀_map_f_zero,
    ChainComplex.single₀ObjXSelf, Iso.refl_inv]
  exact (congrArg _ hσ).trans ((Sigma.ι_reindex_hom _ _ _).symm.trans
    (congrArg (_ ≫ ·) (Category.id_comp _).symm))

end Column

section ColumnAbelian

variable {C : Type v} [Category C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- A contractible tuple intersection has the singular chains of its point space. -/
private lemma quasiIso_toTuplePoint {p : ℕ} (a : Fin (p + 1) → ι)
    (hU : (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) :
    QuasiIso (((singularChainComplexFunctor C).obj R).map (toTuplePoint U a)) := by
  by_cases h : (openCoverTupleIntersection U a).Nonempty
  · have := hU h
    have : Nonempty (tuplePoint U a) := ⟨⟨PUnit.unit, h⟩⟩
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_singularHomologyFunctor_map_of_contractibleSpace R (toTuplePoint U a) n
  · -- Both spaces are empty, so the map is a homeomorphism.
    have : IsIso (toTuplePoint U a) :=
      ⟨TopCat.ofHom ⟨fun z ↦ absurd z.property h, continuous_of_discreteTopology⟩,
        TopCat.hom_ext (ContinuousMap.ext fun y ↦ absurd ⟨y.val, y.property⟩ h),
        TopCat.hom_ext (ContinuousMap.ext fun z ↦ absurd z.property h)⟩
    infer_instance

/-- **The Čech columns resolve the chains of the nerve.** If every nonempty intersection of
`p + 1` members of the family is contractible, then the augmentation of the singular chains of the
`p`-th term of the Čech nerve onto the `p`-chains of the nerve is a quasi-isomorphism: the term is
the disjoint union of the tuple intersections, and each nonempty one has the homology of a
point. -/
theorem quasiIso_openCoverNerveAugmentationX (p : ℕ)
    [HasExactColimitsOfShape (Discrete (Fin (p + 1) → ι)) C]
    (hU : ∀ a : Fin (p + 1) → ι, (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) :
    QuasiIso ((ChainComplex.toSingle₀Equiv _ _).symm
      ⟨openCoverNerveAugmentationX U R p,
        chainComplex_d_comp_openCoverNerveAugmentationX U R p⟩) := by
  let F := (singularChainComplexFunctor C).obj R
  let α : Discrete.functor (fun a : Fin (p + 1) → ι ↦
        F.obj (TopCat.of (openCoverTupleIntersection U a))) ⟶
      Discrete.functor fun a ↦ F.obj (tuplePoint U a) :=
    Discrete.natTrans fun a ↦ F.map (toTuplePoint U a.as)
  have (a : Discrete (Fin (p + 1) → ι)) : QuasiIso (α.app a) :=
    quasiIso_toTuplePoint U R a.as (hU a.as)
  -- The column is the coproduct of the chains of the tuple intersections.
  have h₁ : QuasiIso (columnToTuplePoints U R p) := TauCeti.quasiIso_of_isColimit
    (isColimitOpenCoverSingularColumnCofan U R p)
    (isColimitCofanSingularChainComplex (fun a : Fin (p + 1) → ι ↦ tuplePoint U a) C R) α _
    fun a ↦ map_comp_columnToTuplePoints U R a.as
  have : QuasiIso (ChainComplex.alternatingConstHomotopyEquiv
      (∐ fun _ : tuplePoints U p ↦ R)).hom :=
    HomotopyEquiv.quasiIso_hom _
  have h₂ : QuasiIso (tuplePointsContraction U R p) := by
    rw [tuplePointsContraction]
    infer_instance
  rw [toSingle₀Equiv_symm_openCoverNerveAugmentationX]
  exact quasiIso_comp (hφ := h₁) (hφ' := h₂) _ _

end ColumnAbelian


section Total

variable {C : Type v} [Category C] [Preadditive C] [HasCoproducts.{u} C] [HasCoproducts.{0} C]
  (R : C)

/-- The augmentation of the total Čech--singular complex of a family of open sets onto the chains
of its nerve. On the summands of singular degree `0` it sends a singular vertex of the `p`-th term
of the Čech nerve to the nerve simplex of its tuple, and it vanishes in positive singular
degree. With `TauCeti.TopCat.openCoverSingularTotalAugmentation` onto the singular chains of the
space it forms the span through which the nerve theorem compares the two. -/
def openCoverNerveTotalAugmentation :
    openCoverSingularTotal U R ⟶ (openCoverNerve U).chainComplex R :=
  ((openCoverSingularBicomplex U R).totalFlipIso (ComplexShape.down ℕ)).inv ≫
    (openCoverSingularBicomplex U R).flip.totalAugmentation (openCoverNerveAugmentation U R)
      (openCoverSingularBicomplex_flip_d_comp_openCoverNerveAugmentation U R)

/-- The augmentation of the total Čech--singular complex onto the chains of the nerve is the
augmentation of the total complex of the flipped bicomplex induced by the row `0`. -/
theorem openCoverNerveTotalAugmentation_def :
    openCoverNerveTotalAugmentation U R =
      ((openCoverSingularBicomplex U R).totalFlipIso (ComplexShape.down ℕ)).inv ≫
        (openCoverSingularBicomplex U R).flip.totalAugmentation (openCoverNerveAugmentation U R)
          (openCoverSingularBicomplex_flip_d_comp_openCoverNerveAugmentation U R) :=
  (rfl)

/-- On the summand of singular degree zero, the augmentation of the total complex onto the chains
of the nerve sends a singular vertex of the `p`-th term of the Čech nerve to the nerve simplex of
its tuple. -/
@[simp, reassoc]
theorem ιTotal_openCoverNerveTotalAugmentation_f_zero (p : ℕ) :
    (openCoverSingularBicomplex U R).ιTotal (ComplexShape.down ℕ) p 0 p (add_zero p) ≫
        (openCoverNerveTotalAugmentation U R).f p =
      openCoverNerveAugmentationX U R p := by
  -- The two total complexes of the flip carry different proofs of `HasTotal`, so the composite
  -- is computed in `h` and not by rewriting the goal.
  have h := HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc _ (ComplexShape.down ℕ) p 0 p
    (add_zero p) (((openCoverSingularBicomplex U R).flip.totalAugmentation
      (openCoverNerveAugmentation U R)
      (openCoverSingularBicomplex_flip_d_comp_openCoverNerveAugmentation U R)).f p)
  rw [ComplexShape.σ_down_ℕ, mul_zero, pow_zero, one_smul] at h
  exact h.trans (HomologicalComplex₂.ιTotal_totalAugmentation_f_zero ..)

/-- The augmentation of the total complex onto the chains of the nerve vanishes on the summands of
positive singular degree. -/
@[simp, reassoc]
theorem ιTotal_openCoverNerveTotalAugmentation_f_succ (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p, q + 1) = n) :
    (openCoverSingularBicomplex U R).ιTotal (ComplexShape.down ℕ) p (q + 1) n h ≫
        (openCoverNerveTotalAugmentation U R).f n = 0 := by
  -- The two total complexes of the flip carry different proofs of `HasTotal`, so the composite
  -- is computed in `h` and not by rewriting the goal.
  have h := HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc _ (ComplexShape.down ℕ) p (q + 1)
    n h (((openCoverSingularBicomplex U R).flip.totalAugmentation
      (openCoverNerveAugmentation U R)
      (openCoverSingularBicomplex_flip_d_comp_openCoverNerveAugmentation U R)).f n)
  rw [Linear.units_smul_comp] at h
  exact h.trans ((congrArg _ (HomologicalComplex₂.ιTotal_totalAugmentation_f_succ ..)).trans
    (smul_zero _))

/-- **Naturality of the augmentation onto the chains of the nerve.** For a map `f` carrying each
member `U i` into `V (r i)`, the induced map of total Čech--singular complexes is compatible,
through the augmentations, with the chain map of the induced map of nerves. -/
@[reassoc (attr := simp)]
theorem openCoverSingularTotalMap_comp_openCoverNerveTotalAugmentation {Y : TopCat.{u}}
    {κ : Type u} (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    openCoverSingularTotalMap U R V f r hf ≫ openCoverNerveTotalAugmentation V R =
      openCoverNerveTotalAugmentation U R ≫
        SSet.chainComplexMap (openCoverNerveMap U V f r hf) R := by
  simp only [openCoverSingularTotalMap_def, openCoverNerveTotalAugmentation_def]
  refine (HomologicalComplex₂.total_map_totalFlipIso_inv_assoc _ _ _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm)
  -- The total complex of the flip appears with the `HasTotal` instance of the flip and with that of
  -- its image under `flipFunctor`, so the naturality of the augmentation is applied by `refine`
  -- and not by rewriting.
  congr 1
  refine (HomologicalComplex₂.total_map_totalAugmentation _ _ _ _).trans
    (Eq.trans ?_ (HomologicalComplex₂.totalAugmentation_comp _ _ _ _).symm)
  congr 1
  ext p : 1
  exact openCoverSingularBicomplexMap_f_f_zero_comp_openCoverNerveAugmentationX U R V f r hf p

end Total

section Abelian

variable {C : Type v} [Category C] [Abelian C] [HasCoproducts.{u} C] [HasCoproducts.{0} C]
  (R : C)

/-- If every nonempty finite intersection of members of the family is contractible and coproducts
indexed by the family are exact, then the augmentation of the total Čech--singular complex onto the
chains of the nerve is a quasi-isomorphism: every Čech column resolves the chains of the nerve. -/
theorem quasiIso_openCoverNerveTotalAugmentation [HasExactColimitsOfShape (Discrete ι) C]
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) :
    QuasiIso (openCoverNerveTotalAugmentation U R) := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : QuasiIso ((openCoverSingularBicomplex U R).flip.totalAugmentation
      (openCoverNerveAugmentation U R)
      (openCoverSingularBicomplex_flip_d_comp_openCoverNerveAugmentation U R)) :=
    HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows _ _ _ fun p ↦ by
      have := hasExactColimitsOfShape_discrete_pi C (ι := ι) (Fin (p + 1))
      exact quasiIso_openCoverNerveAugmentationX U R p (hU p)
  have hinv : QuasiIso ((openCoverSingularBicomplex U R).totalFlipIso (ComplexShape.down ℕ)).inv :=
    inferInstance
  rw [openCoverNerveTotalAugmentation]
  -- The two total complexes of the flip carry different proofs of `HasTotal`.
  exact (quasiIso_iff_comp_left (hφ := hinv) _ _).2 this

variable [HasExactColimitsOfShape (Discrete ι) C]

/-- **The nerve theorem in singular homology.** Let `U` be an open cover of `X` such that every
nonempty intersection of finitely many of its members is contractible. Then the singular homology
of `X` is the simplicial homology of the nerve of `U`, whose `p`-simplices are the tuples of
`p + 1` members with a common point. The isomorphism is read off the span of quasi-isomorphisms
from the total Čech--singular complex of `U` to the singular chains of `X` and to the chains of
the nerve. -/
def singularHomologyIsoOpenCoverNerveHomology (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    ((singularHomologyFunctor.{u} C n).obj R).obj X ≅ (openCoverNerve U).homology R n :=
  have := quasiIso_openCoverSingularTotalAugmentation U R hX
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  (asIso (HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation U R) n)).symm ≪≫
    asIso (HomologicalComplex.homologyMap (openCoverNerveTotalAugmentation U R) n)

/-- The nerve theorem isomorphism in homology is compatible with the two augmentations of the
total Čech--singular complex. -/
@[simp, reassoc]
theorem homologyMap_comp_singularHomologyIsoOpenCoverNerveHomology_hom
    (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation U R) n ≫
        (singularHomologyIsoOpenCoverNerveHomology U R hX hU n).hom =
      HomologicalComplex.homologyMap (openCoverNerveTotalAugmentation U R) n := by
  have := quasiIso_openCoverSingularTotalAugmentation U R hX
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  -- The isomorphism is `inv (homologyMap _ n) ≫ homologyMap _ n` by definition.
  exact IsIso.hom_inv_id_assoc
    (HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation U R) n) _

/-- **Naturality of the nerve theorem in homology.** Let `f` carry each member `U i` of an open
cover of `X` into the member `V (r i)` of an open cover of `Y`, both with contractible nonempty
finite intersections. Then the nerve theorem isomorphisms carry the map of singular homology
induced by `f` to the map of simplicial homology induced by the map of nerves `a ↦ r ∘ a`. For a
refinement of open covers of one space (`f = 𝟙 X`), the comparison through the coarser cover is
the comparison through the finer one followed by the refinement map of nerves. -/
@[reassoc]
theorem singularHomologyIsoOpenCoverNerveHomology_hom_naturality {Y : TopCat.{u}} {κ : Type u}
    (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
    [HasExactColimitsOfShape (Discrete κ) C] (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hY : ⋃ j, (V j : Set Y) = Set.univ)
    (hV : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection V a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection V a)) (n : ℕ) :
    ((singularHomologyFunctor.{u} C n).obj R).map f ≫
        (singularHomologyIsoOpenCoverNerveHomology V R hY hV n).hom =
      (singularHomologyIsoOpenCoverNerveHomology U R hX hU n).hom ≫
        SSet.homologyMap (openCoverNerveMap U V f r hf) R n := by
  have := quasiIso_openCoverSingularTotalAugmentation U R hX
  -- The two squares of augmentations, in homology.
  have hS : HomologicalComplex.homologyMap (openCoverSingularTotalMap U R V f r hf) n ≫
      HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation V R) n =
      HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation U R) n ≫
        HomologicalComplex.homologyMap (((singularChainComplexFunctor.{u} C).obj R).map f) n := by
    rw [← HomologicalComplex.homologyMap_comp,
      openCoverSingularTotalMap_comp_openCoverSingularTotalAugmentation,
      HomologicalComplex.homologyMap_comp]
  have hN : HomologicalComplex.homologyMap (openCoverSingularTotalMap U R V f r hf) n ≫
      HomologicalComplex.homologyMap (openCoverNerveTotalAugmentation V R) n =
      HomologicalComplex.homologyMap (openCoverNerveTotalAugmentation U R) n ≫
        SSet.homologyMap (openCoverNerveMap U V f r hf) R n := by
    rw [← HomologicalComplex.homologyMap_comp,
      openCoverSingularTotalMap_comp_openCoverNerveTotalAugmentation,
      HomologicalComplex.homologyMap_comp]
  refine (cancel_epi
    (HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation U R) n)).1 ?_
  -- The homology of the singular chains appears both as the target of `homologyMap` and as the
  -- value of `singularHomologyFunctor`, which agree only up to unfolding, so the steps of the
  -- calculation are closed by terms instead of rewriting the goal.
  calc _ = HomologicalComplex.homologyMap (openCoverSingularTotalMap U R V f r hf) n ≫
        HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation V R) n ≫
          (singularHomologyIsoOpenCoverNerveHomology V R hY hV n).hom :=
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((congrArg (_ ≫ ·)
          (singularHomologyFunctor_obj_map_eq_homologyMap R n f)).trans hS.symm))).trans
          (Category.assoc _ _ _)
    _ = HomologicalComplex.homologyMap (openCoverNerveTotalAugmentation U R) n ≫
        SSet.homologyMap (openCoverNerveMap U V f r hf) R n :=
        (congrArg (_ ≫ ·)
          (homologyMap_comp_singularHomologyIsoOpenCoverNerveHomology_hom V R hY hV n)).trans hN
    _ = _ := (congrArg (· ≫ _)
        (homologyMap_comp_singularHomologyIsoOpenCoverNerveHomology_hom U R hX hU n).symm).trans
          (Category.assoc _ _ _)

variable [Projective R]

variable (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **The nerve theorem in singular cohomology.** Let `U` be an open cover of `X` such that every
nonempty intersection of finitely many of its members is contractible, and let the coefficients
`R` be projective. Then the singular cohomology `Hⁿ(X; R, M)` is the cohomology of the cochains
`Hom(C(N; R), M)` of the nerve `N` of `U`. The singular chains of `X`, the total Čech--singular
complex and the chains of the nerve consist of projective objects, so the two quasi-isomorphisms
out of the total complex are chain homotopy equivalences, and `Hom(-, M)` preserves them. -/
def singularCohomologyIsoOpenCoverNerveCohomology (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    TopCat.singularCohomology.{u} R k M X n ≅
      (((openCoverNerve U).chainComplex R).linearYonedaObj k M).homology n :=
  -- The singular chain groups are `((toSSet.obj X).chainComplex R).X n` by unfolding
  -- `singularChainComplexFunctor`, and these are coproducts of copies of `R`.
  have (n : ℕ) : Projective ((((singularChainComplexFunctor.{u} C).obj R).obj X).X n) :=
    inferInstanceAs (Projective (((TopCat.toSSet.obj X).chainComplex R).X n))
  have := quasiIso_openCoverSingularTotalAugmentation U R hX
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverSingularTotalAugmentation U R) k M
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverNerveTotalAugmentation U R) k M
  -- Elaborated without the expected type, so that the instances of `IsIso` are found on the
  -- complexes as they come out of the augmentations.
  let L := TauCeti.ChainComplex.linearYonedaFunctor k M
  let e₁ := asIso (HomologicalComplex.homologyMap
    (L.map (openCoverSingularTotalAugmentation U R).op) n)
  let e₂ := asIso (HomologicalComplex.homologyMap
    (L.map (openCoverNerveTotalAugmentation U R).op) n)
  e₁ ≪≫ e₂.symm

/-- The nerve theorem isomorphism in cohomology is compatible with the maps induced by the two
augmentations of the total Čech--singular complex. -/
@[reassoc (attr := simp)]
theorem singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
    (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    (singularCohomologyIsoOpenCoverNerveCohomology U R k M hX hU n).hom ≫
        HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
          (openCoverNerveTotalAugmentation U R).op) n =
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (openCoverSingularTotalAugmentation U R).op) n := by
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverNerveTotalAugmentation U R) k M
  -- The isomorphism is `homologyMap _ n ≫ inv (homologyMap _ n)` by definition. The identity left
  -- by `IsIso.inv_hom_id` is on the cohomology of the cochains of the total complex, which is the
  -- target of the first map only up to unfolding, so `Category.comp_id` closes it by `exact`.
  refine (Category.assoc _ _ _).trans ?_
  simp only [ChainComplex.linearYonedaFunctor_obj, asIso_hom, Iso.symm_hom, asIso_inv,
    IsIso.inv_hom_id]
  exact Category.comp_id _

/-- **Naturality of the nerve theorem in cohomology.** Let `f` carry each member `U i` of an open
cover of `X` into the member `V (r i)` of an open cover of `Y`, both with contractible nonempty
finite intersections, and let the coefficients `R` be projective. Then the nerve theorem
isomorphisms carry the pullback `f^*` on singular cohomology to the map of nerve cohomology induced
by the map of nerves `a ↦ r ∘ a`. For a refinement of open covers of one space (`f = 𝟙 X`), the
comparison through the finer cover is the comparison through the coarser one followed by the
refinement map. -/
@[reassoc]
theorem singularCohomologyIsoOpenCoverNerveCohomology_hom_naturality {Y : TopCat.{u}}
    {κ : Type u} (V : κ → Opens Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) [HasExactColimitsOfShape (Discrete κ) C]
    (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a))
    (hY : ⋃ j, (V j : Set Y) = Set.univ)
    (hV : ∀ (p : ℕ) (a : Fin (p + 1) → κ), (openCoverTupleIntersection V a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection V a)) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n ≫
        (singularCohomologyIsoOpenCoverNerveCohomology U R k M hX hU n).hom =
      (singularCohomologyIsoOpenCoverNerveCohomology V R k M hY hV n).hom ≫
        HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
          (SSet.chainComplexMap (openCoverNerveMap U V f r hf) R).op) n := by
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverNerveTotalAugmentation U R) k M
  -- The two squares of augmentations, carried to cohomology by `Hom(-, M)`.
  have hS : HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (((singularChainComplexFunctor.{u} C).obj R).map f).op) n ≫
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (openCoverSingularTotalAugmentation U R).op) n =
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (openCoverSingularTotalAugmentation V R).op) n ≫
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (openCoverSingularTotalMap U R V f r hf).op) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      openCoverSingularTotalMap_comp_openCoverSingularTotalAugmentation]
  have hN : HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (openCoverNerveTotalAugmentation V R).op) n ≫
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (openCoverSingularTotalMap U R V f r hf).op) n =
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (SSet.chainComplexMap (openCoverNerveMap U V f r hf) R).op) n ≫
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
        (openCoverNerveTotalAugmentation U R).op) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      openCoverSingularTotalMap_comp_openCoverNerveTotalAugmentation]
  refine (cancel_mono (HomologicalComplex.homologyMap
    ((ChainComplex.linearYonedaFunctor k M).map (openCoverNerveTotalAugmentation U R).op) n)).1 ?_
  -- The singular cochains of `X` appear both through `TopCat.singularCochainComplexMap` and as
  -- the target of `(ChainComplex.linearYonedaFunctor k M).map`, which agree only up to
  -- unfolding, so the steps of the calculation are closed by terms instead of rewriting the goal.
  calc _ = TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n ≫
        HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
          (openCoverSingularTotalAugmentation U R).op) n :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap U R k M hX hU n))
    _ = (singularCohomologyIsoOpenCoverNerveCohomology V R k M hY hV n).hom ≫
        HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
          (openCoverNerveTotalAugmentation V R).op) n ≫
        HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor k M).map
          (openCoverSingularTotalMap U R V f r hf).op) n :=
        hS.trans ((congrArg (· ≫ _)
          (singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
            V R k M hY hV n).symm).trans (Category.assoc _ _ _))
    _ = _ := (congrArg (_ ≫ ·) hN).trans (Category.assoc _ _ _).symm

end Abelian

end TauCeti.TopCat
