/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.Subcomplex
public import TauCeti.AlgebraicTopology.Singular.Cech.UnorderedColumns
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex.Coproduct
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Coproducts

/-!
# Restricted unordered Čech columns

A restriction of the Čech nerve over a subcomplex of the small singular simplices
restricts each tuple intersection. Exactness of the coproduct indexed by the tuples
in a fixed degree passes comparison on each tuple intersection to the column.

Exactness of coproducts indexed by the cover gives exactness of the tuple coproducts in
every Čech degree (`CategoryTheory.Limits.hasExactColimitsOfShape_discrete_pi`). So if the
comparisons on all tuple intersections are quasi-isomorphisms, then the inclusion from the
chains of the chosen small subcomplex into the singular chains of the space is a
quasi-isomorphism with coefficients `R`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial
universe u v

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable (S : (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).toSSet.Subcomplex)

/-- The part of a tuple summand satisfying the restriction on its image in the ambient space. -/
abbrev openCoverCechTupleSubcomplex {p : ℕ} (a : Fin (p + 1) → ι) :
    (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).Subcomplex :=
  (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).preimage
    (TopCat.toSSet.map (openCoverCechTupleInclusion U a))

/-- The restriction of a tuple summand is the preimage, along the inclusion of the tuple
intersection into the space, of the image of the chosen small subcomplex. -/
theorem openCoverCechTupleSubcomplex_eq_preimage {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleSubcomplex U S a =
      (S.image (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι).preimage
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal (openCoverTupleIntersection U a)))) := by
  rw [← openCoverCechTupleAugmentation_ι U a, SSet.Subcomplex.preimage_comp,
    SSet.Subcomplex.preimage_image]
  exact (S.preimage_comp _ _).symm

/-- A tuple simplex belongs to the restriction iff its ambient image lies in the image of the
chosen small subcomplex. -/
@[simp]
theorem mem_openCoverCechTupleSubcomplex_iff {p : ℕ} (a : Fin (p + 1) → ι)
    (q : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).obj q) :
    x ∈ (openCoverCechTupleSubcomplex U S a).obj q ↔
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (openCoverTupleIntersection U a)))).app q x ∈
        (S.image (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι).obj q := by
  rw [openCoverCechTupleSubcomplex_eq_preimage, SSet.Subcomplex.preimage_obj, Set.mem_preimage]

/-- The inclusion from a restricted tuple summand into the restricted Čech term.
Its composition with the restriction inclusion is computed by `SSet.Subcomplex.fromPreimage_ι`. -/
abbrev openCoverCechTupleSubcomplexInclusion {p : ℕ} (a : Fin (p + 1) → ι) :
    (openCoverCechTupleSubcomplex U S a).toSSet ⟶
      (openCoverSubcomplexAugmentedSingularNerve U S).left.obj (op ⦋p⦌) :=
  (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).fromPreimage
    (TopCat.toSSet.map (openCoverCechTupleInclusion U a))

/-- The restricted Čech term is the coproduct of the restricted tuple summands. -/
def isColimitOpenCoverCechSubcomplexCofan (p : ℕ) :
    IsColimit (Cofan.mk ((openCoverSubcomplexAugmentedSingularNerve U S).left.obj (op ⦋p⦌))
      (fun a : Fin (p + 1) → ι ↦ openCoverCechTupleSubcomplexInclusion U S a)) :=
  SSet.Subcomplex.isColimitCofanOfPreimage _ _ (isColimitOpenCoverTupleSSetCofan U)

variable {C : Type v} [Category C] [Abelian C] [HasCoproducts.{u} C]
  (R : C)

/-- If the inclusions are quasi-isomorphisms on all tuple intersections, the restricted
Čech column includes by a quasi-isomorphism whenever its tuple coproduct is exact. -/
theorem quasiIso_openCoverSubcomplexSingularBicomplexInclusion_f (p : ℕ)
    [HasExactColimitsOfShape (Discrete (Fin (p + 1) → ι)) C]
    (h : ∀ a : Fin (p + 1) → ι, QuasiIso
      (SSet.chainComplexMap (openCoverCechTupleSubcomplex U S a).ι R)) :
    QuasiIso ((openCoverSubcomplexSingularBicomplexInclusion U S R).f p) := by
  let F := (SSet.chainComplexFunctor C).obj R
  let B := openCoverSmallAugmentedSingularNerve U
  let P := S.preimage (B.hom.app (op ⦋p⦌))
  let i (a : Fin (p + 1) → ι) :
      TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a)) ⟶ B.left.obj (op ⦋p⦌) :=
    TopCat.toSSet.map (openCoverCechTupleInclusion U a)
  let K (a : Fin (p + 1) → ι) := F.obj (openCoverCechTupleSubcomplex U S a).toSSet
  let L (a : Fin (p + 1) → ι) := F.obj (TopCat.toSSet.obj
    (TopCat.of (openCoverTupleIntersection U a)))
  let α : Discrete.functor K ⟶ Discrete.functor L :=
    Discrete.natTrans (fun a ↦ F.map (openCoverCechTupleSubcomplex U S a.as).ι)
  let cK := Cofan.mk (F.obj ((B.restrictSubcomplex S).left.obj (op ⦋p⦌)))
    (fun a ↦ F.map (openCoverCechTupleSubcomplexInclusion U S a))
  let cL := Cofan.mk (F.obj (B.left.obj (op ⦋p⦌))) (fun a ↦ F.map (i a))
  have hK : IsColimit cK := isColimitCofanMkObjOfIsColimit F _ _
    (isColimitOpenCoverCechSubcomplexCofan U S p)
  have hL : IsColimit cL := isColimitCofanMkObjOfIsColimit F _ _
    (isColimitOpenCoverTupleSSetCofan U)
  have ha : (HomologicalComplex.quasiIso C (ComplexShape.down ℕ)).functorCategory _ α := by
    intro a
    exact (HomologicalComplex.mem_quasiIso_iff _).mpr (h a.as)
  have hc := MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := HomologicalComplex.quasiIso C (ComplexShape.down ℕ))
    _ _ cK cL hK hL α ha (F.map P.ι)
    (fun a ↦ by
      simp only [cK, cL, α, Cofan.mk_ι_app, Discrete.natTrans_app]
      exact (F.map_comp (openCoverCechTupleSubcomplexInclusion U S a.as) P.ι).symm.trans
        ((congrArg F.map (SSet.Subcomplex.fromPreimage_ι _ _)).trans
          (F.map_comp (openCoverCechTupleSubcomplex U S a.as).ι (i a.as))))
  rw [openCoverSubcomplexSingularBicomplexInclusion_f]
  exact (HomologicalComplex.mem_quasiIso_iff _).mp hc

/-- If the restriction compares by quasi-isomorphisms on every tuple intersection of
an open cover and coproducts indexed by the cover are exact, then the inclusion from the
chains of the chosen small subcomplex into the singular chains of the space is a
quasi-isomorphism with coefficients `R`. -/
theorem quasiIso_openCoverSubcomplexSingularChainMap_of_tuples
    [HasExactColimitsOfShape (Discrete ι) C]
    (hU : ⋃ i, (U i : Set X) = Set.univ)
    (h : ∀ (p : ℕ) (a : Fin (p + 1) → ι), QuasiIso
      (SSet.chainComplexMap (openCoverCechTupleSubcomplex U S a).ι R)) :
    QuasiIso (SSet.chainComplexMap
      (S.ι ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι) R) := by
  have := hasCoproducts_shrink.{0, u} (C := C)
  apply quasiIso_openCoverSubcomplexSingularChainMap_of_columns U S R hU
  intro p
  have := hasExactColimitsOfShape_discrete_pi C (ι := ι) (Fin (p + 1))
  exact quasiIso_openCoverSubcomplexSingularBicomplexInclusion_f U S R p (h p)

end TauCeti.TopCat
