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
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Restricted unordered Čech columns

A restriction of the Čech nerve over a subcomplex of the small singular simplices
restricts each tuple intersection. Exactness of the coproduct indexed by the tuples
in a fixed degree passes comparison on each tuple intersection to the column.
For finite covers these coproducts are exact in any abelian category.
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
  let j := (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι
  have hpre : (S.image j).preimage j = S := S.preimage_image j
  have hcomp : (S.image j).preimage
      (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (openCoverTupleIntersection U a)))) =
      openCoverCechTupleSubcomplex U S a := by
    rw [← openCoverCechTupleAugmentation_ι U a, SSet.Subcomplex.preimage_comp, hpre]
    exact S.preimage_comp _ _
  rw [← hcomp, SSet.Subcomplex.preimage_obj, Set.mem_preimage]

/-- The inclusion from a restricted tuple summand into the restricted Čech term. -/
abbrev openCoverCechTupleSubcomplexInclusion {p : ℕ} (a : Fin (p + 1) → ι) :
    (openCoverCechTupleSubcomplex U S a).toSSet ⟶
      (openCoverSubcomplexAugmentedSingularNerve U S).left.obj (op ⦋p⦌) :=
  (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).fromPreimage
    (TopCat.toSSet.map (openCoverCechTupleInclusion U a))

/-- Composing the restricted tuple inclusion with the restriction inclusion recovers the ordinary
tuple map on its restricted domain. -/
@[simp]
theorem openCoverCechTupleSubcomplexInclusion_ι {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleSubcomplexInclusion U S a ≫
        (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).ι =
      (openCoverCechTupleSubcomplex U S a).ι ≫
        TopCat.toSSet.map (openCoverCechTupleInclusion U a) :=
  SSet.Subcomplex.fromPreimage_ι _ _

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
  have hL : IsColimit cL := isColimitOpenCoverSingularColumnCofan U R p
  have ha : (HomologicalComplex.quasiIso C (ComplexShape.down ℕ)).functorCategory _ α := by
    intro a
    exact (HomologicalComplex.mem_quasiIso_iff _).mpr (h a.as)
  have hc := MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := HomologicalComplex.quasiIso C (ComplexShape.down ℕ))
    _ _ cK cL hK hL α ha (F.map P.ι)
    (fun a ↦ by
      simp only [cK, cL, α, Cofan.mk_ι_app, Discrete.natTrans_app]
      exact (F.map_comp (openCoverCechTupleSubcomplexInclusion U S a.as) P.ι).symm.trans
        ((congrArg F.map (openCoverCechTupleSubcomplexInclusion_ι U S a.as)).trans
          (F.map_comp (openCoverCechTupleSubcomplex U S a.as).ι (i a.as))))
  rw [openCoverSubcomplexSingularBicomplexInclusion_f]
  exact (HomologicalComplex.mem_quasiIso_iff _).mp hc

private theorem hasExactColimitsOfShape_discrete_tuples [HasExactColimitsOfShape (Discrete ι) C]
    (p : ℕ) : HasExactColimitsOfShape (Discrete (Fin (p + 1) → ι)) C := by
  classical
  rcases finite_or_infinite ι with hι | hι
  · have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    infer_instance
  · have hcard : Cardinal.lift.{u} (Cardinal.mk (Fin (p + 1) → ι)) =
        Cardinal.lift.{u} (Cardinal.mk ι) := by
      rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_arrow, Cardinal.lift_uzero,
        Cardinal.lift_mk_fin]
      exact Cardinal.power_nat_eq (Cardinal.aleph0_le_mk ι) (by omega)
    let e := (Cardinal.lift_mk_eq'.1 hcard).some
    exact HasExactColimitsOfShape.of_domain_equivalence C (Discrete.equivalence e.symm)

/-- If the restriction compares by quasi-isomorphisms on every tuple intersection of
an open cover and the tuple coproducts are exact, its small chains compute ordinary
singular homology. -/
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
  have := hasExactColimitsOfShape_discrete_tuples (C := C) (ι := ι) p
  exact quasiIso_openCoverSubcomplexSingularBicomplexInclusion_f U S R p (h p)

end TauCeti.TopCat
