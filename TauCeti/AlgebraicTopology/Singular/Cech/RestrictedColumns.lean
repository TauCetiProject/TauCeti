/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.Subcomplex
public import TauCeti.AlgebraicTopology.Singular.Cech.UnorderedColumns
import TauCeti.AlgebraicTopology.SimplicialSet.SubcomplexCoproduct
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso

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

/-- The singular map of a tuple inclusion, viewed as a map into the underlying
term of the augmented Čech nerve. -/
abbrev openCoverCechTupleSingularMap {p : ℕ} (a : Fin (p + 1) → ι) :
    TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a)) ⟶
      (openCoverSmallAugmentedSingularNerve U).left.obj (op ⦋p⦌) := by
  -- Restricting the augmentation changes its point, leaving the nerve terms intact.
  change _ ⟶ TopCat.toSSet.obj ((openCoverArrow U).cechNerve _⦋p⦌)
  exact TopCat.toSSet.map (openCoverCechTupleInclusion U a)

/-- The augmented singular map from a tuple intersection to the small singular simplices. -/
abbrev openCoverCechTupleAugmentation {p : ℕ} (a : Fin (p + 1) → ι) :
    TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a)) ⟶
      (openCoverSmallAugmentedSingularNerve U).right :=
  openCoverCechTupleSingularMap U a ≫
    (openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌)

/-- The tuple augmentation followed by the small-simplex inclusion is the ambient inclusion. -/
@[simp]
theorem openCoverCechTupleAugmentation_ι {p : ℕ} (a : Fin (p + 1) → ι) :
    openCoverCechTupleAugmentation U a ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal _)) := by
  let i := openCoverCechTupleSingularMap U a
  let b := WidePullback.base (fun _ : Fin (p + 1) ↦ openCoverMap U)
  let f := (openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌)
  let j := (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι
  calc
    (i ≫ f) ≫ j = i ≫ (f ≫ j) := Category.assoc _ _ _
    _ = _ := by
      have hj := openCoverSmallAugmentedSingularNerve_hom_app_ι U (op ⦋p⦌)
      rw [show f ≫ j = _ from hj]
      -- The tuple singular map is the singular functor applied to the tuple inclusion.
      change TopCat.toSSet.map (openCoverCechTupleInclusion U a) ≫ TopCat.toSSet.map b = _
      rw [← Functor.map_comp]
      exact congrArg TopCat.toSSet.map (openCoverTupleInclusion_base U a)

/-- The part of a tuple summand satisfying the restriction on its image in the ambient space. -/
abbrev openCoverCechTupleSubcomplex {p : ℕ} (a : Fin (p + 1) → ι) :
    (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).Subcomplex :=
  S.preimage (openCoverCechTupleAugmentation U a)

/-- The restricted Čech column, before applying chains, is the coproduct of the
restricted tuple summands. -/
def isColimitOpenCoverCechSubcomplexCofan (p : ℕ) :
    IsColimit (Cofan.mk ((openCoverSubcomplexAugmentedSingularNerve U S).left.obj (op ⦋p⦌))
      (fun a : Fin (p + 1) → ι ↦
        (S.preimage ((openCoverSmallAugmentedSingularNerve U).hom.app (op ⦋p⦌))).fromPreimage
          (openCoverCechTupleSingularMap U a))) :=
  SSet.Subcomplex.isColimitCofanOfPreimage _ _ (isColimitOpenCoverTupleSSetCofan U)

variable {C : Type v} [Category C] [Abelian C] [HasCoproducts.{u} C]
  (R : C)

/-- If the inclusions are quasi-isomorphisms on all tuple intersections, the restricted
Čech column includes by a quasi-isomorphism whenever its tuple coproduct is exact. -/
theorem quasiIso_openCoverSubcomplexSingularColumnInclusion (p : ℕ)
    [HasExactColimitsOfShape (Discrete (Fin (p + 1) → ι)) C]
    (h : ∀ a : Fin (p + 1) → ι, QuasiIso
      (SSet.chainComplexMap (openCoverCechTupleSubcomplex U S a).ι R)) :
    QuasiIso ((openCoverSubcomplexSingularBicomplexInclusion U S R).f p) := by
  let F := (SSet.chainComplexFunctor C).obj R
  let B := openCoverSmallAugmentedSingularNerve U
  let P := S.preimage (B.hom.app (op ⦋p⦌))
  let i (a : Fin (p + 1) → ι) := openCoverCechTupleSingularMap U a
  let K (a : Fin (p + 1) → ι) := F.obj (P.preimage (i a)).toSSet
  let L (a : Fin (p + 1) → ι) := F.obj (TopCat.toSSet.obj
    (TopCat.of (openCoverTupleIntersection U a)))
  let α : Discrete.functor K ⟶ Discrete.functor L :=
    Discrete.natTrans (fun a ↦ F.map (P.preimage (i a.as)).ι)
  let cK := Cofan.mk (F.obj P.toSSet) (fun a ↦ F.map (P.fromPreimage (i a)))
  let cL := Cofan.mk (F.obj (B.left.obj (op ⦋p⦌))) (fun a ↦ F.map (i a))
  have hK : IsColimit cK := isColimitCofanMkObjOfIsColimit F _ _
    (isColimitOpenCoverCechSubcomplexCofan U S p)
  have hL : IsColimit cL := isColimitOpenCoverSingularColumnCofan U R p
  have ha : (HomologicalComplex.quasiIso C (ComplexShape.down ℕ)).functorCategory _ α := by
    intro a
    exact (HomologicalComplex.mem_quasiIso_iff _).mpr (h a.as)
  have hc := MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := HomologicalComplex.quasiIso C (ComplexShape.down ℕ))
    _ _ cK cL hK hL α ha (F.map P.ι) (fun a ↦ by
      -- The cocone maps and the discrete natural transformation are the indicated chain maps.
      change F.map (P.fromPreimage (i a.as)) ≫ F.map P.ι =
        F.map (P.preimage (i a.as)).ι ≫ F.map (i a.as)
      rw [← F.map_comp, ← F.map_comp, SSet.Subcomplex.fromPreimage_ι])
  rw [openCoverSubcomplexSingularBicomplexInclusion_f]
  exact (HomologicalComplex.mem_quasiIso_iff _).mp hc

variable [HasCoproducts.{0} C]

/-- If the restriction compares by quasi-isomorphisms on every tuple intersection of
an open cover and the tuple coproducts are exact, its small chains compute ordinary
singular homology. -/
theorem quasiIso_openCoverSubcomplexSingularChainMap_of_tuples
    [∀ p : ℕ, HasExactColimitsOfShape (Discrete (Fin (p + 1) → ι)) C]
    (hU : ⋃ i, (U i : Set X) = Set.univ)
    (h : ∀ (p : ℕ) (a : Fin (p + 1) → ι), QuasiIso
      (SSet.chainComplexMap (openCoverCechTupleSubcomplex U S a).ι R)) :
    QuasiIso (SSet.chainComplexMap
      (S.ι ≫ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι) R) :=
  quasiIso_openCoverSubcomplexSingularChainMap_of_columns U S R hU
    (fun p ↦ quasiIso_openCoverSubcomplexSingularColumnInclusion U S R p (h p))

end TauCeti.TopCat
