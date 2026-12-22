/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Cech.DoubleComplex

/-!
# Unordered Čech columns

The singular simplices of a term of the Čech nerve of a cover split over all tuples of
cover members. In each tuple the summand consists of the singular simplices in the
intersection of those members. The decomposition follows from connectedness of the
source simplex and the universal property of the wide pullback.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial

universe u v

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} {J : Type} (U : ι → Opens X)

/-- A singular simplex in the wide pullback belongs to exactly one tuple summand. -/
theorem toSSet_openCoverTupleInclusion_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun z : Σ a : J → ι,
        (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).obj n ↦
      (TopCat.toSSet.map (openCoverTupleInclusion U z.1)).app n z.2) := by
  let D := SimplexCategory.toTop.{u}.obj n.unop
  let : ConnectedSpace D := inferInstanceAs (ConnectedSpace (SimplexCategory.toTop.{u}.obj n.unop))
  exact Equiv.ulift.symm.bijective.comp ((openCoverTupleInclusion_bijective U (D := D)).comp
    (Equiv.sigmaCongrRight (fun _ ↦ Equiv.ulift)).bijective)

/-- The singular simplicial set of the wide pullback is the coproduct of the tuple intersections. -/
def isColimitOpenCoverTupleSSetCofan :
    IsColimit (Cofan.mk
      (TopCat.toSSet.obj
        (widePullback X (fun _ : J ↦ TopCat.of (Σ i, U i)) (fun _ ↦ openCoverMap U)))
      (fun a : J → ι ↦ TopCat.toSSet.map (openCoverTupleInclusion U a))) :=
  evaluationJointlyReflectsColimits _ fun n ↦ (isColimitMapCoconeCofanMkEquiv _ _ _).symm
    ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
      (toSSet_openCoverTupleInclusion_bijective U n)).some

variable {C : Type v} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- A column of the unordered Čech–singular bicomplex is the coproduct of the singular
chain complexes of the tuple intersections. -/
def isColimitOpenCoverSingularColumnCofan (p : ℕ) :
    IsColimit (Cofan.mk ((openCoverSingularBicomplex U R).X p)
      (fun a : Fin (p + 1) → ι ↦
        ((singularChainComplexFunctor.{u} C).obj R).map (openCoverCechTupleInclusion U a))) :=
  isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor.{u} C).obj R) _ _
    (isColimitOpenCoverTupleSSetCofan U)

end TauCeti.TopCat
