/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Independence of the matrix presentation of a real algebraic Lie group

The real points of a closed subgroup of `GLₙ` carry the Lie group charts given by the
closed-subgroup theorem. A bialgebra isomorphism between two quotient coordinate rings
induces a multiplicative diffeomorphism between the two matrix realizations. In particular,
two closed matrix embeddings of the same affine algebraic group give the same smooth
structure on its real points under the natural identification.

The comparison first identifies both matrix realizations with their points in the evaluation
topology. It then uses automatic smoothness of continuous homomorphisms between real Lie
groups, via `ContinuousMulEquiv.toDiffeomorph`.
-/

public section

open CategoryTheory Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

-- Use the topology of the operator norm for the ambient manifold model.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.GeneralLinear

variable {m n : ℕ}
  (I : HopfIdeal ℝ (coordinateHopfAlgebra ℝ m))
  (J : HopfIdeal ℝ (coordinateHopfAlgebra ℝ n))

/-- The model space of the real points, given by their Lie algebra as a closed matrix subgroup. -/
abbrev HopfIdealPointsModel :=
  (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ))
    (hopfIdealPointsSubgroup m I ℝ)).toSubmodule

/-- The embedded Lie subgroup structure on the real points of a closed subgroup of `GLₘ`. -/
def hopfIdealPointsEmbeddedData :
    Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ)
      (hopfIdealPointsSubgroup m I ℝ) (HopfIdealPointsModel I) :=
  Lie.EmbeddedLieSubgroupData.ofIsClosed (isClosed_hopfIdealPointsSubgroup m I)

/-- The real points carry the charts of their closed matrix subgroup. -/
instance instChartedSpaceHopfIdealPointsSubgroup :
    ChartedSpace (HopfIdealPointsModel I) (hopfIdealPointsSubgroup m I ℝ) :=
  (hopfIdealPointsEmbeddedData I).chartedSpace

/-- Multiplication and inversion on the real points are smooth in the closed-subgroup charts. -/
instance instLieGroupHopfIdealPointsSubgroup :
    LieGroup 𝓘(ℝ, HopfIdealPointsModel I) ∞ (hopfIdealPointsSubgroup m I ℝ) :=
  (hopfIdealPointsEmbeddedData I).lieGroup

variable {I J}
  (e : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℝ n) J ≃ₐc[ℝ]
    CommHopfAlgCat.quotient (coordinateHopfAlgebra ℝ m) I)

/-- The comparison of real points of two isomorphic closed subgroups is smooth in both
directions for the closed-subgroup Lie group structures. -/
def hopfIdealPointsDiffeomorph : hopfIdealPointsSubgroup m I ℝ ≃ₘ⟮
    𝓘(ℝ, HopfIdealPointsModel I), 𝓘(ℝ, HopfIdealPointsModel J)⟯
      hopfIdealPointsSubgroup n J ℝ :=
  -- Regard the comparison as an isomorphism for the topologies used in the manifold charts.
  let comparison : hopfIdealPointsSubgroup m I ℝ ≃ₜ* hopfIdealPointsSubgroup n J ℝ :=
    hopfIdealPointsCongr (R := ℝ) e
  comparison.toDiffeomorph 𝓘(ℝ, HopfIdealPointsModel I) 𝓘(ℝ, HopfIdealPointsModel J)

/-- The diffeomorphism evaluates as the topological group isomorphism induced by the
coordinate isomorphism. -/
@[simp]
theorem hopfIdealPointsDiffeomorph_apply (x : hopfIdealPointsSubgroup m I ℝ) :
    hopfIdealPointsDiffeomorph e x = hopfIdealPointsCongr e x :=
  congrFun (ContinuousMulEquiv.coe_toDiffeomorph _) x

/-- The inverse diffeomorphism evaluates as the inverse topological group isomorphism. -/
@[simp]
theorem hopfIdealPointsDiffeomorph_symm_apply (x : hopfIdealPointsSubgroup n J ℝ) :
    (hopfIdealPointsDiffeomorph e).symm x = (hopfIdealPointsCongr e).symm x :=
  congrFun (ContinuousMulEquiv.coe_toDiffeomorph_symm _) x

end TauCeti.GeneralLinear
