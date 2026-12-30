/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LieGroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Lie group structures at the infinite places

The chosen closed immersion supplies a real Lie group structure on the local points.
Use the induced Lie group structure on each compact subgroup. These are the two
model spaces used for the differential of the inclusion, the action of the compact
subgroup and the comparison with the algebraic tangent space.
-/

public section

noncomputable section

open NumberField
open scoped ContDiff Manifold

namespace TauCeti.AdelicPoints

open PointTopology Lie
open scoped Matrix.Norms.Operator
open scoped TauCeti.GeneralLinear.ClosedImmersion

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d : AutomorphicData K H)

namespace AutomorphicData

variable (w : InfinitePlace K)

/-- The models for the real Lie group and its maximal compact subgroup.
The first structure realizes the matrix embedding as a smooth immersion,
the second realizes the subgroup as an embedded Lie subgroup. -/
structure LieModels where
  /-- A real model space for the full group. -/
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [charts : ChartedSpace E (InfiniteLocalPoints K H w)]
  /-- The embedding is smooth, as are the group operations. -/
  atlas : IsLieGroupAtlas
    𝓘(ℝ, Matrix (Fin d.embedding.dim) (Fin d.embedding.dim) ℂ)
    (fun g ↦ (d.embedding.complexMatrix w g).val) charts
  /-- A real model space for the compact subgroup. -/
  F : Type u
  [normedCompact : NormedAddCommGroup F]
  [spaceCompact : NormedSpace ℝ F]
  /-- An embedded Lie subgroup with its induced topology. -/
  subgroup : EmbeddedLieSubgroupData 𝓘(ℝ, E) (d.compactSubgroup w) F

attribute [instance] LieModels.normed LieModels.space LieModels.charts
  LieModels.normedCompact LieModels.spaceCompact

/-- Model the group on the Lie algebra of its image, and its compact subgroup
on the corresponding Lie subalgebra. -/
def models : d.LieModels w :=
  letI := d.embedding.complexMatrixChartedSpace w
  letI := d.embedding.lieGroup_complexMatrixChartedSpace w
  let V := (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, d.embedding.complexMatrixLieModel w)) (d.compactSubgroup w)).toSubmodule
  let sub : EmbeddedLieSubgroupData 𝓘(ℝ, d.embedding.complexMatrixLieModel w)
      (d.compactSubgroup w) V :=
    EmbeddedLieSubgroupData.ofIsClosed (d.isCompact_compactSubgroup w).isClosed
  { E := d.embedding.complexMatrixLieModel w
    atlas := d.embedding.isLieGroupAtlas_complexMatrixChartedSpace w
    F := V
    subgroup := sub }

/-- The matrix realization is an immersion into a finite-dimensional space. -/
instance (m : d.LieModels w) : FiniteDimensional ℝ m.E :=
  m.atlas.isImmersion.finiteDimensional_tangentSpace 1 (by simp)

instance (m : d.LieModels w) : FiniteDimensional ℝ m.F := m.subgroup.finiteDimensional

instance (m : d.LieModels w) : CompleteSpace m.E := FiniteDimensional.completeSpace ℝ m.E

instance (m : d.LieModels w) : LieGroup 𝓘(ℝ, m.E) ∞ (InfiniteLocalPoints K H w) :=
  m.atlas.lieGroup

instance (m : d.LieModels w) : ChartedSpace m.F (d.compactSubgroup w) :=
  m.subgroup.chartedSpace

instance (m : d.LieModels w) : LieGroup 𝓘(ℝ, m.F) ∞ (d.compactSubgroup w) :=
  m.subgroup.lieGroup

end AutomorphicData

end TauCeti.AdelicPoints
