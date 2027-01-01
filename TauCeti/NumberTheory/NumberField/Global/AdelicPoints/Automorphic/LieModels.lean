/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LieGroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Lie group structures at the infinite places

For each infinite place the matrix embedding supplies a real Lie group structure on
the local points. The maximal compact subgroup specified by the automorphic data
inherits the structure of an embedded Lie subgroup. Both real model spaces are
finite-dimensional and complete. The identity on the local points is a diffeomorphism
even when the models come from different automorphic data. For fixed data the same
holds on the chosen maximal compact subgroup.

The argument for finite dimensionality of the ambient model follows
`Manifold.IsImmersionAtOfComplement.nonempty_continuousLinearEquiv`.
The two identity diffeomorphisms follow the construction in
`TauCeti.GeneralLinear.ClosedImmersion.matrixDiffeomorph`.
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
  [normedAddCommGroupE : NormedAddCommGroup E]
  [normedSpaceE : NormedSpace ℝ E]
  [chartedSpace : ChartedSpace E (InfiniteLocalPoints K H w)]
  /-- The group operations are smooth and the matrix realization is a smooth immersion. -/
  isLieGroupAtlas : IsLieGroupAtlas
    𝓘(ℝ, Matrix (Fin d.embedding.dim) (Fin d.embedding.dim) ℂ)
    (fun g ↦ (d.embedding.complexMatrix w g).val) chartedSpace
  /-- A real model space for the compact subgroup. -/
  F : Type u
  [normedAddCommGroupF : NormedAddCommGroup F]
  [normedSpaceF : NormedSpace ℝ F]
  /-- An embedded Lie subgroup with its induced topology. -/
  compactSubgroupData : EmbeddedLieSubgroupData 𝓘(ℝ, E) (d.compactSubgroup w) F

attribute [instance] LieModels.normedAddCommGroupE LieModels.normedSpaceE LieModels.chartedSpace
  LieModels.normedAddCommGroupF LieModels.normedSpaceF

/-- Model the group on the Lie algebra of its image, and its compact subgroup
on the corresponding Lie subalgebra. -/
def lieModels : d.LieModels w :=
  letI := d.embedding.complexMatrixChartedSpace w
  letI := d.embedding.lieGroup_complexMatrixChartedSpace w
  let V := (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, d.embedding.complexMatrixLieModel w)) (d.compactSubgroup w)).toSubmodule
  let sub : EmbeddedLieSubgroupData 𝓘(ℝ, d.embedding.complexMatrixLieModel w)
      (d.compactSubgroup w) V :=
    EmbeddedLieSubgroupData.ofIsClosed (d.isCompact_compactSubgroup w).isClosed
  { E := d.embedding.complexMatrixLieModel w
    isLieGroupAtlas := d.embedding.isLieGroupAtlas_complexMatrixChartedSpace w
    F := V
    compactSubgroupData := sub }

/-- The canonical models use the matrix charts on the full group and the Lie subalgebra
of the chosen maximal compact subgroup as its model space. -/
theorem lieModels_def :
    d.lieModels w =
      letI := d.embedding.complexMatrixChartedSpace w
      letI := d.embedding.lieGroup_complexMatrixChartedSpace w
      let V := (lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, d.embedding.complexMatrixLieModel w)) (d.compactSubgroup w)).toSubmodule
      let sub : EmbeddedLieSubgroupData 𝓘(ℝ, d.embedding.complexMatrixLieModel w)
          (d.compactSubgroup w) V :=
        EmbeddedLieSubgroupData.ofIsClosed (d.isCompact_compactSubgroup w).isClosed
      { E := d.embedding.complexMatrixLieModel w
        isLieGroupAtlas := d.embedding.isLieGroupAtlas_complexMatrixChartedSpace w
        F := V
        compactSubgroupData := sub } :=
  (rfl)

/-- The real model space for the full group is finite-dimensional. -/
instance (m : d.LieModels w) : FiniteDimensional ℝ m.E := by
  have h := m.isLieGroupAtlas.isImmersion.isImmersionAt 1
  have : FiniteDimensional ℝ (m.E × h.complement) := h.equiv.symm.toLinearEquiv.finiteDimensional
  exact Module.Finite.of_surjective (LinearMap.fst ℝ m.E h.complement) LinearMap.fst_surjective

instance (m : d.LieModels w) : FiniteDimensional ℝ m.F := m.compactSubgroupData.finiteDimensional

instance (m : d.LieModels w) : CompleteSpace m.E := FiniteDimensional.completeSpace ℝ m.E

instance (m : d.LieModels w) : CompleteSpace m.F := FiniteDimensional.completeSpace ℝ m.F

instance (m : d.LieModels w) : LieGroup 𝓘(ℝ, m.E) ∞ (InfiniteLocalPoints K H w) :=
  m.isLieGroupAtlas.lieGroup

instance (m : d.LieModels w) : ChartedSpace m.F (d.compactSubgroup w) :=
  m.compactSubgroupData.chartedSpace

instance (m : d.LieModels w) : LieGroup 𝓘(ℝ, m.F) ∞ (d.compactSubgroup w) :=
  m.compactSubgroupData.lieGroup

namespace LieModels

variable {d w} (m : d.LieModels w)

section

variable {d' : AutomorphicData K H} (m' : d'.LieModels w)

/-- The identity on the local points is smooth in both directions between any two
choices of models at the same infinite place, even for different matrix embeddings. -/
def diffeomorph :
    Diffeomorph 𝓘(ℝ, m.E) 𝓘(ℝ, m'.E)
      (InfiniteLocalPoints K H w) (InfiniteLocalPoints K H w) ∞ :=
  (ContinuousMulEquiv.refl _).toDiffeomorph _ _

@[simp]
theorem diffeomorph_apply (g : InfiniteLocalPoints K H w) :
    m.diffeomorph m' g = g := by
  rw [diffeomorph, ContinuousMulEquiv.coe_toDiffeomorph]
  rfl

@[simp]
theorem diffeomorph_symm_apply (g : InfiniteLocalPoints K H w) :
    (m.diffeomorph m').symm g = g := by
  rw [diffeomorph, ContinuousMulEquiv.coe_toDiffeomorph_symm]
  rfl

end

variable (m' : d.LieModels w)

/-- The induced Lie group structures on the chosen maximal compact subgroup are
diffeomorphic by the identity. -/
def compactSubgroupDiffeomorph :
    Diffeomorph 𝓘(ℝ, m.F) 𝓘(ℝ, m'.F) (d.compactSubgroup w) (d.compactSubgroup w) ∞ :=
  (ContinuousMulEquiv.refl _).toDiffeomorph _ _

@[simp]
theorem compactSubgroupDiffeomorph_apply (g : d.compactSubgroup w) :
    m.compactSubgroupDiffeomorph m' g = g := by
  rw [compactSubgroupDiffeomorph, ContinuousMulEquiv.coe_toDiffeomorph]
  rfl

@[simp]
theorem compactSubgroupDiffeomorph_symm_apply (g : d.compactSubgroup w) :
    (m.compactSubgroupDiffeomorph m').symm g = g := by
  rw [compactSubgroupDiffeomorph, ContinuousMulEquiv.coe_toDiffeomorph_symm]
  rfl

end LieModels

end AutomorphicData

end TauCeti.AdelicPoints
