/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Transport
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Archimedean

/-!
# Lie groups at archimedean places

Endow the points at an infinite place with a smooth Lie group structure
for the point topology. The charts are obtained from the closed subgroup
theorem applied to a faithful algebraic matrix representation. In particular
the map recording the matrix entries is a smooth immersion.
-/

public noncomputable section

open NumberField Matrix
open scoped MatrixGroups Matrix.Norms.Operator ContDiff Manifold

namespace TauCeti.GeneralLinear.ClosedImmersion

open Lie

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {K H : Type*} [Field K] [Semiring H] [HopfAlgebra K H]
  (e : ClosedImmersion K H) (w : InfinitePlace K)

/-- The real vector space modelling the local Lie group. -/
abbrev realModel :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ))
    (e.complexMatrix w).range).toSubmodule

/-- Cartan's theorem applied to the actual point topology. -/
theorem exists_isLieGroupAtlas :
    ∃ c : ChartedSpace (e.realModel w) (WithConv (H →ₐ[K] w.Completion)),
      IsLieGroupAtlas 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ)
        (fun g ↦ (e.complexMatrix w g).val) c := by
  have hc : IsClosed ((e.complexMatrix w).range : Set (GL (Fin e.dim) ℂ)) :=
    (e.isClosedEmbedding_complexMatrix w).isClosed_range
  exact exists_isLieGroupAtlas_units_of_isClosed hc (e.complexMatrixEquivRange w)
    (fun x ↦ congrArg Units.val (e.coe_complexMatrixEquivRange_apply w x))

/-- A choice of charts on the local points, modelled on the real Lie algebra
of their closed image. -/
@[instance_reducible]
def realCharts : ChartedSpace (e.realModel w) (WithConv (H →ₐ[K] w.Completion)) :=
  (e.exists_isLieGroupAtlas w).choose

/-- The chosen charts make the given matrix representation a smooth immersion. -/
theorem isLieGroupAtlas :
    IsLieGroupAtlas 𝓘(ℝ, Matrix (Fin e.dim) (Fin e.dim) ℂ)
      (fun g ↦ (e.complexMatrix w g).val) (e.realCharts w) :=
  (e.exists_isLieGroupAtlas w).choose_spec

/-- The group operations are smooth in the chosen charts. -/
theorem lieGroup :
    letI := e.realCharts w
    LieGroup 𝓘(ℝ, e.realModel w) ∞ (WithConv (H →ₐ[K] w.Completion)) :=
  (e.isLieGroupAtlas w).lieGroup

end TauCeti.GeneralLinear.ClosedImmersion
