/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Skew endomorphisms of a symplectic vector space

The continuous endomorphisms `Y` of a real topological vector space that are skew-adjoint for a
symplectic form `ω`, `ω(Y v, w) + ω(v, Y w) = 0`, form the Lie algebra of the group of linear
symplectomorphisms. They are the space `LinearMap.skewAdjointSubmodule` of the bilinear form `ω`,
inside the space of continuous endomorphisms.

## Main definitions

* `TauCeti.SymplecticForm.skewEndomorphisms`: the submodule of skew endomorphisms, which is complete
  when the space is normed and finite-dimensional.
-/

public noncomputable section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℝ V]

/-- The continuous endomorphisms `Y` that are skew-adjoint for `ω`, that is,
`ω(Y v, w) + ω(v, Y w) = 0`: the Lie algebra of the group of linear symplectomorphisms. -/
def skewEndomorphisms (ω : SymplecticForm V) : Submodule ℝ (V →L[ℝ] V) :=
  ω.toBilinForm.skewAdjointSubmodule.comap (ContinuousLinearMap.coeLM ℝ)

variable {ω : SymplecticForm V}

/-- Membership in the skew endomorphisms: `ω(Y v, w) + ω(v, Y w) = 0`. -/
@[simp]
theorem mem_skewEndomorphisms {Y : V →L[ℝ] V} :
    Y ∈ ω.skewEndomorphisms ↔ ∀ v w, ω (Y v) w + ω v (Y w) = 0 := by
  rw [skewEndomorphisms, Submodule.mem_comap, LinearMap.mem_skewAdjointSubmodule]
  refine forall₂_congr fun v w ↦ ?_
  -- `IsSkewAdjoint` unfolds to `IsAdjointPair`, which is stated pointwise by definition.
  change ω (Y v) w = ω v (-Y w) ↔ _
  beta_reduce
  rw [map_neg, ← sub_eq_zero, sub_neg_eq_add]

instance {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ω : SymplecticForm V} : CompleteSpace ω.skewEndomorphisms :=
  FiniteDimensional.completeSpace ℝ _

end TauCeti.SymplecticForm
