/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Cone.Closure
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.RestrictScalars
import TauCeti.Geometry.Convex.Cone.Saturation

/-!
# Rational points of lattice-rational cones

The points having a positive multiple in the lattice are dense in a lattice-rational cone.
-/

public section

open Set

namespace TauCeti.Toric

variable {N V : Type*} [AddZeroClass N] [AddCommMonoid V] [Module ℝ V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
  {i : N →+ V} {C : PointedCone ℝ V}

/-- Every point of a lattice-rational cone can be approximated by points in the cone having
a positive natural multiple in the lattice. -/
theorem IsLatticeRational.subset_closure_inter_nsmulSaturation (hC : IsLatticeRational i C) :
    (C : Set V) ⊆ closure ((C : Set V) ∩ (AddMonoidHom.mrange i).nsmulSaturation) := by
  let : Module ℚ V := Module.restrictScalars ℚ ℝ V
  -- NNRat unfolds to Nonneg ℚ. Using the same module structure makes the NNRat span
  -- in Submodule.span_subset_span definitionally equal to the rational cone hull.
  let : Module NNRat V := inferInstanceAs (Module (Nonneg ℚ) V)
  let : IsScalarTower NNRat (Nonneg ℝ) V := IsScalarTower.nnrat (R := Nonneg ℝ) (M := V)
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.1 hC
  refine (Set.pointedConeHull_real_subset_closure_pointedConeHull_rat _).trans (closure_mono ?_)
  intro x hx
  refine ⟨Submodule.span_subset_span NNRat (Nonneg ℝ) (i '' (s : Set N)) hx, ?_⟩
  apply (PointedCone.mem_hull_rat_iff_mem_nsmulSaturation _).1
  have hsub : i '' (s : Set N) ⊆ (AddMonoidHom.mrange i : Set V) := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  exact Submodule.span_mono hsub hx

end TauCeti.Toric
