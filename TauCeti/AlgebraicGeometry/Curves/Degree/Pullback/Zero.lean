/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Pullback of degree-zero line bundles on smooth proper curves

A morphism of integral smooth proper curves over a field is either dominant and finite,
or has singleton image. In the latter case all line bundles pull back to the trivial
bundle. Consequently pullback along either kind of map preserves degree zero.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- Pulling back a degree-zero line bundle by a morphism of smooth proper integral curves
over a field gives a degree-zero line bundle. -/
theorem eulerDegree_pullback_eq_zero (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (a : LineBundleClass Y) (ha : eulerDegree k a = 0) :
    eulerDegree k (pullback f a) = 0 := by
  have hY : topologicalKrullDim Y = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y ↘ Spec (.of k))
  by_cases hf : IsDominant f
  · have hX : topologicalKrullDim X = 1 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k))
    have : X.IsCurveOver k := ⟨hX⟩
    have : Y.IsCurveOver k := ⟨hY⟩
    have : IsFinite f := f.isFinite_of_isDominant_of_isCurveOver (k := k)
    rw [eulerDegree_pullback_of_isDominant k f, ha, mul_zero]
  · rw [pullback_eq_one_of_constant f _ (f.apply_eq_of_not_isDominant hY.le hf), eulerDegree_one]

end TauCeti.AlgebraicGeometry.LineBundleClass
