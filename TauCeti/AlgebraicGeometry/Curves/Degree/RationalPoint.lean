/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

/-!
# Degrees of line bundles on curves with a rational point

On a smooth proper geometrically connected curve, a rational point yields a divisor of degree
one. Its integer multiples yield line-bundle classes of every degree.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- A rational point on a smooth proper geometrically connected curve supplies line-bundle
classes of every integer degree. -/
theorem eulerDegree_surjective_of_smooth_of_section {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    {s : Spec (.of k) ⟶ X} (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    Function.Surjective (eulerDegree k : LineBundleClass X → ℤ) := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  let y : Spec (.of k) := IsLocalRing.closedPoint k
  let x : CodimensionOnePoint X := ⟨s y, Scheme.IsCurveOver.coheight_section_eq_one k hs⟩
  intro d
  obtain ⟨a, ha⟩ :=
    SchemeWeilDivisor.eulerDegreeHom_surjective k (x₀ := x) (residueDegree_eq_one_of_section hs y) d
  exact ⟨a.toMul, by simpa only [eulerDegreeHom_apply] using ha⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
