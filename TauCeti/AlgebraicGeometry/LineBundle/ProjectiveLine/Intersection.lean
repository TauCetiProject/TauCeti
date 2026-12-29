/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Intersection numbers on the projective line

The numerical intersection number of the twisting sheaf `𝒪(n)` on the projective line over a field
is `n`. The degree of a twisting sheaf on the projective line over a ring can be read on any field
fibre.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

/-- The numerical intersection number of `𝒪(n)` on `ℙ¹` over a field is `n`, for every integer
`n`. -/
@[simp]
theorem eulerIntersectionNumber_twistingSheafClass (k : Type u) [Field k] {ι : Type*} [Fintype ι]
    [Unique ι] (n : ℤ) :
    LineBundleClass.eulerIntersectionNumber k (fun _ : ι ↦ twistingSheafClass k n) = n := by
  have := isNoetherian_of_finiteType (projectiveLine k ↘ Spec (.of k))
  have : (projectiveLine k).IsSeparated := .of_isSeparated (projectiveLine k ↘ Spec (.of k))
  rw [LineBundleClass.eulerIntersectionNumber_eq_eulerDegree k
    (isCurveOver k).topologicalKrullDim_eq_one.le, eulerDegree_twistingSheafClass]

/-- If a line bundle restricts to `𝒪(d)` along a projective line over `R`, then its
intersection number along the induced curve over any field over `R` is `d`. -/
theorem intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
    {R k : Type u} [CommRing R] [Field k] [Algebra R k] {Y : Scheme.{u}}
    {g : projectiveLine R ⟶ Y} {L : LineBundleClass Y} {d : ℤ}
    (h : LineBundleClass.pullback g L = twistingSheafClass R d) :
    LineBundleClass.intersectionNumber k (baseChangeProjection R k ≫ g) L = d := by
  rw [LineBundleClass.intersectionNumber_def, ← LineBundleClass.pullback_comp, h,
    pullback_twistingSheafClass_baseChangeProjection, eulerDegree_twistingSheafClass]

end TauCeti.AlgebraicGeometry.projectiveLine
