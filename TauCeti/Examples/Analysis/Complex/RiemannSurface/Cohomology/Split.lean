/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Split
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch

/-!
# Vanishing thresholds for split sums of divisor sheaves

On the sphere the summand of degree `-3` sets the threshold for `𝒪(-3P) ⊕ 𝒪`.
The twist by the zero divisor leaves the cohomology of the trivial line unchanged.
An empty sum and a sheaf on the empty curve have zero cohomology in all degrees.
-/

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

namespace TauCeti.Examples.RiemannSurface

/-- Twisting `𝒪(-3P) ⊕ 𝒪` by `nP` on the sphere gives first cohomology of dimension
`max(2 - n, 0)`. -/
example (P : OnePoint ℂ) (n : ℕ) :
    Module.finrank ℂ (splitDivisorCechCohomology
      (fun b : Bool ↦ (if b then (-3 : ℤ) • WeilDivisor.ofPoint P else 0) +
        n • WeilDivisor.ofPoint P) 1) = 2 - n := by
  rw [finrank_splitDivisorCechCohomology_one, Fintype.sum_bool]
  simp [map_nsmul, map_zsmul]
  omega

/-- At the first twist the negative summand still contributes a class. From the second
twist onwards both summands have vanishing first cohomology. -/
example (P : OnePoint ℂ) (n : ℕ) :
    IsZero (splitDivisorCechCohomology
      (fun b : Bool ↦ (if b then (-3 : ℤ) • WeilDivisor.ofPoint P else 0) +
        n • WeilDivisor.ofPoint P) 1) ↔ 2 ≤ n := by
  rw [isZero_splitDivisorCechCohomology_one_sphere_iff]
  simp [Bool.forall_bool, map_nsmul, map_zsmul]

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Twisting `𝒪` by multiples of zero leaves `h¹ = g`, even as the twist index grows. -/
example (n : ℕ) :
    Module.finrank ℂ (divisorCechCohomology (n • (0 : WeilDivisor X)) 1) = analyticGenus X := by
  rw [smul_zero, analyticGenus_eq_finrank_divisorCechCohomology]

/-- The zero bundle has vanishing cohomology even before twisting. -/
example (A : Empty → WeilDivisor X) (q : ℕ) :
    IsZero (splitDivisorCechCohomology A q) := by
  simp [isZero_splitDivisorCechCohomology_iff]

/-- On the empty surface every twist has zero cohomology. -/
example [IsEmpty X] {ι : Type*} [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    IsZero (splitDivisorCechCohomology A q) :=
  TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty _ _ _ _

end TauCeti.Examples.RiemannSurface
