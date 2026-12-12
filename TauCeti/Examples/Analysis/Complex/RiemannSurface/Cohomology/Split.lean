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

/-- Twisting `𝒪(-3P) ⊕ 𝒪` by `nP` on the sphere gives `h¹ = max(2 - n, 0)`, in particular
`h¹ = 1` at `n = 1`. The first cohomology vanishes exactly from the second twist onwards. -/
example (P : OnePoint ℂ) (n : ℕ) :
    let A := fun b : Bool ↦ (if b then (-3 : ℤ) • WeilDivisor.ofPoint P else 0) +
      n • WeilDivisor.ofPoint P
    Module.finrank ℂ (splitDivisorCechCohomology A 1) = 2 - n ∧
      (IsZero (splitDivisorCechCohomology A 1) ↔ 2 ≤ n) := by
  intro A
  rw [isZero_splitDivisorCechCohomology_iff]
  simp only [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_zero_iff (R := ℂ)]
  simp [A, Bool.forall_bool, map_nsmul, map_zsmul]
  omega

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Twisting `𝒪` by multiples of zero leaves `h¹ = g`, even as the twist index grows. -/
example (n : ℕ) :
    Module.finrank ℂ (divisorCechCohomology (n • (0 : WeilDivisor X)) 1) = analyticGenus X := by
  rw [smul_zero, analyticGenus_eq_finrank_divisorCechCohomology]

/-- The zero bundle has vanishing cohomology even before twisting. -/
example {ι : Type*} [IsEmpty ι] (A : ι → WeilDivisor X) (q : ℕ) :
    IsZero (splitDivisorCechCohomology A q) := by
  simp

/-- On the empty surface every twist has zero cohomology. -/
example [IsEmpty X] {ι : Type*} [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    IsZero (splitDivisorCechCohomology A q) :=
  TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty _ _ _ _

end TauCeti.Examples.RiemannSurface
