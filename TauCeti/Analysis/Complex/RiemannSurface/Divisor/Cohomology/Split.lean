/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Twist
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Čech cohomology of finite sums of divisor sheaves

The cohomology of a finite sum of divisor sheaves is the direct sum of their cohomologies
(`splitDivisorCechCohomologyIso`). On the Riemann sphere the first cohomology of
`⨁ᵢ 𝒪(Aᵢ)` has dimension `∑ᵢ max(-deg Aᵢ - 1, 0)`
(`finrank_splitDivisorCechCohomology_one_sphere`). For a twist by `nP` each degree increases
by `n`, so the most negative summand determines when the first cohomology vanishes.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16–17.
-/

public noncomputable section

open CategoryTheory Limits
open TauCeti.Topology TauCeti.AlgebraicGeometry

namespace TauCeti.RiemannSurface

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

/-- Čech cohomology of the finite direct sum of the sheaves `𝒪(Aᵢ)`. -/
abbrev splitDivisorCechCohomology [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    ModuleCat.{0} ℂ :=
  (cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) q).obj (⨁ fun i ↦ divisorSheaf (A i)).obj

/-- The cohomology of a finite sum of divisor sheaves is the sum of their cohomologies. -/
def splitDivisorCechCohomologyIso [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    splitDivisorCechCohomology A q ≅ ⨁ fun i ↦ divisorCechCohomology (A i) q :=
  (sheafToPresheaf _ _ ⋙ cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) q).mapBiproduct
    (fun i ↦ divisorSheaf (A i))

/-- A finite sum of divisor sheaves has zero cohomology exactly when each summand does. -/
@[simp]
theorem isZero_splitDivisorCechCohomology_iff [Finite ι] (A : ι → WeilDivisor X) (q : ℕ) :
    IsZero (splitDivisorCechCohomology A q) ↔ ∀ i, IsZero (divisorCechCohomology (A i) q) :=
  (splitDivisorCechCohomologyIso A q).isZero_iff.trans (biproduct.isBilimit _).isZero_pt_iff

/-- On the sphere each summand of degree `d` contributes `max(-d - 1, 0)` to `h¹`. -/
@[simp]
theorem finrank_splitDivisorCechCohomology_one_sphere [Fintype ι]
    (A : ι → WeilDivisor (OnePoint ℂ)) :
    Module.finrank ℂ (splitDivisorCechCohomology A 1) =
      ∑ i, (-WeilDivisor.degree (A i) - 1).toNat := by
  rw [(splitDivisorCechCohomologyIso A 1).toLinearEquiv.finrank_eq, ModuleCat.finrank_biproduct]
  simp

end TauCeti.RiemannSurface
